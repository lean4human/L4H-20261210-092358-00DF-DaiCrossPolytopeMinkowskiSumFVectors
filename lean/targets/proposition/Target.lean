import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Sort
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

open scoped BigOperators Pointwise

/-- The real coordinate space with `n` coordinates. -/
abbrev DaiFaceAmbient (n : ℕ) := Fin n → ℝ
/-- A zero block and a selected-coordinate set for each summand. -/
abbrev DaiFaceRawData (n m : ℕ) := Finset (Fin m) × (Fin m → Finset (Fin n))
/-- The convex hull of the positive and negative coordinate vectors indexed by `I`. -/
def daiFaceCrossHull {n : ℕ} (I : Finset (Fin n)) : Set (DaiFaceAmbient n) :=
  convexHull ℝ {x | ∃ j ∈ I, x = Pi.single j 1 ∨ x = -Pi.single j 1}

/-- The actual weighted Minkowski sum, including zero-weight summands. -/
def daiFaceActualQ {n m : ℕ} (I : Fin m → Finset (Fin n)) (weights : Fin m → ℝ) : Set (DaiFaceAmbient n) :=
  ∑ i : Fin m, weights i • daiFaceCrossHull (I i)

/-- The indices of strictly positive weights. -/
noncomputable def daiFaceActive {m : ℕ} (weights : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => 0 < weights i)

/-- The union of the coordinate supports of the indicated summands. -/
def daiFaceSupport {n m : ℕ} (I : Fin m → Finset (Fin n)) (A : Finset (Fin m)) : Finset (Fin n) := A.biUnion I

/-- Coordinates belonging to at least one summand in the zero block. -/
def daiFaceZeroSet {n m : ℕ} (I : Fin m → Finset (Fin n)) (q : DaiFaceRawData n m) : Finset (Fin n) := daiFaceSupport I q.1

/-- Active summands outside the zero block. -/
def daiFaceRemaining {n m : ℕ} (A : Finset (Fin m)) (q : DaiFaceRawData n m) : Finset (Fin m) := A \ q.1

/-- Every active coordinate outside the zero set, including unselected coordinates. -/
def daiFaceVertexSet {n m : ℕ} (I : Fin m → Finset (Fin n)) (A : Finset (Fin m)) (q : DaiFaceRawData n m) : Finset (Fin n) :=
  daiFaceSupport I A \ daiFaceZeroSet I q

/-- The union of all selected-coordinate sets of remaining summands. -/
def daiFaceSelected {n m : ℕ} (A : Finset (Fin m)) (q : DaiFaceRawData n m) : Finset (Fin n) := (daiFaceRemaining A q).biUnion q.2

/-- The vertex type retaining every coordinate of `vertexSet`. -/
abbrev DaiFaceVertex {n m : ℕ} (I : Fin m → Finset (Fin n)) (A : Finset (Fin m)) (q : DaiFaceRawData n m) := {j // j ∈ daiFaceVertexSet I A q}

/-- Distinct coordinates are adjacent when some remaining summand selects both. -/
def daiFaceEqualityGraph {n m : ℕ} (I : Fin m → Finset (Fin n)) (A : Finset (Fin m)) (q : DaiFaceRawData n m) : SimpleGraph (DaiFaceVertex I A q) where
  Adj a b := a ≠ b ∧ ∃ i ∈ daiFaceRemaining A q, a.val ∈ q.2 i ∧ b.val ∈ q.2 i
  symm := ⟨by
    rintro a b ⟨hne, i, hi, ha, hb⟩; exact ⟨hne.symm, i, hi, hb, ha⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

/-- Equality components, including all isolated vertices. -/
abbrev DaiFaceComponent {n m : ℕ} (I : Fin m → Finset (Fin n)) (A : Finset (Fin m)) (q : DaiFaceRawData n m) := (daiFaceEqualityGraph I A q).ConnectedComponent

/-- A nonselected coordinate points to a selected coordinate of the same summand. -/
def daiFaceStrictRel {n m : ℕ} (I : Fin m → Finset (Fin n)) (A : Finset (Fin m)) (q : DaiFaceRawData n m)
    (C D : DaiFaceComponent I A q) : Prop :=
  ∃ i ∈ daiFaceRemaining A q, ∃ a b : DaiFaceVertex I A q, a.val ∈ I i ∧ a.val ∉ q.2 i ∧ b.val ∈ q.2 i ∧
      (daiFaceEqualityGraph I A q).connectedComponentMk a = C ∧
      (daiFaceEqualityGraph I A q).connectedComponentMk b = D

/-- The zero block is active; selections are empty elsewhere and nonempty
    in the remaining supports. -/
def daiFaceValidChoice {n m : ℕ} (I : Fin m → Finset (Fin n)) (A : Finset (Fin m)) (q : DaiFaceRawData n m) : Prop :=
  q.1 ⊆ A ∧
  (∀ i, i ∉ daiFaceRemaining A q → q.2 i = ∅) ∧
  (∀ i ∈ daiFaceRemaining A q, (q.2 i).Nonempty ∧ q.2 i ⊆ I i \ daiFaceZeroSet I q)

/-- Valid choices whose strict component relation has no nonempty directed cycle,
    including self-loops. -/
def daiFaceFeasible {n m : ℕ} (I : Fin m → Finset (Fin n)) (A : Finset (Fin m)) (q : DaiFaceRawData n m) : Prop :=
  daiFaceValidChoice I A q ∧ ∀ C, ¬ Relation.TransGen (daiFaceStrictRel I A q) C C

/-- Actual nonempty exposed subsets counted by the finrank of their affine-span direction. -/
noncomputable def daiFaceGeometricCount {n m : ℕ} (I : Fin m → Finset (Fin n)) (weights : Fin m → ℝ)
    (r : ℕ) : ℕ :=
  Nat.card {F : Set (DaiFaceAmbient n) // F.Nonempty ∧ IsExposed ℝ (daiFaceActualQ I weights) F ∧
    Module.finrank ℝ (affineSpan ℝ F).direction = r}

/-- The finite sum of global sign counts over feasible data of the specified dimension. -/
noncomputable def daiFaceCombinatorialSum {n m : ℕ} (I : Fin m → Finset (Fin n)) (weights : Fin m → ℝ)
    (r : ℕ) : ℕ := by
  classical
  exact ∑ q : DaiFaceRawData n m, if daiFaceFeasible I (daiFaceActive weights) q ∧
      (daiFaceSupport I (daiFaceActive weights)).card - Nat.card (DaiFaceComponent I (daiFaceActive weights) q) = r
    then 2 ^ (daiFaceSelected (daiFaceActive weights) q).card else 0

def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ) (I : Fin m → Finset (Fin n)) (weights : Fin m → ℝ),
    (∀ i, (I i).Nonempty) → (∀ i, 0 ≤ weights i) →
    ∀ r : ℕ, r ≤ (daiFaceSupport I (daiFaceActive weights)).card →
      daiFaceGeometricCount I weights r = daiFaceCombinatorialSum I weights r
