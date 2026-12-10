-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Geometry.CrossPolytopeFaceCounts

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n m I weights hI hw r hr
  exact D5.S3.Combinatorics.Geometry.CrossPolytopeFaceCounts.full_cross_polytope_face_count n m I weights hI hw r hr
