# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dai et al. Problem 5.4 on f-vectors of cross-polytope sums

## Original statement

    Let $n,m$ be nonnegative integers and write $[n]=\{1,\ldots,n\}$ and $[m]=\{1,\ldots,m\}$. For each $i\in[m]$, let $\varnothing\ne I_i\subseteq[n]$ and $\lambda_i\in\mathbb R_{\ge 0}$. With $e_j$ the $j$th coordinate vector, set
    $$
    Q=\sum_{i=1}^{m}\lambda_i\operatorname{conv}\{\pm e_j:j\in I_i\},
    \qquad
    A=\{i\in[m]:\lambda_i>0\},
    \qquad
    U=\bigcup_{i\in A}I_i,\qquad d=|U|.
    $$
    The sum is a Minkowski sum, with the empty sum understood as $\{0\}$. For $0\le r\le d$, let $f_r(Q)$ be the number of distinct nonempty exposed faces of $Q$ of affine dimension $r$, including $Q$ itself at $r=d$.
    
    Is the following formula valid for every such $Q$ and $r$?
    $$
    f_r(Q)=\sum_{\substack{(J,(S_i))\ \mathrm{feasible}\\ d-c=r}}2^{|T|},
    $$
    where feasibility, the component count $c$, and the set $T$ are defined below.

## Source or original work

    Ziyi Dai, Qilin Hou, Zhiyuan Liu, Warut Thawinrak and Hongyu Wang, Counting Lattice Points in Minkowski Sums of Cross Polytopes, arXiv:2608.16037v2 (27 August 2026). §5, Problem 5.4, final sentence, printed and PDF p. 23, the f-vector part. The family is defined in §1, Eq. (3), p. 2. Section 3, Proposition 3.3, p. 9, uses nonnegative real weights.

## Definitions and assumptions

    Choose $J\subseteq A$ and write $Z=\bigcup_{i\in J}I_i$ and $V=U\setminus Z$. Choose a nonempty set $S_i\subseteq I_i\setminus Z$ for each $i\in A\setminus J$, and set $S_i=\varnothing$ for all other indices. Put $T=\bigcup_{i\in A\setminus J}S_i$.
    
    On the full vertex set $V$, join two distinct coordinates if they belong to a common $S_i$ with $i\in A\setminus J$. Let $c$ be the number of connected components of this undirected graph, counting isolated vertices, and write $[a]$ for the component of $a\in V$. Draw a directed arc $[a]\to[b]$ whenever some $i\in A\setminus J$ has $a\in I_i\setminus(S_i\cup Z)$ and $b\in S_i$. The choice $(J,(S_i))$ is feasible if the directed relation has no cycle of positive length, including a loop. Each term $2^{|T|}$ counts one choice of sign per coordinate of $T$, shared by all summands that select the coordinate.
    
    The conventional empty-face entry is $f_{-1}(Q)=1$. The target covers the $f$-vector part of Problem 5.4. It applies without a simplicity assumption.
