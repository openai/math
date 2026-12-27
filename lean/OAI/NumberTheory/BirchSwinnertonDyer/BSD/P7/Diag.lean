module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeDefs


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open BSD.SharedCat

/-- Codimension with respect to length. -/
noncomputable def codim {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X]
    [LengthLattice X] (x : X) : ℝ :=
  size (⊤ : X) - size x

variable {I J Y Z : Type} [Fintype Y] [Fintype Z] {δ : ℝ}

/-- Kernels at source vertices, sink vertices, and edges.
Quotient lengths are given by `codim`. -/
structure Diagram (g : Bip I J Y Z δ) (X : Type*)
    [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X] where
  S : I × Y → X
  T : J × Z → X
  E : I × Y → J × Z → X
  size_top : size (⊤ : X) = 1
  S_le_E (y z) : S y ≤ E y z
  T_le_E (y z) : T z ≤ E y z
  inf_S (i) : (Finset.univ.inf fun y => S (i,y)) = ⊥
  inf_T (j) : (Finset.univ.inf fun z => T (j,z)) = ⊥
  le_S (y) : g.μ y ≤ codim (S y)
  S_le (y) : codim (S y) ≤ g.μ y * (1 + δ)
  sum_T_le (j) : ∑ z, codim (T (j,z)) ≤ 1 + δ
  codim_E (y z) : codim (E y z) = g.μ y * g.f y z
  erasure (y) (s : Finset (J × Z)) :
    codim (S y) - codim (s.inf (E y)) ≤ g.μ y * (max (1 - ∑ z ∈ s, g.f y z) 0 + δ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
