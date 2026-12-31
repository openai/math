module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

/-!
# Portability and slope correction

P1 calculus:portable. Here are predicates expressing the hypothesis and
conclusions (minimality is a separate inequality). Apply at the dense
trimmed ultrapower, i.e., the bundle variable already denotes the copy of
the bundle there; and `σ` the original slope law.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

open MeasureTheory
open scoped Ac

variable {R : Arith}

/-- The hypothesis: the amplified generic is a subquotient of a neutral generic. -/
def Accessible (A : R.Bundle) : Prop :=
  ∃ M N : R.Bundle, M.Neutral ∧ M.rank = 1 ∧ N.Neutral ∧
  ∃ (X : R.G) (i : Mor X N.gen) (p : Mor X (A.tensor M).gen), i.Monic ∧ p.Epic

/-- Portability conclusion within this arithmetic. -/
def PortableHere (A : R.Bundle) : Prop :=
  ∃ M N : R.Bundle, M.Neutral ∧ M.rank = 1 ∧ N.Neutral ∧
    Nonempty (IsoA (A.tensor M).gen N.gen)

/-- Semistable of slope `c` (includes rank zero). -/
structure Semistable (P : R.Bundle) (c : ℝ) : Prop where
  total : P.deg = c * P.rank
  bound : ∀ X : P.Cut, P.d X ≤ ↑(c * rk X)

structure Isogeny (V : Set R.Place) (A B : R.Bundle) (f : Mor A.obj B.obj) : Prop where
  generic : (A.map B f).IsIso
  window : ∀ v ∈ V, ∀ a b, ((v.reduce a b).map f).IsIso

variable [Coherent R]

structure Correction (Q : R.Bundle) (σ : Measure ℝ) (V : Set R.Place) (c : ℝ) where
  P : R.Bundle
  semistable : Semistable P c
  L : R.Bundle
  U : R.Bundle
  f : Mor L.obj Q.obj
  g : Mor L.obj P.obj
  i : Mor Q.obj U.obj
  j : Mor P.obj U.obj
  hf : Isogeny V L Q f
  hg : Isogeny V L P g
  hi : Isogeny V Q U i
  hj : Isogeny V P U j
  exact : ShortExactA (bip.lift f (-g)) (bip.desc i j)
  lossQ : Q.deg - L.deg = ∫ s, max (s - c) 0 ∂σ
  lossP : P.deg - L.deg = ∫ s, max (c - s) 0 ∂σ
  slopeL : L.slope = σ.map (fun s ↦ min s c)
  slopeU : U.slope = σ.map (fun s ↦ max s c)

/-- Conclusions with places in `V` prescribed.
For minimality see `lower_bounds`. -/
def Correctable (A : R.Bundle) (σ : Measure ℝ) (V : Set R.Place) : Prop :=
  PortableHere A ∧ ∀ c, ∃ Z : R.Bundle, Z.Neutral ∧ Z.rank = 1 ∧
    Nonempty (Correction (A.tensor Z) σ V c)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
