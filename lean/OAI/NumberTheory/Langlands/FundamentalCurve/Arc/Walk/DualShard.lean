module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.WalkCompare

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sector splitting and rank in the other orientation

A Walk gives a simulation in the dual orientation too; for
markers take complementary ages. We spell out the sector rank
conclusion in this orientation.

In the dual orientation, use the quotient-cut picture. Variable
`x` represents the quotient with kernel `x`; rank difference
below is quotient rank. The sector summand over E is represented
by quotient by the shard for E-complement; intersection-into
this sector means join the kernel with said shard.
The two formulas here express the direct-sum and its lengths.

Main uses: the contact:vertical theorem, primal formulas
`Walk.shard_split` and `Walk.shard_rank` / dual formulas here.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Arc.Walk
open MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
  {T : NNReal → C} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {j : Arc S T Ω} {w : NNReal} {a b : Ω → ℝ} {X : C}
  {p : Ω → WinRead S} (W : j.Walk μ w a b p)

theorem corank {x : S.pred (X ⊗ₒ T w)} {y} (h : W.rel x y) :
    rk (j.den w a X) - rk x =
      j.mult * ∫ z, (rk (⊤ : (p z).pred X) - rk (y z)) ∂μ := by
  rw [W.rank (W.top X), W.rank h,
      integral_sub (W.integrable (W.top X)) (W.integrable h), mul_sub, add_sub_add_right_eq_sub]

variable (ha : Earlier a b) (hb : j.Packet μ w b)
    {x : S.pred (X ⊗ₒ T w)} {y} (h : W.rel x y)
    {E : Set Ω} (hE : MeasurableSet E)
include ha hb h hE

theorem shard_cosplit :
    (x ⊔ j.shard w a b E X) ⊓ (x ⊔ j.shard w a b Eᶜ X) = x := by
  obtain ⟨_,hA,eA⟩ := W.shard_rel ha hb hE X
  obtain ⟨_,hB,eB⟩ := W.shard_rel ha hb hE.compl X
  apply W.eq_of_ae (W.inf (W.sup h hA) (W.sup h hB)) h
  filter_upwards [eA,eB] with z a b
  by_cases hz : z ∈ E
  · simp [a.1 hz, b.2 (by simpa using hz)]
  · simp [a.2 hz, b.1 hz]

theorem shard_corank :
    rk (j.den w a X) - rk (x ⊔ j.shard w a b Eᶜ X) =
      j.mult * ∫ z in E, (rk (⊤ : (p z).pred X) - rk (y z)) ∂μ := by
  obtain ⟨_,hB,eB⟩ := W.shard_rel ha hb hE.compl X
  rw [W.corank (W.sup h hB), ← integral_indicator hE]
  congr 1
  apply integral_congr_ae
  filter_upwards [eB] with z b
  by_cases hz : z ∈ E
  · simp [hz, b.2 (by simpa using hz)]
  · simp [hz, b.1 hz]

end OAI.NumberTheory.Langlands.FundamentalCurve.Arc.Walk
