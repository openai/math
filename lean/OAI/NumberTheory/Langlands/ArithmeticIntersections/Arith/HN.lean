module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.Score.Bounds
public import OAI.NumberTheory.Langlands.Degree.HN
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Coherent arithmetic admits truncations

Direct application of HN theory.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Bundle

variable [Coherent R] (A : R.Bundle)

theorem rational_hn_ge (t : ℝ) : A.Rational (A.hn.ge t) :=
  d_ne_bot.mp (A.degree.hn_ge_ne_bot t)

theorem net_le_degree_net (t : ℝ) (U : Sb A.obj) :
    (R.net t U.obj : EReal) ≤ A.degree.net t (A.fiber U) := by
  have hr : Ranked.rk (A.fiber U) = R.rk U.obj := A.rank_fiber _
  rw [net, EReal.coe_sub, Degree.net, hr, sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add (A.deg_le_d_fiber U) le_rfl

theorem net_le_profit (t : ℝ) (U : Sb A.obj) :
    R.net t U.obj ≤ A.degree.profit t :=
  EReal.coe_le_coe_iff.mp
    ((A.net_le_degree_net t U).trans (A.degree.net_le_profit _ _))

theorem net_sat_hn_ge (t : ℝ) :
    R.net t (A.sat (A.hn.ge t)).obj = A.degree.profit t := by
  have h := A.rational_hn_ge t
  have hr : Ranked.rk (A.fiber (A.sat (A.hn.ge t))) = _ := A.rank_fiber _
  rw [h.fiber_sat] at hr
  apply EReal.coe_eq_coe_iff.mp
  rw [net, EReal.coe_sub, ← h.d_eq, ← hr]
  exact A.degree.net_hn_ge t

theorem isTrunc_sat_hn_ge (t : ℝ) : IsTrunc t (A.sat (A.hn.ge t)) := by
  apply isTrunc_of_max
  · rw [A.net_sat_hn_ge]
    exact A.net_le_profit t
  · rw [A.net_sat_hn_ge]
    intro V hV
    have ho : A.degree.IsOpt t (A.fiber V) :=
      le_antisymm (A.degree.net_le_profit _ _) (hV ▸ A.net_le_degree_net t V)
    rw [← rank_fiber, ← rank_fiber (A := A), (A.rational_hn_ge t).fiber_sat]
    exact rk_mono ho.le_hn_ge

theorem trunc_eq (t : ℝ) :
    R.trunc t A.obj = A.sat (A.hn.ge t) :=
  (A.isTrunc_sat_hn_ge t).eq_trunc.symm

theorem fiber_trunc (t : ℝ) : A.fiber (R.trunc t A.obj) = A.hn.ge t := by
  rw [A.trunc_eq, (A.rational_hn_ge t).fiber_sat]

theorem call_eq_profit (t : ℝ) : R.call t A.obj = A.degree.profit t := by
  rw [call, A.trunc_eq, A.net_sat_hn_ge]

end Bundle

instance [Coherent R] : Truncates R where
  isTrunc t X := by
    let S := R.tors X
    let A := Bundle.of S.quot
    have h := (A.isTrunc_sat_hn_ge t).preimage S.proj_epic (by
      rw [Sb.ker_proj]; exact slopeGE_torsion t S.obj)
    exact h.eq_trunc ▸ h

namespace Bundle

variable [Coherent R] (A : R.Bundle) (t : ℝ)

theorem slopeGE_iff : SlopeGE t A.obj ↔ A.hn.ge t = ⊤ := by
  rw [← R.trunc_eq_top_iff]
  exact ⟨fun h => by rw [← A.fiber_trunc, h, A.fiber_top],
    fun h => by rw [A.trunc_eq, h, A.sat_top]⟩

theorem slopeLT_iff : SlopeLT t A.obj ↔ A.hn.ge t = ⊥ := by
  rw [← R.trunc_eq_bot_iff]
  exact ⟨fun h => by rw [← A.fiber_trunc, h, A.fiber_bot],
    fun h => by rw [A.trunc_eq, h, A.sat_bot]⟩

theorem slopeLE_iff : SlopeLE t A.obj ↔ A.hn.gt t = ⊥ := by
  rw [← R.call_eq_zero_iff, A.call_eq_profit]
  constructor
  · intro h
    have ho : A.degree.IsOpt t ⊥ := by
      unfold Degree.IsOpt; rw [Degree.net_bot, h, EReal.coe_zero]
    exact le_bot_iff.mp ho.hn_gt_le
  · intro h
    apply EReal.coe_eq_coe_iff.mp
    change A.degree.hn.gt t = ⊥ at h
    rw [← Degree.net_hn_gt, h, Degree.net_bot, EReal.coe_zero]

open MeasureTheory Filter

theorem slopeGE_iff_ae : SlopeGE t A.obj ↔ ∀ᵐ x ∂A.slope, t ≤ x := by
  rw [slopeGE_iff, slope, Score.ae_ge_iff, Score.ge_eq_top]

theorem slopeLE_iff_ae : SlopeLE t A.obj ↔ ∀ᵐ x ∂A.slope, x ≤ t := by
  rw [slopeLE_iff, slope, Score.ae_le_iff, Score.gt_eq_bot]

theorem slopeLT_iff_ae : SlopeLT t A.obj ↔ ∀ᵐ x ∂A.slope, x < t := by
  rw [slopeLT_iff, slope, ae_iff]
  simp only [not_lt]
  change _ ↔ A.hn.law (Set.Ici t) = 0
  rw [← measureReal_eq_zero_iff, Score.law_real_Ici, ← rk_bot (α := A.Cut)]
  exact ⟨congrArg _, fun h => (eq_of_le_of_rk_ge bot_le h.le).symm⟩

omit [Coherent R] in
theorem slopeLE_of_neutral (h : A.Neutral) : SlopeLE 0 A.obj := by
  intro X f hf
  suffices he : R.deg X ≤ 0 by simpa [net] using he
  rw [R.deg_iso (hf.iso f.range.incl_monic f.range.range_incl.symm)]
  exact EReal.coe_nonpos.mp ((A.deg_le_d_fiber f.range).trans (h.nonpos _))

theorem slopeGE_of_neutral (h : A.Neutral) : SlopeGE 0 A.obj :=
  (R.call_eq_net_iff ..).mp
    (by rw [(R.call_eq_zero_iff ..).mpr (A.slopeLE_of_neutral h), net, show R.deg _ = 0 from h.deg,
      zero_mul, sub_zero])

theorem neutral_iff_bounds : A.Neutral ↔ SlopeGE 0 A.obj ∧ SlopeLE 0 A.obj := by
  refine ⟨fun h => ⟨A.slopeGE_of_neutral h, A.slopeLE_of_neutral h⟩, fun ⟨hg, hl⟩ => ⟨?_, ?_⟩⟩
  · simpa [deg, net] using le_antisymm hl.net_nonpos hg.net_nonneg
  · intro X
    exact iSup_le fun U => iSup_le fun _ => EReal.coe_nonpos.mpr
      (by simpa [net] using hl U.incl_monic)

end Bundle

open MeasureTheory Filter
variable [Compatible R] {X Y : R.C} {s t : ℝ}

theorem Bundle.ae_tensor {p : ℝ → Prop} (A B : R.Bundle) (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂(A.tensor B).slope, p x) ↔ ∀ᵐ x ∂A.slope, ∀ᵐ y ∂B.slope, p (x+y) := by
  rw [Compatible.convolution]
  have hm : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := by fun_prop
  exact (ae_map_iff hm.aemeasurable hp).trans (Measure.ae_prod_iff_ae_ae (hm hp))

theorem SlopeGE.tensor_bundle [IsBundle X] [IsBundle Y]
    (hx : SlopeGE s X) (hy : SlopeGE t Y) : SlopeGE (s+t) (X ⊗ₒ Y) := by
  let A := Bundle.of X
  let B := Bundle.of Y
  apply ((A.tensor B).slopeGE_iff_ae _).mpr
  rw [A.ae_tensor B measurableSet_Ici]
  exact ((A.slopeGE_iff_ae _).mp hx).mono fun _ h₁ =>
    ((B.slopeGE_iff_ae _).mp hy).mono fun _ h₂ => add_le_add h₁ h₂

theorem SlopeLE.tensor
    (hx : SlopeLE s X) (hy : SlopeLE t Y) : SlopeLE (s+t) (X ⊗ₒ Y) := by
  have := hx.isBundle
  have := hy.isBundle
  let A := Bundle.of X
  let B := Bundle.of Y
  apply ((A.tensor B).slopeLE_iff_ae _).mpr
  rw [A.ae_tensor B measurableSet_Iic]
  exact ((A.slopeLE_iff_ae _).mp hx).mono fun _ h₁ =>
    ((B.slopeLE_iff_ae _).mp hy).mono fun _ h₂ => add_le_add h₁ h₂

theorem SlopeLT.tensor
    (hx : SlopeLT s X) (hy : SlopeLE t Y) : SlopeLT (s+t) (X ⊗ₒ Y) := by
  have := hx.isBundle
  have := hy.isBundle
  let A := Bundle.of X
  let B := Bundle.of Y
  apply ((A.tensor B).slopeLT_iff_ae _).mpr
  rw [A.ae_tensor B measurableSet_Iio]
  exact ((A.slopeLT_iff_ae _).mp hx).mono fun _ h₁ =>
    ((B.slopeLE_iff_ae _).mp hy).mono fun _ h₂ => add_lt_add_of_lt_of_le h₁ h₂

theorem SlopeGE.tensor (hx : SlopeGE s X) (hy : SlopeGE t Y) :
    SlopeGE (s+t) (X ⊗ₒ Y) := by
  let S := R.tors X
  let T := R.tors Y
  let p := (tRight Y).map S.proj ≫ₐ (tLeft S.quot).map T.proj
  have hp : p.Epic := ((R.rightExact_right Y).map_epic S.proj_epic).seq
    ((R.rightExact_left S.quot).map_epic T.proj_epic)
  have h : ShortExactA p.ker.incl p := ⟨p.ker.incl_monic, p.exact_ker, hp⟩
  have ht : IsTorsion p.ker.obj := by
    apply R.rk_eq_zero.mp
    have hs : R.rk X = R.rk S.quot := by simpa using R.rk_exact S.short
    have ht : R.rk Y = R.rk T.quot := by simpa using R.rk_exact T.short
    apply add_right_cancel (b := R.rk (S.quot ⊗ₒ T.quot))
    rw [zero_add]
    simpa [hs, ht] using (show R.rk (X ⊗ₒ Y) = R.rk p.ker.obj + R.rk (S.quot ⊗ₒ T.quot)
      from R.rk_exact h).symm
  exact SlopeGE.extension h (slopeGE_torsion ..)
    ((hx.epi S.proj_epic).tensor_bundle (hy.epi T.proj_epic))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
