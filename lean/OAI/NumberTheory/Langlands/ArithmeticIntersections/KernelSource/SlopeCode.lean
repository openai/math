module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Aim
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Codes with prescribed approximate slope

Corollary `transfer:slope`, using a single width and focusing profiles
translated to have the prescribed moment (in place of wide tapes).
Deviation `dAbs` is the integral of absolute deviation; see
`Arith.DeviationAPI`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
variable {R : Arith} {k : KernelSource R G}

private lemma exists_thin (hk : k.CanFocus)
    (hright : ∀ f z w, k.height w (f.right z) = ENNReal.ofReal (scale z) * k.height w f)
    {w b δ : ℝ} (hw : 0 < w) (hb : 0 < b) (hδ : 0 < δ) :
    ∃ f : Profile G, LowerSemicontinuous f ∧ f.mass < δ ∧ f.moment = b ∧
      k.height w f ≤ ENNReal.ofReal (w*b+δ) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (div_pos hδ (mul_pos (by norm_num : (0:ℝ) < 2) hb))
  let h := k.aims_focusing w 1

  have := hk.neBot hw 1
  have hr := h.moment_div_mass.eventually (lt_mem_nhds (a := 1/2) (by norm_num))
  obtain ⟨f,hm,hp,hm',hr,hl,hf⟩ :=
    (h.mass_pos.and (h.moment_pos.and ((h.mass.eventually (gt_mem_nhds hδ)).and
      (hr.and (h.lsc.and (h.cheap hc)))))).exists
  change 1/2 < f.moment / f.mass at hr
  change 0 < f.moment at hp
  change 0 < f.mass at hm
  let z : TimeGroup G := (Multiplicative.ofAdd (Real.log (b / f.moment)),1)
  have hz : scale z * f.moment = b := by
    change Real.exp (Real.log _) * _ = b
    rw [Real.exp_log (div_pos hb hp), div_mul_cancel₀ _ hp.ne']
  refine ⟨f.right z, hl.comp (continuous_id.mul continuous_const),
    by rw [Profile.mass_right]; exact hm',
    by rw [Profile.moment_right]; exact hz, ?_⟩
  rw [hright]
  refine (mul_le_mul_right hf _).trans ?_
  rw [← ENNReal.ofReal_mul (scale_pos z).le]
  apply ENNReal.ofReal_le_ofReal
  change scale z * (w * f.moment + c * f.mass) ≤ w*b + δ
  rw [mul_add, mul_left_comm, hz, add_le_add_iff_left, mul_left_comm]
  refine (le_of_lt (lt_of_le_of_lt ?_ ((lt_div_iff₀ (by positivity)).mp hc')))
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [← hz, mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (scale_pos z).le
  linarith only [(lt_div_iff₀ hm).mp hr]

/-- `transfer:slope` (second assertion), also supplying the sign
(`dPlus`: positive deviation). -/
theorem Good.slope_code [KernelAPI] [Arith.Ambient R]
    {P : PrimePlaces R} {s : Sample P G} {m : ℝ} (hk : k.Good s m)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ (A : R.Bundle) (X : A.Cut) (hx : s.Code A X), A.rank = 1 ∧ 1 - rk X < ε ∧
      hx.rational.subbundle.dPlus (-b) = 0 ∧ hx.rational.subbundle.dAbs (-b) < ε := by
  have hk0 := hk.toRankLaws
  have hr := hk0.mult_pos
  let w := k.mult⁻¹
  have hw : 0 < w := inv_pos.mpr hr
  have hrw : k.mult * w = 1 := mul_inv_cancel₀ hr.ne'
  have hpos := mul_pos hr (add_pos zero_lt_one hb)
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hw (div_pos hε hpos))
  rw [lt_min_iff, lt_div_iff₀' hpos] at hδ'
  obtain ⟨f,hf,hm,hb',hc⟩ := exists_thin hk.canFocus hk.regular.height_right hw hb hδ
  have hf' := (hc.trans_lt ENNReal.ofReal_lt_top).ne
  have hx : s.Code (k.T w) (k.ker w f) :=
    ⟨hk.sectionLaws.core_ker hw.le _, Arith.Bundle.d_ne_bot.mp ((hk0.height_ne_top hw.le).mp hf')⟩
  have hp : hx.rational.subbundle.dPlus (-b) = 0 := by
    rw [Arith.Bundle.dPlus_eq_profit, ← Degree.capacity_top, ← hx.rational.capacity_eq, ← hb']
    exact hk.regular.slope hf hw.le
  have hrk := hk0.rk_ker_of_le (hm.trans hδ'.1).le
  refine ⟨k.T w, k.ker w f, hx, (hk0.source.rank hw.le).trans hrw, ?_, hp, ?_⟩
  · rw [hrk]
    linarith only [mul_lt_mul_of_pos_left hm hr, hrw, hδ'.2, mul_pos (mul_pos hr hb) hδ]
  · have hd : hx.rational.subbundle.deg = -(k.mult * (k.height w f).toReal) := by
      rw [← EReal.coe_eq_coe_iff, EReal.coe_neg, EReal.coe_mul, EReal.coe_ennreal_toReal hf',
        ← hx.rational.d_eq_subbundle, hk0.d_ker hw.le]
    have hc' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
    rw [ENNReal.toReal_ofReal (add_pos (mul_pos hw hb) hδ).le] at hc'
    rw [Arith.Bundle.dAbs, Arith.Bundle.dNeg, hp, hd,
      show hx.rational.subbundle.rank = _ from hrk]
    linarith only [mul_lt_mul_of_pos_left hm (mul_pos hr hb),
      mul_le_mul_of_nonneg_left hc' hr.le, hδ'.2]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
