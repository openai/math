module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Clip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Meet
import OAI.NumberTheory.Langlands.Prism.Fee
public import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCharge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricDegree
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Majorant
import OAI.NumberTheory.Langlands.Score.ScoreCall
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-! # Slope correction via an opposite flag -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

open MeasureTheory.Langlands Probability.Langlands

open _root_.MeasureTheory Set
open scoped Ac

open Filter Topology

variable {R : Arith} [Coherent R] {Q : R.Bundle}

private lemma reflected {F G : Score Q.Cut}
    (h : ∀ t, IsCompl (F.ge (-t)) (G.gt t)) :
    G.law = F.law.map Neg.neg := by
  refine measure_ext_of_real_Ioi fun t ↦ ?_
  rw [Score.law_real_Ioi, reflect_Ioi, Score.law_real_univ, Score.law_real_Ici]
  have e := rk_sup_add_rk_inf (F.ge (-t)) (G.gt t)
  rw [(h t).sup_eq_top, (h t).inf_eq_bot, rk_bot] at e
  linarith

variable [Complete R] {v : R.Place}

omit [Complete R] in
private lemma d_fee (s : Specialization v) [s.Good] (hw : v.weight = 1)
    (X : Q.Cut) (z : v.Lat Q) {a b : ℝ} (hab : a ≤ b)
    (lo : shift 0 a ≤ z) (hi : z ≤ shift 0 b) :
    z.form.d X = Q.d X + ↑((s.prism Q).fee z a b X) := by
  rw [s.d_lat hab Q X z (by simpa only [Place.Lat.scalarLat_eq]) (by simpa only [Place.Lat.scalarLat_eq]),
      hw, one_mul, Prism.fee_evaluate, s.strip_prism Q hab, rk_shift, Place.Lat.rank_zero, Place.Lat.mass]
  rw [show R.rank X.obj = rk X from rfl]
  congr 2
  ring


private lemma bound (s : Specialization v) [s.Good] (hw : v.weight = 1)
    {F G : Score Q.Cut} {c : ℝ} (hF : F = (Q.degree + .flat (-c)).hn)
    (hd : ∀ a b : ℝ, a < b →
      ((s.prism Q).strip a b (G.gt a) ⊓
        (s.prism Q).strip a b (F.gt (-a))) ≤ shift 0 a)
    (X : Q.Cut) (z : v.Lat Q) {a b : ℝ} (hab : a ≤ b)
    (hs : (s.prism Q).Sends (G ⊓ .constant b ⊔ .constant a) z) :
    z.form.d X ≤ ↑(c * rk X + callPayoff (F.cutLaw X) (-a)) := by
  obtain ⟨lo,hi⟩ := hs.bounds ⟨le_sup_right, sup_le inf_le_right (Score.constant_mono hab)⟩
  have hl : F.L1 := by rw [hF]; exact Degree.hn_l1 _
  have hfee := (s.prism Q).fee_le_negative_pair hab lo hl
    (fun i j hai hij hjb ↦ by
      apply le_trans _ (hd _ _ hij)
      apply inf_le_inf _ le_rfl
      have h := hs.clip_le hij.le
      simpa [Score.gt_constant, hij.trans_le hjb, not_lt.mpr hai] using h) X
  rw [d_fee s hw X z hab lo hi]
  have maj := (Q.degree + Degree.flat (-c)).le_pair_hn X
  rw [← hF, Degree.add_apply, Bundle.degree_apply, Degree.flat_apply] at maj

  refine le_trans ?_ ((add_le_add maj (le_refl (↑((s.prism Q).fee z a b X + c * rk X)))).trans ?_)
  · rw [add_assoc, ← EReal.coe_add]
    exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by linarith))
  · rw [← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (by linarith only [hfee])

theorem modify [FormComplete R] (s : Specialization v) [s.Good] (hw : v.weight = 1)
    {c : ℝ} {F G : Score Q.Cut} (shifted : F = Q.hn.addConst (-c))
    (hc : ∀ t, IsCompl (F.ge (-t)) (G.gt t))
    (hd : ∀ a b : ℝ, a < b →
      ((s.prism Q).strip a b (G.gt a) ⊓
        (s.prism Q).strip a b (F.gt (-a))) ≤ shift 0 a)
    {V : Set R.Place} (hv : ∀ w ∈ V, v.Coprime w) :
    Nonempty (Correction Q Q.slope V c) := by
  have hF : F = (Q.degree + .flat (-c)).hn := by rw [Degree.hn_add_flat]; exact shifted
  have hl : F.L1 := by rw [hF]; exact Degree.hn_l1 _
  have e := reflected hc
  have hg : G.L1 := by
    unfold Score.L1
    rw [e]
    exact integrable_id_map_neg hl
  have m : G.mean = -F.mean := by
    unfold Score.mean
    rw [e, integral_id_map measurable_neg.aemeasurable, integral_neg]

  obtain ⟨x,z,hx,total,meet,hs,hz⟩ := clip_limit s hw hg
  refine correct_of_form hv hx ⟨?_,?_⟩ ?_
  · change x.deg = c * Q.rank
    rw [m, hF, Degree.mean_hn, Degree.total_add, Degree.total_flat,
      ← Degree.mean_hn, show Q.degree.hn.mean = _ from mean Q,
      show rk (⊤ : Q.Cut) = Q.rank from Sb.rk_top _] at total
    linarith only [total]
  · intro X
    change x.val.d X ≤ _
    have ht := ((Form.continuous_d X).comp (Form.Component.isometry_val Q.form).continuous).tendsto x
    have hu := (tendsto_callPayoff_atTop (hl.integrable_cutLaw X)).comp tendsto_natCast_atTop_atTop
    rw [← add_zero (c * rk X)]
    refine le_of_tendsto_of_tendsto' (ht.comp hz)
      ((continuous_coe_real_ereal.tendsto _).comp (tendsto_const_nhds.add hu)) fun n ↦ ?_
    have h := bound s hw hF hd X (z n) (by linarith [(n.cast_nonneg (α := ℝ))]) (hs n)
    rw [neg_neg] at h
    exact h
  · refine meet.trans (le_of_eq ?_)
    have h := callPayoff_sub_reflect hl 0
    rw [← e, neg_zero, mul_zero, sub_zero] at h
    change _ = F.mean at h
    have k : callPayoff F.law 0 = callPayoff Q.slope c := by
      rw [hF, ← Degree.profit_eq_callPayoff, Degree.profit_add_flat,
        zero_sub, neg_neg, Degree.profit_eq_callPayoff]
    linarith only [m,h,k,Score.callPayoff_add_inf hg 0]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
