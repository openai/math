module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Gaussian
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Shortfall
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Pay

/-!
# Gaussian regression near a hit

Lower deviations bounded via integrated gap below prediction minus
`n²/Λ`, on which the Chernoff bound decays exponentially. Upper
deviation bound at a single threshold is enough.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Play.Ready
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.M Gauss Real MeasureTheory

variable {E : Curve} {g : ℕ} {s : Play E g} (h : s.Ready)
include h

lemma unit_cap {f : s.A.X} (hf : InCap 0 1 f) : InCap (-(s.n:ℝ)) s.n f :=
  ⟨le_trans (anchor_mono (neg_nonpos.mpr h.np.le)) hf.1, le_trans hf.2 (anchor_mono h.np')⟩

variable {a f : s.A.X} (ha : s.IsSmall a) (hf : InCap (-(s.n:ℝ)) s.n f) {z : ℝ}
include hf

private lemma var_bound {M : s.Model} (rf : s.Readable M f) :
    M.c (s.raw f) (s.raw f) ≤ (s.n:ℝ)^2 := by
  have p : 0 ≤ shift f s.n := by
    simpa only [shift_anchor, neg_add_cancel, anchor_zero] using shift_mono (s.n:ℝ) hf.1
  have t := pair_mono_left hf.2 p
  rw [pair_anchor_left,len_shift,pair_shift_right, ← total_obj, h.link.gauss.one] at t
  rw [h.raw_cov rf rf]
  linear_combination t

omit hf in
private lemma tz_id (z : ℝ) :
    T g s.n * tz g s.n z = T g s.n ^ 2 + z := by
  rw [tz,mul_add,mul_div_cancel₀ _ h.Tp.ne',sq]

include ha

private lemma lower_dev (z t : ℝ) :
    gap (s.hit z a) (s.hcut f t) ≤
      exp (-(T g s.n ^ 2) / 2 - z + (s.n:ℝ)^2 / 2 - s.Λ * s.pred f a) * exp (s.Λ * t) := by
  obtain ⟨M,ra,rf⟩ := h.read_two a f
  rw [M.gap_mass (h.reads_hit ra z) (h.reads_hcut rf t), ← exp_add]
  apply M.chernoff (T g s.n • s.std a - s.raw f)
  rintro ω ⟨(hx : tz g s.n z ≤ _),(hy : ¬t ≤ _)⟩
  have ht := h.Tp
  have ly := (div_lt_iff₀' h.Λp).mp (not_le.mp hy)
  simp only [Gauss.Model.c_sub_left, Gauss.Model.c_sub_right, Gauss.Model.c_smul_left,
    Gauss.Model.c_smul_right, h.std_var ra ha, M.symm (s.raw f) (s.std a),
    RV.sub_eval, RV.smul_eval]
  linear_combination T g s.n * hx + ly.le + h.mixed_cov ra rf
    + h.var_bound hf rf / 2 - h.tz_id z

omit hf ha in
private lemma tiny (hz : Window s.n z) :
    exp (-(T g s.n ^ 2) / 2 - z - (s.n:ℝ)^2 / 2) ≤ s.q / N s.n ^ 3 := by
  rw [exp_sub, exp_sub]
  pmoney h only [h.exp_half_le, hz]

lemma upper_dev (hz : Window s.n z) (e : s.pred f a = 0) :
    len (s.hit z a ⊓ s.hcut f (slack s.n)) ≤ s.q / N s.n ^ 3 := by
  apply le_trans _ (h.tiny hz)
  obtain ⟨M,ra,rf⟩ := h.read_two a f
  rw [M.mass (.inf (h.reads_hit ra z) (h.reads_hcut rf _))]
  apply M.chernoff (T g s.n • s.std a + s.raw f)
  rintro ω ⟨(hx : tz g s.n z ≤ _), hy⟩
  have ht := h.Tp
  have ly : (s.n:ℝ)^2 ≤ s.raw f ω :=
    le_trans (by pmoney h only)
      ((le_div_iff₀' h.Λp).mp (show slack s.n ≤ _ from hy))
  simp only [Gauss.Model.c_add_left, Gauss.Model.c_add_right, Gauss.Model.c_smul_left,
    Gauss.Model.c_smul_right, h.std_var ra ha, M.symm (s.raw f) (s.std a),
    RV.add_eval, RV.smul_eval]
  linear_combination T g s.n * hx + ly - h.mixed_cov ra rf + s.Λ * e
    + h.var_bound hf rf / 2 - h.tz_id z

lemma regress (hz : Window s.n z) :
    shortfall (s.hit z a) (s.H f) (s.pred f a) ≤ s.q / N s.n ^ 3 := by
  let t := s.pred f a - (s.n:ℝ)^2 / s.Λ
  have sf : shortfall (s.hit z a) (s.H f) t ≤ (s.q / N s.n ^ 3) / s.Λ := by
    rw [shortfall_eq]
    apply le_trans (integral_mono (shortfall_int ..)
      ((integrableOn_exp_mul_Iic h.Λp t).const_mul _)
      (h.lower_dev ha hf z))
    rw [integral_const_mul, integral_exp_mul_Iic h.Λp, ← mul_div_assoc, ← exp_add]
    refine div_le_div_of_nonneg_right (le_trans (exp_le_exp.mpr ?_) (h.tiny hz)) h.Λp.le
    rw [show s.Λ * t = s.Λ * s.pred f a - (s.n:ℝ)^2 by
      rw [show t = _ from rfl, mul_sub, mul_div_cancel₀ _ h.Λp.ne']]
    exact le_of_eq (by ring)
  have le : t ≤ s.pred f a := sub_le_self _ (div_nonneg (sq_nonneg _) h.Λp.le)
  apply (shortfall_shift _ _ le).trans
  rw [show s.pred f a - t = _ from sub_sub_cancel _ _]
  pmoney h only [sf,h.hit_le ha hz]

omit hf in
lemma high_dev (hf' : InCap 0 1 f) (hz : Window s.n z) (hp : 1 - slack s.n ≤ s.pred f a) :
    shortfall (s.hit z a) (s.H f) 1 ≤ s.q * N s.n ^ (-0.29:ℝ) := by
  apply (shortfall_shift _ _ (h.pred_upper ha hf'.2)).trans
  pmoney h only [hp,h.regress ha (h.unit_cap hf') hz,h.hit_le ha hz,len_nonneg (s.hit z a)]

omit hf ha

/-! Persisting hits to the nearby grid sample, at slightly lower threshold. -/

private lemma off_gap (hz : Window s.n z) {c} (hc : s.Legal c) {r t : ℝ}
    (hr : r ∈ Set.Ioc (0:ℝ) 1) (ht : t ∈ Set.Ioc (0:ℝ) 1)
    (close : |r - t| ≤ binWidth s.n / grids g s.n) :
    gap (s.hit (z + 1 / s.n) (s.small c r)) (s.hit z (s.small c t)) ≤
      s.q / N s.n ^ 3 := by
  obtain ⟨M,rr,rt⟩ := h.read_two (s.small c r) (s.small c t)
  rw [M.gap_mass (h.reads_hit rr _) (h.reads_hit rt _)]
  let X := s.std (s.small c r)
  let Y := s.std (s.small c t)
  let a := T g s.n * s.n ^ 3
  let Z := T g s.n • X + a • (X - Y)
  have vZ : M.c Z Z ≤ T g s.n ^ 2 + (s.n:ℝ)^2 := by
    have x := h.std_var rr ⟨_,hc,_,rfl⟩
    have y := h.std_var rt ⟨_,hc,_,rfl⟩
    have cxy := h.std_cov hc hr ht rr rt
    simp only [Z, Gauss.Model.c_add_left, Gauss.Model.c_add_right,
      Gauss.Model.c_smul_left, Gauss.Model.c_smul_right, Gauss.Model.c_sub_left,
      Gauss.Model.c_sub_right, M.symm Y X, X, Y, cxy, x, y]
    rw [cast_grids] at close
    have b : (2 * T g s.n * a + 2 * a^2) * |r - t| ≤ (s.n:ℝ)^2 := by
      unfold a
      pmoney h only [close,binWidth_le h.three]
    linear_combination b
  apply le_trans _ (h.tiny hz)
  apply M.chernoff Z
  rintro ω ⟨(hx : _ ≤ X ω),(hy : ¬_ ≤ Y ω)⟩
  have p := h.Tp
  have n := h.np
  have pa : 0 < a := by unfold a; positivity
  have e : a * (tz g s.n (z + 1 / s.n) - tz g s.n z) = (s.n:ℝ)^2 := by
    unfold a tz
    field_simp
    ring
  rw [show Z ω = T g s.n * X ω + a * (X ω - Y ω) from by
    simp only [Z, RV.add_eval, RV.smul_eval, RV.sub_eval]]
  linear_combination vZ/2 + T g s.n * hx + a * hx + a * (not_le.mp hy).le
    - e - h.tz_id (z + 1 / s.n) + (one_div_pos.mpr n).le

lemma off_grid (hz : Window s.n z) {todo deck} (d : s.Usable todo deck) (hf : f ∈ s.extra deck) :
    gap (s.hit (z + 1 / s.n) f) (s.peak deck z) ≤ s.q / N s.n ^ 3 := by
  obtain ⟨c,hc,b,r,hr,rfl⟩ := hf
  obtain ⟨i,l,u⟩ := exists_off h.three g b hr
  have ht := Set.Ioo_subset_Ioc_self (h.off_unit b i)
  have r' : r ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨(binL_nonneg h.three b).trans_lt hr.1, l.trans ht.2⟩
  apply (gap_anti_right _ (Finset.le_sup (f := s.hit z) (card_mem hc b i))).trans
  apply h.off_gap hz (d.legal c hc) r' ht
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr l)]
  exact sub_le_iff_le_add'.mpr u

end OAI.NumberTheory.BSD.RADCOM.Find.Play.Ready
