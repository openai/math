module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Slide
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Shell
import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Content
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits NumberField MeasureTheory
open OAI.NumberTheory.RankCircuits.Momentum
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.BSD.RADCOM.CT.Slide
open Fan Dusk Rostrum

variable (a : Slide) (p : Nat.Primes)

lemma k_pos : 0 < a.κ := by
  unfold κ; have := a.ap.eps_pos; positivity

lemma k_le : a.κ ≤ a.ap.eps := by
  unfold κ
  nlinarith [a.ap.eps_pos, a.ap.eps_le]

lemma eps_one : a.ap.eps ≤ 1 :=
  le_of_lt (sub_pos.mp a.ap.pos)

lemma k_one : a.κ ≤ 1 :=
  a.k_le.trans a.eps_one

variable {a} in
lemma Valid.t_pos (h : a.Valid) : 0 < a.T := h.ratio ▸ mul_pos a.ap.v_pos h.d

variable {a} in
lemma Valid.loss_nonneg (h : a.Valid) : 0 ≤ a.loss := by
  unfold loss; have := h.t_pos; have := a.ap.v_pos; positivity

/-- Fan shell endpoints. -/
def lo := a.band.nuHi⁻¹
def hi := a.band.nuLo⁻¹

lemma lo_pos : 0 < a.lo := by unfold lo; positivity

lemma lo_hi : a.lo ≤ a.hi :=
  inv_anti₀ a.band.nuLo_pos a.band.nuLo_lt_nuHi.le

lemma hi_div_lo : a.hi / a.lo = Real.exp a.band.ell := by
  rw [hi, lo, inv_div_inv, OAI.NumberTheory.BSD.RADCOM.Band.nuHi, OAI.NumberTheory.BSD.RADCOM.Band.nuLo, OAI.NumberTheory.BSD.RADCOM.Band.ell, Real.exp_sub]

lemma log_ratio : Real.log (a.hi / a.lo) = a.band.ell := by
  rw [hi_div_lo, Real.log_exp]

lemma hi_le : a.hi ≤ p.val * a.lo := by
  rw [← div_le_iff₀ a.lo_pos, hi_div_lo]
  apply le_trans _ (show (2:ℝ) ≤ p.val from by exact_mod_cast p.property.two_le)
  rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
  exact Real.exp_le_exp.mpr (a.band.ell_le.trans (by linarith [Real.log_two_gt_d9]))

def shell : Set Base :=
  {q | |⟪r a.tilt,q⟫| ∈ Set.Ioo a.lo (p.val * a.lo)}

lemma isShell : Shell p (a.shell p) :=
  ⟨r a.tilt, norm_ne_zero_iff.mp ((norm_r _).symm ▸ one_ne_zero), a.lo, a.lo_pos, rfl⟩

lemma zone_sub : a.zone ⊆ a.shell p := by
  rintro q ⟨l,u⟩
  rw [shell, Set.mem_ofPred, abs_of_pos (a.lo_pos.trans l)]
  exact ⟨l, u.trans_le (a.hi_le p)⟩

lemma zone_meas : MeasurableSet a.zone :=
  measurableSet_Ioo.preimage (show Measurable (fun q => ⟪r a.tilt, q⟫) from by fun_prop)

lemma cone_meas : MeasurableSet a.cone :=
  (a.ap.isOpen_wedge a.tilt).measurableSet

/-- Support for branch demands. -/
def window : Set Base := a.cone ∩ a.zone

lemma window_meas : MeasurableSet a.window := a.cone_meas.inter a.zone_meas

lemma window_sub : a.window ⊆ a.shell p := fun _ h => a.zone_sub p h.2

lemma window_within (x : Base) : Within (a.shell p) (arrow a.window x) :=
  .of_forall fun _ h => (Set.indicator_of_notMem (fun g => h (a.window_sub p g)) _).le

lemma window_licit (x : Base) : Licit (arrow a.window x) := by
  apply Licit.of_int
  exact (integrable_indicator_iff a.window_meas).mpr
    (((a.isShell default).inner_int x).mono_set (a.window_sub default))

lemma depth_off {q : Base} (h : q ∉ a.zone) (s t) : a.depth s t q = 0 := by
  rw [depth, a.psi.zero h, mul_zero]

lemma depth_within (s t) : Within (a.shell p) (a.depth s t) :=
  .of_forall fun _ h => (a.depth_off (fun g => h (a.zone_sub p g)) s t).le

variable {a} in
lemma Valid.depth_nonneg (ha : a.Valid) {s t} (hs : 0 < s) (ht : 0 < t) (q) :
    0 ≤ a.depth s t q :=
  mul_nonneg (mul_nonneg (mul_nonneg hs.le ht.le) ha.t_pos.le) (a.psi.nonneg _)

lemma depth_licit (s t) : Licit (a.depth s t) := by
  apply Licit.of_int
  unfold depth
  apply Integrable.const_mul
  apply ((a.isShell default).arrow_int (r a.tilt)).mono
  · exact (a.psi.measurable.comp (by fun_prop : Measurable fun q => ⟪r a.tilt,q⟫)).aestronglyMeasurable
  · refine .of_forall fun q => ?_
    by_cases h : q ∈ a.zone
    · rw [arrow, Set.indicator_of_mem (a.zone_sub default h), Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (a.psi.nonneg _)]
      exact (a.psi.le h).trans (le_abs_self _)
    · rw [a.psi.zero h, norm_zero]
      exact norm_nonneg _

/-- The pointwise loss density from the radial depth approximation. -/
def err : Base → ℝ :=
  fun q => a.T * a.window.indicator (fun u => ⟪r a.tilt,u⟫ - a.psi ⟪r a.tilt,u⟫) q

variable {a} in
lemma Valid.err_nonneg (ha : a.Valid) (q) : 0 ≤ a.err q :=
  mul_nonneg ha.t_pos.le (Set.indicator_nonneg (fun _ h => sub_nonneg.mpr (a.psi.le h.2)) _)

lemma err_off {q : Base} (h : q ∉ a.window) : a.err q = 0 := by
  rw [err, Set.indicator_of_notMem h, mul_zero]

variable {a} in
lemma Valid.err_bound [Density] (ha : a.Valid) :
    Integrable a.err (Λ Base) ∧ a.m * (∫ q in a.shell p, a.err q ∂Λ Base) ≤ a.loss := by
  have hi : IntegrableOn (fun x => x - a.psi x) (Set.Ioo a.lo a.hi) dR := by
    have i := (integral_dR_id a.lo_pos a.lo_hi).1
    refine i.sub (Integrable.mono i a.psi.measurable.aestronglyMeasurable ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (a.psi.nonneg x)]
    exact le_trans (a.psi.le hx) (le_abs_self _)
  obtain ⟨hi', he⟩ := a.ap.wedge_band a.tilt measurableSet_Ioo
    (fun _ hx => a.lo_pos.trans hx.1) hi
  refine ⟨Integrable.const_mul ((integrable_indicator_iff a.window_meas).mpr hi') _, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun q h => a.err_off fun g => h (a.window_sub p g))]
  unfold err
  rw [integral_const_mul, integral_indicator a.window_meas]
  change (∫ q in a.window, _ ∂Λ Base) = _ * a.psi.error at he
  rw [he, ← a.ap.content_r_eq a.tilt, loss, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha.t_pos.le) (by positivity)
  have he' : a.ap.content a.tilt (r a.tilt) ≤ a.ap.v := by
    refine (a.ap.content_r_le a.tilt).trans ?_
    linarith [mul_le_mul_of_nonneg_right a.ap.eps_le a.ap.v_pos.le, a.ap.v_pos]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (a.ap.content_r_nonneg _)).trans
    (mul_le_mul_of_nonneg_right he' (abs_nonneg _))

/-! ### Centered support functions -/

def H (q : Base) := -(a.d * ⟪z a.tilt,q⟫)
def J (q : Base) := a.H q + a.T * a.psi ⟪r a.tilt,q⟫
def H₂ (q : Base) := max (a.H q) (a.κ * a.H q)
def J₂ (q : Base) := max (a.H₂ q) (a.H q + arrow a.window a.f q)

variable {a} in
lemma Valid.H_le_J (ha : a.Valid) (q) : a.H q ≤ a.J q :=
  le_add_of_nonneg_right (mul_nonneg ha.t_pos.le (a.psi.nonneg _))

lemma J_off {q} (h : q ∉ a.zone) : a.J q = a.H q := by
  rw [J, a.psi.zero h, mul_zero, add_zero]

lemma J₂_off {q} (h : q ∉ a.window) : a.J₂ q = a.H₂ q := by
  rw [J₂, arrow, Set.indicator_of_notMem h, add_zero, H₂]
  exact max_eq_left (le_max_left ..)

lemma site_inner (t) (q : Base) :
    ⟪a.site t,q⟫ = ⟪harbor a.u,q⟫ + t * a.H q := by
  rw [site, H, inner_sub_left, real_inner_smul_left]
  ring

lemma f_inner (q : Base) :
    ⟪a.f,q⟫ = (1 - a.ap.eps) * (a.d * ⟪z a.tilt, q⟫) +
      a.ap.eps * (a.T * ⟪r a.tilt, q⟫) := by
  rw [f, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  ring

lemma eps_interval (x : ℝ) :
    min x (a.κ * x) ≤ a.ap.eps * x ∧ a.ap.eps * x ≤ max x (a.κ * x) := by
  rcases le_total 0 x with hx|hx
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonneg_right a.k_le hx),
      (mul_le_of_le_one_left hx a.eps_one).trans (le_max_left ..)⟩
  · exact ⟨(min_le_left ..).trans
      (by simpa using mul_le_mul_of_nonpos_right a.eps_one hx),
      (mul_le_mul_of_nonpos_right a.k_le hx).trans (le_max_right ..)⟩

namespace Valid
variable {a} (ha : a.Valid) {q : Base}
include ha

lemma cone_chain (h : q ∈ a.cone) :
    0 ≤ ⟪a.f,q⟫ ∧ ⟪a.f,q⟫ ≤ ⟪a.site 1,q⟫ ∧
      ⟪a.site 1,q⟫ ≤ ⟪runup a.u • core,q⟫ := by
  rw [f_inner, site_inner, one_mul, harbor, real_inner_smul_left, real_inner_smul_left,
    inner_core, add_comm _ (a.H q)]
  exact ⟨(a.ap.f_pos ha.d ha.ratio h).le, a.ap.gap ha.slant ha.d ha.ratio ha.cap h⟩

lemma f_off (h : q ∉ a.cone) :
    ⟪a.f,q⟫ ≤ (a.κ * a.H q - a.H q)⁺ := by
  rw [f_inner, H, show ∀ x, a.κ * -x - -x = (1-a.κ) * x by intro; ring]
  exact a.ap.f_off ha.d ha.ratio h

lemma J₂_lower (q : Base) :
    min (a.J q) (a.κ * a.J q) ≤ a.J₂ q := by
  by_cases hz : q ∈ a.zone
  · have hl : a.ap.eps * a.J q ≤ a.H q + ⟪a.f,q⟫ := by
      rw [f_inner, J, H]
      linear_combination
        mul_le_mul_of_nonneg_left (a.psi.le hz) (mul_nonneg a.ap.eps_pos.le ha.t_pos.le)
    apply le_trans ((a.eps_interval _).1.trans hl)
    by_cases hc : q ∈ a.cone
    · have h : q ∈ a.window := ⟨hc,hz⟩
      rw [J₂, arrow, Set.indicator_of_mem h]
      exact le_max_right ..
    · apply le_trans _ (le_max_left ..)
      change _ ≤ a.H₂ q
      calc
        _ ≤ a.H q + (a.κ * a.H q - a.H q)⁺ :=
          add_le_add_right (ha.f_off hc) _
        _ = _ := by rw [H₂, posPart_def, add_max, add_zero, add_sub_cancel, max_comm]
  · rw [a.J_off hz]
    exact (min_le_left ..).trans ((le_max_left ..).trans (le_max_left ..))

lemma J₂_upper (q : Base) :
    a.J₂ q ≤ max (a.J q) (a.κ * a.J q) + a.err q := by
  have h₀ : a.H₂ q ≤ max (a.J q) (a.κ * a.J q) + a.err q :=
    (max_le_max (ha.H_le_J q) (mul_le_mul_of_nonneg_left (ha.H_le_J q) a.k_pos.le)).trans
      (le_add_of_nonneg_right (ha.err_nonneg q))
  by_cases hw : q ∈ a.window
  · refine max_le h₀ ?_
    rw [arrow, Set.indicator_of_mem hw]
    calc
      _ = a.ap.eps * a.J q + a.ap.eps * a.err q := by
        rw [f_inner, J, H, err, Set.indicator_of_mem hw]; ring
      _ ≤ _ := add_le_add (a.eps_interval _).2 (mul_le_of_le_one_left (ha.err_nonneg q) a.eps_one)
  · rw [a.J₂_off hw]; exact h₀
end Valid

lemma pos_scale (x : ℝ) :
    (x - a.κ * x)⁺ = (1-a.κ) * x⁺ := by
  rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ (sub_nonneg.mpr a.k_one), mul_zero,
    sub_mul, one_mul]

lemma H₂_gap (q : Base) :
    (a.H q - a.H₂ q)⁺ + (a.H₂ q - a.κ * a.H q)⁺ = (1-a.κ) * (a.H q)⁺ := by
  rw [posPart_eq_zero.mpr (sub_nonpos.mpr (le_max_left ..)), zero_add, ← pos_scale,
    H₂, ← max_sub_sub_right, sub_self]
  exact max_eq_left (le_max_right ..)

private lemma gap_aux {x y z e : ℝ} (h : min x z ≤ y) (k : y ≤ max x z + e) (he : 0 ≤ e) :
    (x-y)⁺ + (y-z)⁺ ≤ (x-z)⁺ + e := by
  rw [posPart_def, posPart_def, add_max, add_zero, max_add, zero_add]
  refine max_le (max_le ?_ ?_) (max_le ?_ (add_nonneg (posPart_nonneg _) he))
  · rw [sub_add_sub_cancel]
    exact (le_posPart _).trans (le_add_of_nonneg_right he)
  · rw [posPart_def]
    linarith [show max (x-z) 0 = max x z - z by rw [← max_sub_sub_right, sub_self]]
  · rcases min_le_iff.mp h with hlo|hlo
    · exact (sub_nonpos.mpr hlo).trans (add_nonneg (posPart_nonneg _) he)
    · exact (sub_le_sub_left hlo _).trans ((le_posPart _).trans (le_add_of_nonneg_right he))

variable {a} in
lemma Valid.J₂_gap (ha : a.Valid) (q : Base) :
    (a.J q - a.J₂ q)⁺ + (a.J₂ q - a.κ * a.J q)⁺ ≤
      (1-a.κ) * (a.J q)⁺ + a.err q := by
  rw [← pos_scale]
  exact gap_aux (ha.J₂_lower q) (ha.J₂_upper q) (ha.err_nonneg q)

end OAI.NumberTheory.BSD.RADCOM.CT.Slide
