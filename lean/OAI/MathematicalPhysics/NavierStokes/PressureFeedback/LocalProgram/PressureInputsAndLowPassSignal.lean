module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.PressureEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.SpatialPortEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Loop.Beat
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.LocalProgram

open Analysis.AsymptoticField Set PressureLaw Ports HarmonicTransfer Slot
open scoped FastCol FastVJet

variable [Scale] [Params]

/-! ## Basic incident lemmas -/

section
variable {d m : ℝ}

theorem Tone.zero {l r : 𝓡} (hd : 0 ≤ d) (hm : 0 ≤ m) : Tone l r 0 d m where
  reg := .const _
  bound _ _ := by
    rw [Pi.zero_apply, norm_zero]
    unfold peak
    positivity
  cover := by
    refine ⟨fun _ => 0, .const _, fun _ _ => le_rfl, by simp, ?_, ?_⟩
    · intro s _ t _
      rw [intervalIntegral_const, smul_zero, norm_zero]
      positivity
    · simpa [intervalIntegral_const]

theorem Play.clean [VJet.ColFunctions] {β : Line} (h : Play β d) (p : Path) :
    Clean p 0 0 β d d where
  floor := h.nonneg
  price := le_rfl
  actuator := h
  solo lt := (lt_irrefl _ lt).elim
  regular := .zero h.nonneg h.nonneg
  singular := .zero h.nonneg h.nonneg
  onset := rfl
  jzero _ _ _ := rfl
  tag _ _ _ := by simp [h.nonneg]
  anchor _ _ := regField_zero_apply _

@[simp] theorem lp_zero : lp 0 = 0 := by
  funext t
  simp [lp, intervalIntegral_const]

variable [VJet.ColFunctions]

/-- Beat invisibility after evaluation along a path whose jet has a gentle
width, here compatible with testing as Soft on the same loop. -/
theorem beat_spread {l : Loop} {f : Line} {Y : Path} {r : 𝓡}
    (hf : l.Beat f) (hy : RegularOn Y l.U)
    (j : ∀ t ∈ l.span, JetBound l.step Y t ‖r‖) :
    l.Beat (fun t => spreadField r (f t) (Y t)) := by
  exact hf.vary (fun t => (VJet.cevalL (r⁻¹ • Y t)).toLinearMap)
    (fun k => ⟨reg_spread r (.const k) hy, ‖k‖,
      fun t ht => jet_spread (JetBound.const k) (j t ht)⟩)

end

/-! ## A little exposure before readout

Cavity onset at 1, rise is time around 1 in units of an old
clearance scale. All lookbacks here are much shorter.
-/

theorem start_tail : start ≤ tailI := hand_mono (by norm_num)
theorem tail_lt_one : tailI < 1 := hand_lt_one (by simp)
theorem start_lt_one : start < 1 := start_tail.trans_lt tail_lt_one
theorem cavity_span : cavity ⊆ span := Icc_subset_Icc_left start_lt_one.le

theorem cavity_exposure : cavity ⊆ exposure := fun _ ht =>
  ⟨Icc_subset_hours ⟨zero_le_one.trans ht.1, ht.2⟩, .inl ht.1⟩

/-- Transition coordinate at cavity onset. -/
def rise (t : 𝓡) := (t - 1) / gap 306

theorem regular_rise : Regular rise := by
  unfold rise
  simp only [div_eq_mul_inv]
  fun_prop

variable [FarApart] in
theorem rise_exposure {t} (ht : t ∈ hours) (h : -10 ≤ rise t) :
    t ∈ exposure := by
  refine ⟨ht, ?_⟩
  rcases le_total 1 t with he | he
  · exact .inl he
  have hp := (le_div_iff₀ (cpowN_pos _)).mp h
  have hn := norm_mono (neg_nonneg.mpr (sub_nonpos.mpr he)) (neg_le_neg hp)
  rw [norm_neg, norm_neg, norm_mul, norm_neg, norm_ofNat_col, one_mul] at hn
  exact .inr (hn.trans_lt (by trop))

theorem cavity_rise {t} (ht : t ∈ cavity) : 0 ≤ rise t :=
  div_nonneg (sub_nonneg.mpr ht.1) (cpowN_pos _).le

/-! ## The low-pass -/

theorem regular_down [VJet.ColShiftBounds] {h : Line}
    (hh : Regular h) : Regular (fun t => down t (h t)) := by
  have hx : Regular (fun t => Rc⁻¹ • Slot.center t) := by unfold Slot.center; fun_prop
  exact (VJet.regular_cdown highPort Nscl).after
    (f := fun t => (Rc⁻¹ • Slot.center t, h t)) (hx.prod hh)

/-- Smoothing cutoff, derivative gives the one-sided kernel. -/
def hatch (t s : 𝓡) := cstep (lag t s - 1)

abbrev slit := gap 604

theorem slit_pos : 0 < slit := cpowN_pos _

theorem hatch_zero {t s} (h : t ≤ s) : hatch t s = 0 :=
  cstep_zero_of_nonpos (sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) slit_pos.le).trans zero_le_one))

theorem hatch_one {t s} (h : 2 * slit ≤ t - s) : hatch t s = 1 :=
  cstep_one_of_one_le (le_sub_iff_add_le.mpr (by
    rw [one_add_one_eq_two]
    exact (le_div_iff₀ slit_pos).mpr h))

theorem weight_window {t s} (h : weight t s ≠ 0) :
    slit ≤ t - s ∧ t - s < 2 * slit := by
  have hm : lag t s - 1 ∈ Ioo 0 1 := by
    by_contra hn
    apply h
    rw [weight, ← stepDot, stepDot_silent hn, zero_div]
  exact ⟨(one_le_div slit_pos).mp (sub_pos.mp hm.1).le,
    (div_lt_iff₀ slit_pos).mp ((sub_lt_iff_lt_add.mp hm.2).trans_eq one_add_one_eq_two)⟩

theorem hatch_deriv (t s : 𝓡) :
    HasDerivAt (fun t => hatch t s) (weight t s) t := by
  rw [weight, div_eq_mul_one_div]
  exact (hasDerivAt_cstep (lag t s - 1)).comp t
    ((((hasDerivAt_id' t).sub_const s).div_const slit).sub_const 1)

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {l r : X → 𝓡} {S : Set X}

theorem reg_hatch (hl : RegularOn l S) (hr : RegularOn r S) :
    RegularOn (fun x => hatch (l x) (r x)) S := by
  simp only [hatch, lag, div_eq_mul_inv]
  fun_prop

theorem reg_weight (hl : RegularOn l S) (hr : RegularOn r S) :
    RegularOn (fun x => weight (l x) (r x)) S := by
  simp only [weight, lag, div_eq_mul_inv]
  exact (regular_stepDot.after
    (((hl.sub hr).mul (.const _)).sub (.const _))).mul (.const _)

theorem jet_weight {x : X}
    (hl : CJetOffset S l x ‖slit‖) (hr : CJetOffset S r x ‖slit‖) :
    JetBound S (fun x => weight (l x) (r x)) x ‖slit‖⁻¹ := by
  let z x := lag (l x) (r x) - 1
  have m : CJetOffset S z x 1 :=
    (((hl.sub_same hr).div_const _).sub_const 1).mono (by trop)
  have j := (jetNorm_stepDot (z x)).mono_set
    (fun _ hv => mem_closedBall_zero_iff.mpr hv)
  simp only [weight, div_eq_mul_inv]
  exact ((j.comp_offset m).mul (JetBound.const _)).mono (by rw [one_mul, norm_inv])
end

open Metric

theorem jet_weight_left (t s : 𝓡) :
    JetBound (closedBall 0 ‖slit‖) (fun t => weight t s) t ‖slit‖⁻¹ :=
  (jet_weight (CJetOffset.id_box t (norm_nonneg _))
    ((CJetOffset.const s).mono (norm_nonneg _))).mono_set
      (fun _ hv => mem_closedBall_zero_iff.mp hv)

theorem weight_lip (t s u : 𝓡) :
    ‖weight u s - weight t s‖ ≤ ‖u - t‖ * (‖slit‖⁻¹ / ‖slit‖) :=
  (reg_weight .id (.const _)).lip_of_cjet isOpen_univ (fun _ _ => trivial)
    (norm_pos_iff.mpr slit_pos.ne') (fun _ _ => jet_weight_left ..)

/-! ### Primitive formula -/

variable [VJet.ColShiftBounds]

/-- Transfer h and apply a scalar weight. -/
abbrev tune (h : Line) (w : 𝓡 → 𝓡) := fun s => w s • down s (h s)

lemma regular_tune {h : Line} (hh : Regular h) {w : 𝓡 → 𝓡} (hw : Regular w) :
    Regular (tune h w) := hw.smul (regular_down hh)

lemma regular_joint {h : Line} (hh : Regular h) :
    Regular (fun p : 𝓡 × 𝓡 => tune h (weight p.1) p.2) :=
  (reg_weight RegularOn.id.fst RegularOn.id.snd).smul ((regular_down hh).after RegularOn.id.snd)

theorem regular_lp {h : Line} (hh : Regular h) : Regular (lp h) :=
  ((regular_joint hh).mono (subset_univ _)).intervalIntegral_const_open isOpen_univ

/-- Primitive error at the endpoint, in window form. -/
def backwash (h : Line) (t : 𝓡) :=
  intervalIntegral start t (tune h (fun s => hatch t s - 1))

theorem intervalIntegral_lp {h : Line} (hh : Regular h) {t} (ht : t ∈ span) :
    intervalIntegral start t (fun u => lp h u - down u (h u)) = backwash h t := by
  have r := reg_hatch (RegularOn.const (S := univ) t) RegularOn.id
  have hp : intervalIntegral start t (lp h) = intervalIntegral start t (tune h (hatch t)) := by
    -- Integrate the weight in its first variable to get the hatch.
    have trim (s) (hs : s ∈ uIcc t finish) : tune h (hatch t) s = 0 := by
      rw [tune, hatch_zero ((uIcc_of_le ht.2).subset hs).1, zero_smul]
    rw [(regular_tune hh r).ni.intervalIntegral_extend ordConnected_univ trivial trivial trivial trim]
    refine (intervalIntegral_swap (F := fun t => tune h (weight t))
      ((regular_joint hh).ni.mono (subset_univ _))).trans (intervalIntegral_congr ?_)
    intro s hs
    let v := down s (h s)
    have hz := hatch_zero ((uIcc_of_le start_lt_finish.le).subset hs).1
    simp only [tune]
    rw [intervalIntegral_eq_sub (((reg_hatch .id (.const s)).smul (.const v)).ni)
      (fun _ _ => ((hatch_deriv _ s).smul_const v).hasDerivWithinAt),
      hz, zero_smul, sub_zero]
  have nw := (regular_down hh).ni.mono (subset_univ (uIcc start t))
  rw [intervalIntegral_sub ((regular_lp hh).ni.mono (subset_univ _)) nw, hp,
    ← intervalIntegral_sub ((regular_tune hh r).ni.mono (subset_univ _)) nw]
  unfold backwash tune
  simp only [sub_smul, one_smul]

/-! ### Lookback safety -/

variable [FarApart]

theorem down_le {t} (ht : t ∈ span) (hz : -10 ≤ rise t) (j : Jet) :
    ‖down t j‖ ≤ ‖Nscl‖⁻¹ * ‖j‖ := by
  have h : ‖t - 1‖ ≤ ‖Nscl‖⁻¹ ^ 2 := by
    rcases (rise_exposure (Icc_subset_hours ⟨start_pos.le.trans ht.1, ht.2⟩) hz).2 with h | h
    · exact (norm_mono (sub_nonneg.mpr h) (sub_le_sub_right ht.2 1)).trans_eq norm_last_sub_one
    trop
  have hp : ‖Rc⁻¹ • Slot.center t‖ ≤ 1 := by
    rw [norm_smul, norm_center]
    trop
  refine ((down t).le_opNorm j).trans (mul_le_mul_of_nonneg_right
    ((VJet.norm_cdown_le _ (by trop) _).trans ?_) (norm_nonneg _))
  rw [max_eq_left hp, one_pow, mul_one]

omit [VJet.ColShiftBounds] in
theorem rise_near {t s} (h : ‖t - s‖ ≤ ‖slit‖) : rise t - 1 ≤ rise s := by
  by_contra! hn
  have lt : 1 < rise t - rise s := lt_sub_comm.mp hn
  have k := norm_mono zero_le_one lt.le
  rw [rise, rise, ← sub_div, sub_sub_sub_cancel_right, norm_div, norm_one] at k
  trop

omit [VJet.ColShiftBounds] [FarApart] in
theorem slit_near {t s} (h : s ≤ t) (h' : t - s ≤ 2 * slit) : ‖t - s‖ ≤ ‖slit‖ := by
  refine (norm_mono (sub_nonneg.mpr h) h').trans ?_
  rw [norm_mul, norm_ofNat_col, one_mul]

omit [VJet.ColShiftBounds] in
theorem weight_rise {t s} (h : weight t s ≠ 0) : rise t - 1 ≤ rise s :=
  let w := weight_window h
  rise_near (slit_near (sub_nonneg.mp (slit_pos.le.trans w.1)) w.2.le)

/-! ### Prices -/

namespace Tone

variable {d : ℝ} {h : Line} (hh : Tone start finish h d d)
include hh

/-- Price a scalar time weight while protected on the transfer side. -/
theorem charge {w : 𝓡 → 𝓡} (hw : Regular w)
    {A : ℝ} (ha : ∀ s, ‖w s‖ ≤ A) {l t} (sub : uIcc l t ⊆ span)
    (protected_side : ∀ s ∈ uIcc l t, w s ≠ 0 → -10 ≤ rise s)
    {v} (hv : Cover start finish h d d v) :
    ‖intervalIntegral l t (tune h w)‖ ≤ (A * ‖Nscl‖⁻¹) * ‖intervalIntegral l t v‖ := by
  have hA := (norm_nonneg _).trans (ha t)
  refine norm_intervalIntegral_le_norm_intervalIntegral
    ((regular_tune hh.reg hw).ni.mono (subset_univ _))
    (hv.ni.mono sub) (fun _ hs => hv.nonneg _ (sub hs)) (by trop) ?_
  intro s hs
  by_cases e : w s = 0
  · rw [tune, e, zero_smul, norm_zero]
    trop
  have bound := down_le (sub hs) (protected_side s hs e) (h s)
  unfold tune
  trop [bound, hv.major _ (sub hs), ha s, hA]

/-- Pricing a short lookback, exploiting the short-time mass bound.
Average uses the full integral; for backwash only through t. -/
theorem window_bound (hd : 0 ≤ d) {t} (ht : t ∈ span) (hz : -4 ≤ rise t)
    {b} (hb : t ≤ b) {w : 𝓡 → 𝓡} (hw : Regular w)
    (window : ∀ s, s ≤ b → w s ≠ 0 → s ≤ t ∧ t - s ≤ 2 * slit)
    {A : ℝ} (ha : ∀ s, ‖w s‖ ≤ A) :
    ‖intervalIntegral start b (tune h w)‖ ≤ (A * ‖Nscl‖⁻¹) * (‖slit‖ * d) := by
  obtain ⟨v, hv⟩ := hh.cover
  -- Trim to [l,t].
  let l := start ⊔ (t - 2 * slit)
  have le : l ≤ t := sup_le ht.1 (sub_le_self _ (by have := slit_pos; positivity))
  have hl : l ∈ span := ⟨le_sup_left, le.trans ht.2⟩
  have r := (regular_tune hh.reg hw).ni.mono (subset_univ (Icc start b))
  have e : intervalIntegral start b (tune h w) = intervalIntegral l t (tune h w) := by
    refine r.intervalIntegral_eq_of_support ordConnected_Icc
      ⟨le_rfl, ht.1.trans hb⟩ ⟨ht.1.trans hb, le_rfl⟩
      ⟨le_sup_left, le.trans hb⟩ ⟨ht.1, hb⟩ (fun s hs he => ⟨hs, ?_⟩)
    have j := window s hs.2 (left_ne_zero_of_smul he)
    exact ⟨sup_le hs.1 (sub_le_comm.mp j.2), j.1⟩
  rw [e]
  have near s (hs : s ∈ uIcc l t) : ‖t - s‖ ≤ ‖slit‖ :=
    let ⟨h₁, h₂⟩ := (uIcc_of_le le).subset hs
    slit_near h₂ (sub_le_comm.mp (le_sup_right.trans h₁))
  have hz' : -10 ≤ rise t - 1 := le_sub_iff_add_le.mpr (le_trans (by norm_num) hz)
  exact (hh.charge hw ha (ordConnected_Icc.uIcc_subset hl ht)
    (fun s hs _ => hz'.trans (rise_near (near s hs))) hv).trans
      (by trop [hd, hv.mass l hl t ht, near l left_mem_uIcc, (norm_nonneg _).trans (ha t)])

theorem lp_bound (hd : 0 ≤ d) {t} (ht : t ∈ span) (hz : -4 ≤ rise t) :
    ‖lp h t‖ ≤ ‖Nscl‖⁻¹ * d := by
  have rwgt := reg_weight (RegularOn.const (S := univ) t) RegularOn.id
  refine (hh.window_bound hd ht hz ht.2 rwgt ?_ (fun _ => (jet_weight_left ..).norm)).trans (by trop)
  intro s _ hn
  have j := weight_window hn
  exact ⟨sub_nonneg.mp (slit_pos.le.trans j.1), j.2.le⟩

theorem backwash_bound (hd : 0 ≤ d) {t} (ht : t ∈ span) (hz : -4 ≤ rise t) :
    ‖backwash h t‖ ≤ (cost 600)⁻¹ * d :=
  (hh.window_bound hd ht hz le_rfl ((reg_hatch (.const t) .id).sub (.const 1))
    (fun _ hs hn => ⟨hs, le_of_not_ge fun he => hn (sub_eq_zero.mpr (hatch_one he))⟩)
    (fun _ => um_sub (cjet_cstep _).norm (by simp))).trans (by trop)

/-- Here just the total mass is enough; we spend the more expensive
slope of the kernel. -/
theorem lp_lip {t u} (ht : -4 ≤ rise t) (hu : -4 ≤ rise u) :
    ‖lp h u - lp h t‖ ≤ ‖u - t‖ * cost 605 * d := by
  obtain ⟨v, hv⟩ := hh.cover
  have r t : Regular (weight t) := reg_weight (.const t) .id
  have f t := (regular_tune hh.reg (r t)).ni.mono (subset_univ (uIcc start finish))
  have e : lp h u - lp h t = intervalIntegral start finish
    (tune h (fun s => weight u s - weight t s)) := by
    refine (intervalIntegral_sub (f u) (f t)).symm.trans ?_
    exact intervalIntegral_congr fun _ _ => (sub_smul _ _ _).symm
  rw [e]
  refine (hh.charge ((r u).sub (r t)) (fun _ => weight_lip ..)
    ((uIcc_of_le start_lt_finish.le).subset) ?_ hv).trans
      (by trop [hv.total, (norm_nonneg _).trans hv.total])
  intro s _ ne
  by_contra hz
  have z t (ht : -4 ≤ rise t) : weight t s = 0 := by
    by_contra hn
    exact hz ((le_sub_iff_add_le.mpr (le_trans (by norm_num) ht)).trans (weight_rise hn))
  exact ne (by rw [z u hu, z t ht, sub_zero])

end Tone

/-- In the cavity: controlled LP even for tall inputs; in primitive
also good accuracy. -/
theorem Tone.quietLP {h d} (hd : 0 ≤ d) (hh : Tone start finish h d d) :
    QuietLP h d := by
  have z t (ht : t ∈ cavity) : -4 ≤ rise t := le_trans (by norm_num) (cavity_rise ht)
  refine ⟨regular_lp hh.reg, fun _ ht => hh.lp_bound hd (cavity_span ht) (z _ ht),
    fun a ha b hb => ?_⟩
  have hw t (ht : t ∈ cavity) := hh.backwash_bound hd (cavity_span ht) (z _ ht)
  rw [← ((regular_lp hh.reg).sub
    (regular_down hh.reg)).ni.intervalIntegral_sub_intervalIntegral ordConnected_univ
    (mem_univ start) trivial trivial, intervalIntegral_lp hh.reg
      (cavity_span hb), intervalIntegral_lp hh.reg (cavity_span ha)]
  exact um_sub (hw b hb) (hw a ha)

end PressureFeedback.LocalProgram

end

end OAI.MathematicalPhysics.NavierStokes
