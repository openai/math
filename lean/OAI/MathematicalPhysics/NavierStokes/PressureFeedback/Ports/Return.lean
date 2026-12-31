module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Warp
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Clock transfers

Geometry of time transfers for ports, including through the final warp.

* φ goes forward one level and preserves sharp widths.
* ψ preserves sharp widths coming back when not too late.
* At the end we read via warp: this is **constant** in the suffix,
  so the apparent issue with widths coming back doesn't matter.
* Warp's transition through its braking zone is away from sharp
  windows.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Ports

open Analysis.AsymptoticField HarmonicTransfer Slot Set
open Real (exp)
open scoped FastCol FastNormed

variable [Scale] [p : Params]

variable {s t : 𝓡} {k : ℕ}

theorem reach_origin (hk : k ≤ suffixLevel) : reach (phi^[k] 0) = ‖beat k‖ := by
  rw [reach, norm_phi_iter_sub_last, zero_sub, norm_neg, norm_last, one_mul,
    max_eq_left (norm_beat_le hk)]

theorem reach_late (hk : k ≤ suffixLevel) (ht : t ∈ hours) (hl : 0 ≤ psi^[k] t) :
    reach t ≤ ‖beat k‖ :=
  (reach_le ht (phi_iter_le.mpr hl)).trans_eq (reach_origin hk)

/-- Natural compression rate. -/
theorem phi_reach (t) : reach t / ‖Nscl‖ ^ 2 ≤ reach (phi t) := by
  rw [reach, ← max_div_div_right (sq_nonneg _)]
  apply max_le _ ((div_le_self horizon_pos.le (by trop [])).trans (horizon_le_reach _))
  have e := phi_sub_phi t last
  rw [phi_last] at e
  rw [reach, e, norm_div, norm_pow]
  exact le_max_left _ _

/-- Reverse compression before suffix. -/
theorem psi_reach (he : psi^[suffixLevel] t ≤ 0.4) :
    reach t * ‖Nscl‖ ^ 2 ≤ reach (psi t) := by
  have h := one_le_gap he
  rw [norm_psi_iter_sub_last, one_le_div (norm_beat_pos _)] at h
  rw [reach, max_eq_left h]
  have e := psi_sub_psi t last
  rw [psi_last] at e
  rw [reach, e, norm_mul, norm_pow]
  exact le_max_left _ _

theorem warp_before (ht : t ≤ 1) : warp t = t :=
  warp_through (ht.trans one_le_depth_zero)

theorem warp_after (ht : 1 ≤ t) : 1 ≤ warp t :=
  (warp_before le_rfl).symm.trans_le (warp_mono ht)

theorem warp_head (ht : t ∈ head) : warp t ∈ hours := by
  have hw : warp t ∈ head := by
    rcases le_total t 1 with h | h
    · rwa [warp_before h]
    · exact .inl (zero_le_one.trans (warp_after h))
  exact mem_hours.mpr
    ⟨mem_head.mp hw, .le ((warp_lt_last t).trans last_lt_endpoint).le⟩

theorem warp_hours : MapsTo warp hours hours := fun _ ht => warp_head ht.1

theorem warp_psi_hours (ht : 1 ≤ t) : warp (psi t) ∈ hours :=
  warp_head (.inl (phi_le.mp (phi_zero.trans_le ht)))

omit [Scale] in
theorem depth_le_suffix : Ex.depth ≤ suffixLevel := Nat.le_succ _

theorem warp_near_hours (ht : t ∈ hours) : ‖warp t - t‖ ≤ ‖beat Ex.depth‖ := by
  rw [norm_sub_rev]
  rcases le_total t last with h | h
  · exact warp_near h
  refine um_trans ((hours_right ht h).trans horizon_lt_beat_depth.le) ?_
  exact (norm_mono (sub_nonneg.mpr (warp_lt_last t).le)
    (sub_le_sub_left (warp_mono h) last)).trans (warp_near le_rfl)

/-- Warp reads inside this shorter clock. -/
def calm : Set 𝓡 := {t | t ∈ hours ∧ Fringe 1 (psi^[Ex.depth] t) 0.5}

theorem warp_calm : MapsTo warp hours calm := by
  intro t ht
  exact ⟨warp_hours ht, .le ((psi_iter_le.mpr (warp_max t)).trans (by norm_num))⟩

theorem calm_before (ht : t ∈ calm) : t < phi^[Ex.depth] 1 :=
  psi_iter_lt.mp (ht.2.upper (by norm_num) (by norm_num))

theorem calm_openRep : OpenRep calm := by
  have h (k) : NearlyInternal (psi^[k]) := by
    induction k with
    | zero => exact NearlyInternalOn.id
    | succ k ih =>
      rw [Function.iterate_succ]
      exact ih.comp regular_psi.ni (mapsTo_univ _ _)
  exact hours_openRep.inter ((Fringe.openRep_left one_pos _).preimage (h _))

theorem psi_hours (ht : 1 ≤ t) (he : psi^[suffixLevel] t ≤ 0.5) : psi t ∈ hours :=
  have h : psi t < last := by
    rw [psi_lt, phi_last]
    apply (psi_strictMono.iterate suffixLevel).lt_iff_lt.mp
    rw [psi_iter_last]
    exact he.trans_lt ((show (0.5 : 𝓡) < 1 by norm_num).trans one_lt_last)
  Icc_subset_hours ⟨phi_le.mp (phi_zero.trans_le ht), h.le⟩

/-- Reading at or later than this in warp's normalized level is constant. -/
theorem warp_const (ht : 0.0015 ≤ psi^[Ex.depth] t) :
    warp t = phi^[Ex.depth] (freeze 0.0015) := by rw [warp, freeze_const ht]

theorem half_lt_phi [FarApart] (ht : t ∈ hours) : 0.5 < phi t :=
  lt_trans (by norm_num) (ExposureLaw.later (ExposureLaw.phi ⟨_, ht, rfl⟩))

namespace Dial.OK

variable [FarApart] {d : Dial} (hd : d.OK)
include hd

/-! ## Same-day near late markers -/

theorem same_beat (hk : k ≤ suffixLevel) (ht : t ∈ hours) (hl : 0 ≤ psi^[k] t)
    (hs : d.clock.same t s) :
    ‖psi^[k] s - psi^[k] t‖ < 1 := by
  rw [psi_iter_sub, norm_div, div_lt_one (norm_beat_pos k)]
  exact lt_of_le_of_lt hs ((hd.span_lt_reach t).trans_le (reach_late hk ht hl))

theorem same_after {c} (hk : k ≤ suffixLevel) (ht : t ∈ hours) (hs : d.clock.same t s)
    (hc : 0 ≤ c) (hl : c ≤ psi^[k] t) :
    Fringe 1 c (psi^[k] s) :=
  (Fringe.ball' (hd.same_beat hk ht (hc.trans hl) hs)).of_le hl

theorem same_before {c} (hk : k ≤ suffixLevel) (ht : t ∈ hours) (hs : d.clock.same t s)
    (hc : 0 ≤ c) (he : Fringe 1 (psi^[k] t) c) :
    Fringe 1 (psi^[k] s) c := by
  rcases le_total (psi^[k] s) 0 with h | h
  · exact .le (h.trans hc)
  exact (Fringe.ball' (hd.same_beat hk (hd.same_hours ht hs) h (hd.clock.symm ht hs))).trans he

theorem same_calm (ht : t ∈ calm) (hs : d.clock.same t s) : s ∈ calm :=
  ⟨hd.same_hours ht.1 hs, hd.same_before depth_le_suffix ht.1 hs (by norm_num) ht.2⟩

theorem calm_clock : (d.clock.restrict calm).OK :=
  hd.clock.restrict calm_openRep (fun _ ht => ht.1) hd.same_calm

/-! ## Forward clock -/

theorem phi_level (ht : d.Level k t) :
    d.Level (min (k + 1) suffixLevel) (phi t) := by
  rcases ht.le.lt_or_eq with hk | rfl
  · rw [min_eq_left (show k + 1 ≤ suffixLevel from hk)]
    refine ⟨hk, ?_⟩
    rw [Function.iterate_succ_apply, psi_phi]
    exact hd.window_subset_windowAt (ht.normal hk)
  rw [min_eq_right (Nat.le_succ _)]
  refine ⟨le_rfl, ?_⟩
  rw [windowAt_suffix]
  refine ⟨?_, (phi_hours (hd.level_hours ht)).2⟩
  rcases le_total t last with h | h
  · exact mem_sharpLeft.mpr ((mem_sharpLeft.mp (windowAt_left ht.mem)).trans_le
      (psi_mono.iterate _ (le_phi h)))
  have hl : (0.002 : 𝓡) ≤ last := (show (0.002 : 𝓡) ≤ 1 by norm_num).trans one_lt_last.le
  exact .inl (hl.trans ((psi_iter_last _).symm.trans_le
    (psi_mono.iterate _ (phi_last.symm.trans_le (phi_mono h)))))

omit [FarApart] in
theorem phi_base (t) : d.base t / ‖Nscl‖ ^ 2 ≤ d.base (phi t) := by
  rw [base, base, div_right_comm]
  exact div_le_div_of_nonneg_right (phi_reach t) hd.load_pos.le

theorem phi_width {w} (hw : w ∈ d.width t) : w / Nscl ^ 2 ∈ d.width (phi t) := by
  rcases hw with h | ⟨k, ht, hw⟩
  · left
    rw [norm_div, norm_pow]
    exact (div_lt_div_of_pos_right h (by trop [])).trans_le (hd.phi_base t)
  refine .inr ⟨_, hd.phi_level ht, ?_⟩
  rw [abs_div, abs_of_pos (pow_pos Nscl_pos _)]
  refine le_trans ?_ (hd.radius_anti (min_le_left ..))
  rw [radius_succ]
  exact div_le_div_of_nonneg_right hw (sq_nonneg _)

/-! ## Backwards clock, before warp has frozen -/

theorem window_lt_one (ht : t ∈ d.window) : t < 1 :=
  (hd.window_upper ht).trans (by norm_num)

theorem prior_level (ht : 1 ≤ t) (he : psi^[suffixLevel] t ≤ 0.0019)
    (hk : d.Level k t) : ∃ i, k = i + 1 ∧ d.Level i (psi t) := by
  have hk' : k < suffixLevel := by
    apply lt_of_le_of_ne hk.le
    rintro rfl
    exact hk.psi_lower.not_ge he
  cases k with
  | zero => exact ((hd.window_lt_one (level_zero.mp hk)).not_ge ht).elim
  | succ i =>
    exact ⟨i, rfl, le_of_lt (Nat.lt_of_succ_lt hk'),
      hd.window_subset_windowAt (hk.normal hk')⟩

omit [FarApart] in
theorem psi_base (he : psi^[suffixLevel] t ≤ 0.0019) :
    d.base t * ‖Nscl‖ ^ 2 ≤ d.base (psi t) := by
  rw [base, base, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (psi_reach (he.trans (by norm_num))) hd.load_pos.le

theorem psi_width {w} (ht : 1 ≤ t) (he : psi^[suffixLevel] t ≤ 0.0019) (hw : w ∈ d.width t) :
    w * Nscl ^ 2 ∈ d.width (psi t) := by
  rcases hw with h | ⟨k, hk, hw⟩
  · left
    rw [norm_mul, norm_pow]
    exact (mul_lt_mul_of_pos_right h (by trop [])).trans_le (hd.psi_base he)
  obtain ⟨i, rfl, hi⟩ := hd.prior_level ht he hk
  refine .inr ⟨_, hi, ?_⟩
  rw [abs_mul, abs_of_pos (pow_pos Nscl_pos _), ← le_div_iff₀ (pow_pos Nscl_pos _), ← radius_succ]
  exact hw

/-- The case not covered by ψ clock transfer: with warp, the read is frozen. -/
theorem warp_psi_const (ht : t ∈ hours) (hl : 0.0019 ≤ psi^[suffixLevel] t)
    (hs : d.clock.same t s) :
    warp (psi s) = warp (psi t) := by
  have h := hd.same_after le_rfl ht hs (by norm_num) hl
  have h' := h.lower (by norm_num : (0.0015 : 𝓡) < 0.0019) (by norm_num)
  exact (warp_const h'.le).trans (warp_const (hl.trans' (by norm_num))).symm

/-! ## Warp on levels -/

theorem level_early (hk : k < Ex.depth) (ht : d.Level k t) :
    t ≤ phi^[Ex.depth] 0 := by
  apply le_trans _ (phi_iter_mono last_pos.le (show k + 1 ≤ Ex.depth from hk))
  change t ≤ phi^[k + 1] 0
  rw [Function.iterate_succ_apply, phi_zero]
  exact psi_iter_le.mp (hd.window_lt_one (ht.normal (hk.trans_le depth_le_suffix))).le

theorem warp_level_id (ht : d.Level k t) (hk : k < Ex.depth) : warp t = t :=
  warp_through (hd.level_early hk ht)

omit [FarApart] in
theorem default_span_warp (ht : t ∈ hours) (hn : ¬ ∃ k, d.Level k t) :
    d.span t ≤ d.span (warp t) := by
  rw [span_default hn]
  apply le_trans _ (hd.base_le_span _)
  exact div_le_div_of_nonneg_right (reach_le ht (warp_le t)) hd.load_pos.le

/-- Plenty of room at span rates for Paper II rapid histories. -/
theorem span_rapid (ht : t ∈ hours) :
    rapid t * d.span t < exp (-p.B 299) := by
  trop [rapid_pos t, reach_mul_rapid ht, hd.span_sharp t]

theorem span_warp_jet (ht : t ∈ hours) :
    PositiveOrderJetBound {v | ‖v‖ ≤ d.span t} warp t {v | ‖v‖ ≤ d.span t} := by
  have h : Slot.inner t ≤ (d.span t)⁻¹ := by
    have hir : Slot.inner t ≤ rapid t := envelope_depth_mono t (Nat.sub_le _ _)
    apply hir.trans
    trop [hd.span_pos t, hd.span_rapid ht]
  simpa only [Match.steps, inv_inv] using jet_warp h

end Dial.OK

theorem warp_level_const {d : Dial} (ht : d.Level k t) (hk : Ex.depth ≤ k) :
    warp t = phi^[Ex.depth] (freeze 0.0015) := by
  apply warp_const
  rw [← phi_iter_le]
  have h' : (0.0015 : 𝓡) ≤ last := le_trans (by norm_num) one_lt_last.le
  exact (phi_iter_mono h' hk).trans (phi_iter_le.mpr (ht.psi_lower.le.trans' (by norm_num)))

/-! ## Child startup and delays -/

omit p in
theorem startup_pos : 0 < startup := by unfold startup; norm_num

omit p in
theorem startup_lt_last : startup < last := by
  unfold startup
  exact lt_trans (by norm_num) one_lt_last

section
variable {E : Type} [Zero E] {f : 𝓡 → E} {a : 𝓡}

theorem Mute.mono (h : Mute f a) (hs : s ≤ a) : Mute f s :=
  fun _ ht he => h _ ht (he.trans hs)

theorem child_before (ht : t < 1) : child f t = 0 := ite_eq_right ht.not_ge

theorem child_after (ht : 1 ≤ t) : child f t = f (warp (psi t)) := ite_eq_left ht

theorem Mute.child_eq_zero (h : Mute f a) (he : t ≤ phi a) : child f t = 0 := by
  rcases lt_or_ge t 1 with ht | ht
  · exact child_before ht
  rw [child_after ht]
  exact h _ (warp_psi_hours ht) ((warp_le _).trans (psi_le.mpr he))

theorem Mute.child (h : Mute f a) : Mute (child f) (phi a) :=
  fun _ _ he => h.child_eq_zero he

theorem Mute.child_final (h : Mute f (phi^[Ex.depth] startup)) (t) : Ports.child f t = 0 := by
  rcases lt_or_ge t 1 with ht | ht
  · exact child_before ht
  rw [child_after ht]
  apply h _ (warp_psi_hours ht)
  exact (warp_max _).trans (phi_mono.iterate _ (by unfold startup; norm_num))

end

/-- Through a day, either strictly inside muted startup or after time 1. -/
theorem Dial.OK.start_cases [FarApart] {d : Dial} (hd : d.OK) (ht : t ∈ hours) :
    (∀ s, d.clock.same t s → s < phi startup) ∨
    (∀ s, d.clock.same t s → 1 < s) := by
  by_cases h : ∃ u, d.clock.same t u ∧ u ≤ 1
  swap
  · right
    exact fun s hs => lt_of_not_ge fun he => h ⟨s, hs, he⟩
  obtain ⟨u, hu, he⟩ := h
  left
  intro s hs
  have hk : 1 ≤ suffixLevel := Nat.succ_pos _
  have h' := hd.same_before hk (hd.same_hours ht hu)
    ((hd.clock.same_iff ht hu).mpr hs) (le_refl 0)
    (.le (psi_le.mpr (he.trans_eq phi_zero.symm)))
  exact psi_lt.mp (h'.upper startup_pos (by unfold startup; norm_num))

/-! ## Pin geometry -/

theorem spacer_pos : 0 < spacer := cpowN_pos _

namespace Dial

theorem pin_strip (d : Dial) : d.pin ⊆ d.strip :=
  Icc_subset_Icc (by norm_num) (sub_le_sub_left
    (le_mul_of_one_le_left spacer_pos.le (by norm_num)) _)

theorem strip_window (d : Dial) : d.strip ⊆ d.window :=
  fun _ ht => Icc_subset_window
    ⟨(le_trans (by norm_num) ht.1), ht.2.trans (sub_le_self _ spacer_pos.le)⟩

theorem Sub.pin {d d' : Dial} (h : d.Sub d') : d.pin ⊆ d'.pin :=
  Icc_subset_Icc le_rfl (sub_le_sub_right h.stop _)

namespace OK

variable [FarApart] {d : Dial} (hd : d.OK)
include hd

theorem strip_hours : d.strip ⊆ hours :=
  d.strip_window.trans hd.window_hours

theorem pin_hours : d.pin ⊆ hours :=
  d.pin_strip.trans hd.strip_hours

theorem phi_not_window (ht : t ∈ hours) : phi t ∉ d.window := by
  intro hw
  exact (half_lt_phi ht).not_gt ((hd.window_upper hw).trans (by norm_num))

theorem same_window (hs : d.clock.same t s) : s ∈ d.window ↔ t ∈ d.window := by
  rw [← level_zero, ← level_zero]
  exact hd.same_level hs

theorem warp_eq_of_mem (hw : warp t ∈ d.window) : warp t = t := by
  refine warp_before ?_
  by_contra! ht
  exact (hd.window_lt_one hw).not_ge (warp_after ht.le)

variable {E : Type} [Zero E] {f : 𝓡 → E} {S : Set 𝓡}

/-! A signal supported in the regular window copies to the child slot exactly. -/

theorem child_support (hS : S ⊆ d.window) (hf : EqOn f 0 (hours \ S)) :
    Function.support (child f) ⊆ phi '' S := by
  intro t ht
  change child f t ≠ 0 at ht
  rcases lt_or_ge t 1 with he | hl
  · exact (ht (child_before he)).elim
  rw [child_after hl] at ht
  have hs : warp (psi t) ∈ S := by
    by_contra h
    exact ht (hf ⟨warp_psi_hours hl, h⟩)
  rw [hd.warp_eq_of_mem (hS hs)] at hs
  exact ⟨_, hs, phi_psi t⟩

theorem child_phi_of_support (hS : S ⊆ d.window) (hf : EqOn f 0 (hours \ S))
    (ht : t ∈ hours) : child f (phi t) = f t := by
  by_cases hs : t ∈ S
  · have hw := hS hs
    have hl : 0 ≤ t := le_trans (by norm_num) (window_lower hw).le
    rw [child_after (phi_zero ▸ phi_mono hl), psi_phi, warp_before (hd.window_lt_one hw).le]
  rw [hf ⟨ht, hs⟩]
  exact by_contradiction fun h =>
    hs (phi_strictMono.injective.mem_set_image.mp (hd.child_support hS hf h))

end OK

variable {d d' : Dial}

/-- Strict span improvement. -/
theorem Sub.span_lt (h : d.Sub d') (hd' : d'.OK)
    (hl : d'.load < d.load) (hb : ‖d'.beacon‖ < ‖d.beacon‖) (t) :
    d.span t < d'.span t := by
  by_cases ht : ∃ k, d.Level k t
  · obtain ⟨k, hk⟩ := ht
    rw [span_level hk, span_level (h.level hk)]
    exact div_lt_div_of_pos_left (mul_pos (reach_pos t) (by trop [])) hd'.beacon_norm_pos hb
  rw [span_default ht]
  exact (div_lt_div_of_pos_left (reach_pos t) hd'.load_pos hl).trans_le (hd'.base_le_span t)

/-- One can always widen the clock a bit. -/
theorem OK.wider (hd : d.OK) :
    ∃ d' : Dial, d'.OK ∧ d.Sub d' ∧ d'.stop = d.stop ∧ ∀ t, d.span t < d'.span t := by
  obtain ⟨r, hl, hr⟩ := exists_between hd.beacon
  let b := cpowN (Real.log r)
  have hb : ‖b‖ = r := norm_cpowN_log ((Real.exp_pos _).trans hl)
  let g : Dial := ⟨d.stop, ‖d.beacon‖, b⟩
  have h : ‖g.beacon‖ < ‖d.beacon‖ := hb.trans_lt hr
  have hg : g.OK := ⟨hd.stop, cpowN_pos _, hl.trans_eq hb.symm, h⟩
  have hs : d.Sub g := ⟨le_rfl, (col_lt hd.pos.le h).le, hd.load.le⟩
  exact ⟨g, hg, hs, rfl, hs.span_lt hg hd.load h⟩

end Dial
end PressureFeedback.Ports

end

end OAI.MathematicalPhysics.NavierStokes
