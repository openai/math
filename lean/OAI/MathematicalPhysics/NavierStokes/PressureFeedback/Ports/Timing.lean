module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Dial
public import OAI.Analysis.AsymptoticField.Thicken
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# The port clock

Time geometry and verification of the dial clock.

* Reach measures time left (floored at the gap of the last suffix level).
  We check basic margins for the fringed interval of port hours, trap it
  in the slot collar, compare with Paper II rates and describe exposure.
* For a dial, sharp windows are positioned by level (`psi` iterates).
  There the reach is exact — all the way through the suffix, where the
  floor takes over. Levels are unique; level membership is stable on a
  margin-wide neighborhood relative to reach.
* Thus we keep the chosen valuation span and the dial's set of widths
  (cut off in **order** on sharp windows) across a same-day patch.
  This yields the clock laws; finally we compare dials.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Ports

open Analysis.AsymptoticField HarmonicTransfer Slot Set
open Real (exp)

section

/-! ## Port hours and margins -/

variable [Scale] [p : Params]

theorem horizon_pos : 0 < horizon := norm_beat_pos _

theorem horizon_le_one : horizon ≤ 1 := norm_beat_le_one _

theorem reach_pos (t) : 0 < reach t := horizon_pos.trans_le (le_max_right ..)

theorem horizon_le_reach (t) : horizon ≤ reach t := le_max_right ..

theorem norm_sub_le_reach (t) : ‖t - last‖ ≤ reach t := le_max_left ..

variable {s t : 𝓡}

theorem norm_le_reach {g : 𝓡} (hg : 0 ≤ g) (h : g ≤ last - t) : ‖g‖ ≤ reach t :=
  (norm_mono hg h).trans ((norm_sub_rev ..).trans_le (norm_sub_le_reach t))

theorem reach_triangle (s t) : reach s ≤ max ‖s - t‖ (reach t) := by
  apply max_le _ ((horizon_le_reach t).trans (le_max_right ..))
  exact (um_triangle s t last).trans (max_le_max le_rfl (norm_sub_le_reach t))

theorem reach_eq (h : ‖s - t‖ < reach t) : reach s = reach t := by
  apply le_antisymm ((reach_triangle s t).trans (max_le h.le le_rfl))
  have H := reach_triangle t s
  rw [norm_sub_rev] at H
  exact (le_max_iff.mp H).resolve_left h.not_ge

theorem horizon_lt_beat_depth : horizon < ‖beat Ex.depth‖ := norm_beat_lt (Nat.lt_succ_self _)

theorem horizon_lt_collarWidth [FarApart] : horizon < collarWidth := by
  have hb := norm_beat_le (show 2 ≤ suffixLevel from
    Nat.succ_le_succ (Params.K_pos _ _))
  apply hb.trans_lt
  rw [norm_beat]
  trop []

section
omit [Scale]

theorem leftMargin_pos : 0 < leftMargin := Real.exp_pos _

theorem sharpMargin_pos : 0 < sharpMargin := Real.exp_pos _

theorem leftMargin_lt_sharpMargin [FarApart] : leftMargin < sharpMargin := by trop []

theorem sharpMargin_lt_one [FarApart] : sharpMargin < 1 := by trop []

theorem leftMargin_lt_one [FarApart] : leftMargin < 1 :=
  leftMargin_lt_sharpMargin.trans sharpMargin_lt_one

end

omit [Params] in
theorem last_lt_upper : last < 1.1 := by
  rw [← sub_lt_sub_iff_right (1 : 𝓡)]
  apply col_lt (by norm_num)
  rw [norm_last_sub_one, show ‖(1.1 : 𝓡) - 1‖ = 1 by norm_num]
  trop []

/-- Center at the upper fringe. -/
def endpoint := phi^[suffixLevel] 1.1

theorem last_lt_endpoint : last < endpoint :=
  (phi_iter_last suffixLevel).symm.trans_lt (phi_strictMono.iterate _ last_lt_upper)

theorem norm_endpoint_sub_last : ‖endpoint - last‖ ≤ horizon := by
  rw [endpoint, norm_phi_iter_sub_last]
  apply mul_le_of_le_one_left horizon_pos.le
  exact um_sub (by norm_num) norm_last.le

theorem mem_head : t ∈ head ↔ Fringe leftMargin 0 t := by
  rw [Fringe.rev, sub_zero]
  rfl

theorem mem_hours : t ∈ hours ↔ Fringe leftMargin 0 t ∧ Fringe horizon t endpoint := by
  change (_ ∧ (_ ≤ 1.1 ∨ _)) ↔ _
  have e : psi^[suffixLevel] t - 1.1 = (t - endpoint) / beat suffixLevel := by
    rw [← psi_iter_sub, endpoint, psi_phi_iter]
  rw [mem_head, psi_iter_le, e, norm_div, div_lt_one horizon_pos]
  rfl

theorem Icc_subset_hours : Icc 0 last ⊆ hours := fun _ ht =>
  mem_hours.mpr ⟨.le ht.1, .le (ht.2.trans last_lt_endpoint.le)⟩

theorem zero_mem_hours : (0 : 𝓡) ∈ hours := Icc_subset_hours ⟨le_rfl, last_pos.le⟩

theorem one_mem_hours : (1 : 𝓡) ∈ hours := Icc_subset_hours ⟨zero_le_one, one_lt_last.le⟩

theorem last_mem_hours : last ∈ hours := Icc_subset_hours ⟨last_pos.le, le_rfl⟩

theorem hours_openRep : OpenRep hours := by
  have e : hours = {t | Fringe leftMargin 0 t} ∩ {t | Fringe horizon t endpoint} :=
    ext fun _ => mem_hours
  rw [e]
  exact (Fringe.openRep_right leftMargin_pos 0).inter (Fringe.openRep_left horizon_pos endpoint)

theorem hours_open : IsOpen hours := hours_openRep.isOpen

theorem hours_ord : hours.OrdConnected := by
  constructor
  intro x hx y hy z hz
  exact mem_hours.mpr
    ⟨(mem_hours.mp hx).1.trans_le hz.1, (mem_hours.mp hy).2.of_le hz.2⟩

/-- After the slot, within the horizon. -/
theorem hours_right (ht : t ∈ hours) (h : last ≤ t) : ‖t - last‖ ≤ horizon := by
  rcases (mem_hours.mp ht).2 with ht' | ht'
  · exact (norm_mono (sub_nonneg.mpr h) (sub_le_sub_right ht' last)).trans norm_endpoint_sub_last
  exact um_trans ht'.le norm_endpoint_sub_last

/-- Forward reach does not increase. -/
theorem reach_le (hs : s ∈ hours) (h : t ≤ s) : reach s ≤ reach t := by
  apply max_le _ (horizon_le_reach _)
  rcases le_total last s with h' | h'
  · exact (hours_right hs h').trans (horizon_le_reach _)
  rw [norm_sub_rev]
  exact norm_le_reach (sub_nonneg.mpr h') (sub_le_sub_left h last)

theorem hours_norm_sub (hs : s ∈ hours) (h : t ≤ s) : ‖s - t‖ ≤ reach t :=
  um_trans' ((norm_sub_le_reach s).trans (reach_le hs h)) (norm_sub_le_reach t)

theorem hours_near (ht : t ∈ hours) (hs : ‖s - t‖ < reach t) (hm : s ∈ head) : s ∈ hours := by
  refine mem_hours.mpr ⟨mem_head.mp hm, ?_⟩
  rcases lt_or_ge horizon (reach t) with h | h
  swap
  · exact (Fringe.ball (hs.trans_le h)).trans (mem_hours.mp ht).2
  have hl : t < last := by
    by_contra! hn
    exact h.not_ge (max_le (hours_right ht hn) le_rfl)
  have e : reach t = ‖t - last‖ :=
    le_antisymm ((le_max_iff.mp (le_refl (reach t))).resolve_right h.not_ge) (norm_sub_le_reach t)
  have f : s < last := (Fringe.ball hs).upper hl (by rw [e, norm_sub_rev])
  exact .le (f.trans last_lt_endpoint).le

omit [Params] in
theorem phi_le_self (h : last ≤ t) : phi t ≤ t := by
  rw [← sub_le_sub_iff_right last]
  calc
    phi t - last = (t - last) / Nscl ^ 2 := by rw [← phi_sub_phi, phi_last]
    _ ≤ t - last := div_le_self (sub_nonneg.mpr h) (one_le_pow₀ one_lt_Nscl.le)

theorem phi_hours : MapsTo phi hours hours := by
  intro t ht
  rcases le_total t last with h | h
  · exact hours_ord.out ht last_mem_hours ⟨le_phi h, (phi_mono h).trans_eq phi_last⟩
  · exact hours_ord.out last_mem_hours ht ⟨phi_last.symm.trans_le (phi_mono h), phi_le_self h⟩

theorem phi_head (ht : t ∈ head) : Fringe leftMargin 1 (phi t) := by
  rw [← phi_zero]
  rcases mem_head.mp ht with h | h
  · exact .le (phi_mono h)
  refine .ball ?_
  rw [phi_sub_phi, norm_div, norm_pow]
  exact (div_le_self (norm_nonneg _) (by trop [])).trans_lt h

variable [FarApart]

theorem hours_subset_collar : hours ⊆ collar := by
  intro t ht
  rcases le_total t last with h | h
  · exact le_mem_collar h
  · exact .inr ((hours_right ht h).trans_lt horizon_lt_collarWidth)

theorem norm_hours (ht : t ∈ hours) : ‖t‖ ≤ 1 := by
  rcases ht.1 with h | h
  · exact norm_le_one (hours_subset_collar ht) h
  · exact (h.trans leftMargin_lt_one).le

theorem reach_le_one (ht : t ∈ hours) : reach t ≤ 1 :=
  max_le (um_sub (norm_hours ht) norm_last.le) horizon_le_one

private theorem gap (ht : t ∈ hours) : ‖t - last‖ ≤ 1 :=
  (norm_sub_le_reach t).trans (reach_le_one ht)

/-- Away from the left edge, a strict reach-neighborhood still lies within hours. -/
theorem of_near_mem_hours (ht : t ∈ hours) (h : 0.0001 ≤ t) (hs : ‖s - t‖ < reach t) :
    s ∈ hours := by
  apply hours_near ht hs
  have hf := (Fringe.ball' (hs.trans_le (reach_le_one ht))).of_le h
  exact .inl (hf.lower (by norm_num) (by norm_num)).le

theorem phi_margin (ht : t ∈ hours) :
    1 ≤ phi t ∨ ‖phi t - 1‖ < sharpMargin :=
  Fringe.rev.mp ((phi_head ht.1).weaken leftMargin_lt_sharpMargin.le)

/-! ## Comparison with the Paper II rapid rate -/

private theorem mul_envelope_le (m) (hl : t ≤ last) (ht : t ∈ hours) :
    max ‖t - last‖ ‖beat m‖ * envelope m t ≤ plateau := by
  have slow {k} {s : 𝓡} (hs : s ∈ hours) (e : envelope k s = rhoS s) :
      max ‖s - last‖ ‖beat k‖ * envelope k s ≤ plateau :=
    (mul_le_of_le_one_left (envelope_pos k s).le (max_le (gap hs) (norm_beat_le_one k))).trans
      (e.trans_le (rhoS_le s))
  induction m generalizing t with
  | zero => exact slow ht (envelope_zero t)
  | succ m ih =>
    rcases le_or_gt t kick with h | h
    · exact slow ht (envelope_before _ h)
    have hl' : psi t ≤ last := (psi_mono hl).trans_eq psi_last
    have h0 : 0 < psi t := onset_pos.trans (phi_lt.mp h)
    have ht' := Icc_subset_hours ⟨h0.le, hl'⟩
    have e : ‖psi t - last‖ = ‖t - last‖ * ‖Nscl‖ ^ 2 := by
      have e := psi_sub_psi t last
      rw [psi_last] at e
      rw [e, norm_mul, norm_pow]
    rw [envelope_after _ h, ← mul_assoc, max_mul_of_nonneg _ _ (sq_nonneg _),
      norm_beat_succ, div_mul_cancel₀ _ (by trop []), ← e]
    exact ih hl' ht'

theorem reach_mul_rapid_le (ht : t ∈ hours) : reach t * rapid t ≤ plateau := by
  have left {s} (hs : s ∈ hours) (hl : s ≤ last) : reach s * rapid s ≤ plateau :=
    (mul_le_mul_of_nonneg_right (max_le_max le_rfl horizon_lt_beat_depth.le)
      (rapid_pos s).le).trans
      (mul_envelope_le _ hl hs)
  rcases le_total t last with h | h
  · exact left ht h
  exact (mul_le_mul (reach_le ht h) (rapid_max t) (rapid_pos t).le (reach_pos _).le).trans
    (left last_mem_hours le_rfl)

theorem reach_mul_rapid (ht : t ∈ hours) :
    reach t * rapid t ≤ exp (p.B 290) :=
  (reach_mul_rapid_le ht).trans (by trop [])

end

/-! ## Cavity exposure -/

section
variable [Scale] [Params]

/-- Includes cavity and a slight collar, useful e.g. to arrange activation of
correctors before they need to be fully effective. -/
def exposure : Set 𝓡 := {t | t ∈ hours ∧ (1 ≤ t ∨ ‖t - 1‖ < sharpMargin)}

namespace ExposureLaw

theorem region : OpenRep exposure := by
  have e : exposure = hours ∩ {t | Fringe sharpMargin 1 t} :=
    ext fun _ => and_congr_right fun _ => Fringe.rev.symm
  rw [e]
  exact hours_openRep.inter (Fringe.openRep_right sharpMargin_pos _)

theorem ord : exposure.OrdConnected :=
  ⟨fun _ hs _ ht _ h =>
    ⟨hours_ord.out hs.1 ht.1 h, Fringe.rev.mp ((Fringe.rev.mpr hs.2).trans_le h.1)⟩⟩

theorem one : (1 : 𝓡) ∈ exposure := ⟨one_mem_hours, .inl le_rfl⟩

variable [FarApart]

theorem phi : Slot.phi '' hours ⊆ exposure :=
  image_subset_iff.mpr fun _ ht => ⟨phi_hours ht, phi_margin ht⟩

theorem later : exposure ⊆ Ioi 0.99 := fun _ ht =>
  (Fringe.rev.mpr ht.2).lower (by norm_num) (sharpMargin_lt_one.le.trans (by norm_num))

theorem nearby {s t} (ht : t ∈ exposure) (h : ‖s - t‖ < sharpMargin * reach t) :
    s ∈ exposure := by
  have lo : (0.99 : 𝓡) < t := later ht
  refine ⟨of_near_mem_hours ht.1 ((show (0.0001 : 𝓡) < 0.99 by norm_num).trans
    lo).le (h.trans ?_), Fringe.rev.mp ((Fringe.rev.mpr ht.2).trans
      (.ball' (h.trans_le ?_)))⟩
  · exact mul_lt_of_lt_one_left (reach_pos _) sharpMargin_lt_one
  · exact mul_le_of_le_one_right sharpMargin_pos.le (reach_le_one ht.1)

end ExposureLaw
end

/-! ## Windows and levels -/

variable [Scale] {s t : 𝓡}

theorem mem_sharpLeft : t ∈ sharpLeft ↔ Fringe 1 0.002 t := Fringe.rev.symm

theorem sharpLeft_lower (ht : t ∈ sharpLeft) : 0.0019 < t :=
  (mem_sharpLeft.mp ht).lower (by norm_num) (by norm_num)

theorem mem_tail : t ∈ tail ↔ Fringe 1 t 1.1 := Iff.rfl

theorem one_le_gap (h : t ≤ 0.4) : 1 ≤ ‖t - last‖ := by
  rw [norm_sub_rev]
  calc
    _ = ‖(1 : 𝓡) - 0.4‖ := by norm_num
    _ ≤ _ := norm_mono (by norm_num) (sub_le_sub one_lt_last.le h)

variable [p : Params]

namespace Dial

variable {d : Dial} {k : ℕ}

theorem mem_sharpRight : t ∈ d.sharpRight ↔ Fringe sharpMargin t d.stop := Iff.rfl

theorem Icc_subset_window : Icc 0.002 d.stop ⊆ d.window := fun _ h => ⟨.inl h.1, .inl h.2⟩

theorem window_lower (ht : t ∈ d.window) : 0.0019 < t := sharpLeft_lower ht.1

theorem windowAt_of_ne (hk : k ≠ suffixLevel) : d.windowAt k = d.window := ite_eq_right hk

theorem windowAt_suffix : d.windowAt suffixLevel = sharpLeft ∩ tail := ite_eq_left rfl

theorem windowAt_zero : d.windowAt 0 = d.window := windowAt_of_ne (Nat.succ_ne_zero _).symm

theorem windowAt_left (ht : t ∈ d.windowAt k) : t ∈ sharpLeft := by
  unfold windowAt at ht
  split at ht <;> exact ht.1

theorem level_zero : d.Level 0 t ↔ t ∈ d.window :=
  ⟨fun h => windowAt_zero ▸ h.mem,
    fun h => ⟨Nat.zero_le _, by rw [windowAt_zero]; exact h⟩⟩

theorem level_phi_iter (hk : k ≤ suffixLevel) : d.Level k (phi^[k] t) ↔ t ∈ d.windowAt k :=
  ⟨fun h => psi_phi_iter k t ▸ h.mem,
    fun h => ⟨hk, by rwa [psi_phi_iter]⟩⟩

theorem Level.psi_lower (ht : d.Level k t) : 0.0019 < psi^[k] t :=
  sharpLeft_lower (windowAt_left ht.mem)

theorem Level.lower (ht : d.Level k t) : 0.0019 < t := by
  have h : (0.0019 : 𝓡) ≤ last := (show (0.0019 : 𝓡) ≤ 1 by norm_num).trans one_lt_last.le
  have h' : _ ≤ phi^[k] 0.0019 := phi_iter_mono h (Nat.zero_le k)
  exact h'.trans_lt (phi_iter_lt.mpr ht.psi_lower)

theorem Level.normal (ht : d.Level k t) (hk : k < suffixLevel) :
    psi^[k] t ∈ d.window :=
  windowAt_of_ne hk.ne ▸ ht.mem

theorem Level.mem_tail (ht : d.Level suffixLevel t) : psi^[suffixLevel] t ∈ tail :=
  (show _ ∈ sharpLeft ∩ tail from windowAt_suffix ▸ ht.mem).2

namespace OK

variable [FarApart] (hd : d.OK)
include hd

theorem window_upper (ht : t ∈ d.window) : t < 0.4 :=
  ((mem_sharpRight.mp ht.2).trans_le hd.stop.2).upper (by norm_num)
    (sharpMargin_lt_one.le.trans (by norm_num))

theorem window_lt_last (ht : t ∈ d.window) : t < last :=
  ((hd.window_upper ht).trans (by norm_num : (0.4 : 𝓡) < 1)).trans one_lt_last

theorem window_hours : d.window ⊆ hours := fun _ ht =>
  Icc_subset_hours ⟨(le_of_lt (window_lower ht)).trans' (by norm_num), (hd.window_lt_last ht).le⟩

theorem window_gap (ht : t ∈ d.window) : ‖t - last‖ = 1 :=
  le_antisymm (gap (hd.window_hours ht)) (one_le_gap (hd.window_upper ht).le)

theorem window_subset_windowAt : d.window ⊆ d.windowAt k := by
  unfold windowAt
  split
  · exact fun _ ht => ⟨ht.1, .inl ((hd.window_lt_last ht).trans last_lt_upper).le⟩
  exact subset_rfl

theorem level_hours (ht : d.Level k t) : t ∈ hours := by
  rcases ht.le.lt_or_eq with hk | rfl
  · exact phi_psi_iter k t ▸ phi_hours.iterate k (hd.window_hours (ht.normal hk))
  exact ⟨.inl (ht.lower.le.trans' (by norm_num)), ht.mem_tail⟩

/-- Local scale on sharp windows. -/
theorem level_reach (ht : d.Level k t) : reach t = ‖beat k‖ := by
  have e : ‖t - last‖ = ‖psi^[k] t - last‖ * ‖beat k‖ := by
    rw [← norm_phi_iter_sub_last, phi_psi_iter]
  rcases ht.le.lt_or_eq with hk | rfl
  · rw [reach, e, hd.window_gap (ht.normal hk), one_mul, max_eq_left (norm_beat_le ht.le)]
  refine max_eq_right ?_
  rcases le_total last t with h | h
  · exact hours_right (hd.level_hours ht) h
  rw [e]
  apply mul_le_of_le_one_left horizon_pos.le
  have hu := ((psi_mono.iterate suffixLevel) h).trans_eq (psi_iter_last _)
  exact gap (Icc_subset_hours ⟨ht.psi_lower.le.trans' (by norm_num), hu⟩)

theorem level_unique {l} (ht : d.Level k t) (ht' : d.Level l t) : k = l :=
  norm_beat_strictAnti.injective ((hd.level_reach ht).symm.trans (hd.level_reach ht'))

end OK

section Near
variable [FarApart]

theorem window_near (ht : t ∈ d.window) (hs : ‖s - t‖ < sharpMargin) : s ∈ d.window :=
  ⟨mem_sharpLeft.mpr ((mem_sharpLeft.mp ht.1).trans (.ball' (hs.trans sharpMargin_lt_one))),
   mem_sharpRight.mpr ((Fringe.ball hs).trans (mem_sharpRight.mp ht.2))⟩

theorem windowAt_near (ht : t ∈ d.windowAt k) (hs : ‖s - t‖ < sharpMargin) :
    s ∈ d.windowAt k := by
  unfold windowAt at *
  split at ht
  · rw [ite_eq_left ‹_›]
    have hs' := hs.trans sharpMargin_lt_one
    exact ⟨mem_sharpLeft.mpr ((mem_sharpLeft.mp ht.1).trans (.ball' hs')),
      mem_tail.mpr ((Fringe.ball hs').trans (mem_tail.mp ht.2))⟩
  rw [ite_eq_right ‹_›]
  exact window_near ht hs

theorem OK.level_near (hd : d.OK) (ht : d.Level k t)
    (hs : ‖s - t‖ < reach t * sharpMargin) : d.Level k s := by
  refine ⟨ht.le, windowAt_near ht.mem ?_⟩
  rw [psi_iter_sub, norm_div]
  rw [hd.level_reach ht] at hs
  exact (div_lt_iff₀' (norm_beat_pos k)).mpr hs

end Near

/-! ## Spans -/

theorem mem_width {w : 𝓡} : w ∈ d.width t ↔
    ‖w‖ < d.base t ∨ ∃ k, d.Level k t ∧ |w| ≤ d.radius k := Iff.rfl

theorem span_level (ht : d.Level k t) :
    d.span t = reach t * ‖Nscl‖ ^ 2 / ‖d.beacon‖ :=
  ite_eq_left ⟨_, ht⟩

theorem span_default (ht : ¬ ∃ k, d.Level k t) : d.span t = d.base t := ite_eq_right ht

omit p in
theorem norm_radius (d : Dial) (k) :
    ‖d.radius k‖ = ‖beat k‖ * ‖Nscl‖ ^ 2 / ‖d.beacon‖ := by
  rw [radius, norm_div, norm_mul, norm_pow]

omit p in
theorem radius_succ (d : Dial) (k) :
    d.radius (k + 1) = d.radius k / Nscl ^ 2 := by
  rw [radius, radius, beat_succ, div_mul_eq_mul_div, div_right_comm]

theorem mem_width_default (ht : ¬ ∃ k, d.Level k t) {w} :
    w ∈ d.width t ↔ ‖w‖ < d.base t := by
  refine ⟨?_, .inl⟩
  rintro (h | ⟨k, h, _⟩)
  · exact h
  · exact (ht ⟨_, h⟩).elim

namespace OK

variable (hd : d.OK)
include hd

theorem beacon_norm_pos : 0 < ‖d.beacon‖ := norm_pos_iff.mpr hd.pos.ne'

theorem load_pos : 0 < d.load := hd.beacon_norm_pos.trans hd.load

theorem radius_pos (k) : 0 < d.radius k :=
  div_pos (mul_pos (beat_pos k) (pow_pos Nscl_pos _)) hd.pos

theorem radius_anti : Antitone d.radius := antitone_nat_of_succ_le fun k => by
  rw [radius_succ]
  exact div_le_self (hd.radius_pos k).le (one_le_pow₀ one_lt_Nscl.le)

theorem base_pos (t) : 0 < d.base t := div_pos (reach_pos t) hd.load_pos

private theorem base_lt (t) : d.base t < reach t * ‖Nscl‖ ^ 2 / ‖d.beacon‖ :=
  (div_lt_div_of_pos_left (reach_pos t) hd.beacon_norm_pos hd.load).trans_le
    (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (reach_pos t).le (by trop [])) hd.beacon_norm_pos.le)

theorem base_le_span (t) : d.base t ≤ d.span t := by
  unfold span
  split
  · exact (hd.base_lt t).le
  · exact le_rfl

theorem span_le (t) : d.span t ≤ reach t * ‖Nscl‖ ^ 2 / ‖d.beacon‖ := by
  unfold span
  split
  · exact le_rfl
  · exact (hd.base_lt t).le

theorem span_pos (t) : 0 < d.span t := (hd.base_pos t).trans_le (hd.base_le_span t)

theorem span_lower (t) : horizon / d.load ≤ d.span t :=
  (div_le_div_of_nonneg_right (horizon_le_reach t) hd.load_pos.le).trans (hd.base_le_span t)

variable [FarApart]

theorem span_sharp (t) : d.span t < reach t * sharpMargin := by
  apply (hd.span_le t).trans_lt
  rw [mul_div_assoc]
  exact mul_lt_mul_of_pos_left (by trop [hd.beacon]) (reach_pos t)

theorem span_small (ht : t ∈ hours) : d.span t < sharpMargin :=
  (hd.span_sharp t).trans_le (mul_le_of_le_one_left sharpMargin_pos.le (reach_le_one ht))

theorem span_lt_reach (t) : d.span t < reach t :=
  (hd.span_sharp t).trans_le (mul_le_of_le_one_right (reach_pos t).le sharpMargin_lt_one.le)

theorem base_small (ht : t ∈ hours) : d.base t < leftMargin := by
  exact (div_le_div_of_nonneg_right (reach_le_one ht) hd.load_pos.le).trans_lt
    (by trop [hd.beacon, hd.load])

theorem level_span (ht : d.Level k t) : d.span t = ‖d.radius k‖ := by
  rw [span_level ht, hd.level_reach ht, norm_radius]

variable {w v : 𝓡}

private theorem abs_le_radius (ht : d.Level k t) (hw : ‖w‖ < d.span t) :
    |w| ≤ d.radius k := by
  exact (col_abs_lt (hd.radius_pos k).le ((hd.level_span ht) ▸ hw)).le

theorem level_width (ht : d.Level k t) : w ∈ d.width t ↔ |w| ≤ d.radius k := by
  refine ⟨?_, fun hw => .inr ⟨_, ht, hw⟩⟩
  rintro (hw | ⟨l, hl, hw⟩)
  · exact hd.abs_le_radius ht (hw.trans_le (hd.base_le_span t))
  · rwa [hd.level_unique ht hl]

theorem radius_mem (ht : d.Level k t) : d.radius k ∈ d.width t :=
  (hd.level_width ht).mpr (abs_of_pos (hd.radius_pos k)).le

theorem small (hw : ‖w‖ < d.span t) : w ∈ d.width t := by
  by_cases h : ∃ k, d.Level k t
  · obtain ⟨k, hk⟩ := h
    exact (hd.level_width hk).mpr (hd.abs_le_radius hk hw)
  rw [span_default h] at hw
  exact .inl hw

theorem norm_le (hw : w ∈ d.width t) : ‖w‖ ≤ d.span t := by
  rcases hw with h | ⟨k, hk, hw⟩
  · exact h.le.trans (hd.base_le_span t)
  rw [hd.level_span hk, ← norm_abs_eq_norm w]
  exact norm_mono (abs_nonneg _) hw

theorem width_bound (ht : t ∈ hours) (hw : w ∈ d.width t) :
    ‖w‖ ≤ ‖Nscl‖ ^ 2 / ‖d.beacon‖ := by
  refine ((hd.norm_le hw).trans (hd.span_le _)).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (sq_nonneg _) (reach_le_one ht)) (norm_nonneg _)

omit [FarApart] in
/-- On a sharp level, either we're in the zeroth window, or it's
already time 1 and we fit the beacon radius in absolute value. -/
theorem sharp_cases (l : d.Level k t) (r : |w| ≤ d.radius k) :
    t ∈ d.window ∨ (1 ≤ t ∧ |w| ≤ d.beacon⁻¹) := by
  rcases Nat.eq_zero_or_pos k with e | e
  · exact Or.inl (level_zero.mp (e ▸ l))
  right
  refine ⟨?_, r.trans ((hd.radius_anti e).trans ?_)⟩
  · have low : 1 ≤ phi^[k] 0 :=
      phi_zero.symm.trans_le (phi_iter_mono last_pos.le e)
    exact low.trans (phi_iter_le.mpr (le_trans (by norm_num) l.psi_lower.le))
  · rw [radius, beat_one, inv_mul_cancel₀ (pow_pos Nscl_pos 2).ne', one_div]

theorem slim (ht : t ∈ hours) (ho : 1 ≤ t) (hw : w ∈ d.width t) : |w| ≤ d.beacon⁻¹ := by
  rcases hw with hw | ⟨k, l, r⟩
  · have b : d.base t ≤ ‖d.beacon⁻¹‖ := by
      rw [base, norm_inv, ← one_div]
      exact div_le_div₀ zero_le_one (reach_le_one ht) hd.beacon_norm_pos hd.load.le
    exact (col_abs_lt (inv_pos.mpr hd.pos).le (hw.trans_le b)).le
  · rcases hd.sharp_cases l r with e | e
    · exact (ho.not_gt ((hd.window_upper e).trans (by norm_num))).elim
    · exact e.2

/-- Same-day patches preserve reach and levels, thus widths. -/
theorem same_reach (hs : d.clock.same t s) : reach s = reach t :=
  reach_eq (lt_of_le_of_lt hs (hd.span_lt_reach t))

theorem same_level (hs : d.clock.same t s) : d.Level k s ↔ d.Level k t := by
  have hs' := lt_of_le_of_lt hs (hd.span_sharp t)
  refine ⟨fun h => hd.level_near h ?_, fun h => hd.level_near h hs'⟩
  rwa [norm_sub_rev, hd.same_reach hs]

theorem same_span (hs : d.clock.same t s) : d.span s = d.span t := by
  classical
  have he : (∃ k, d.Level k s) ↔ ∃ k, d.Level k t := exists_congr fun _ => hd.same_level hs
  simp only [span, base, he, hd.same_reach hs]

theorem same_width (hs : d.clock.same t s) : d.width s = d.width t := by
  ext
  simp only [mem_width, base, hd.same_level hs, hd.same_reach hs]

theorem same_hours (ht : t ∈ hours) (hs : d.clock.same t s) : s ∈ hours := by
  by_cases h : ∃ k, d.Level k t
  · obtain ⟨k, hk⟩ := h
    exact hd.level_hours ((hd.same_level hs).mpr hk)
  apply hours_near ht (lt_of_le_of_lt hs (hd.span_lt_reach t))
  apply mem_head.mpr
  refine (mem_head.mp ht.1).trans (.ball' (lt_of_le_of_lt hs ?_))
  change d.span t < leftMargin
  rw [span_default h]
  exact hd.base_small ht

theorem clock : d.clock.OK where
  openRep := hours_openRep
  bounded := ⟨1, fun _ => norm_hours⟩
  lower := ⟨_, div_pos horizon_pos hd.load_pos, fun _ _ => hd.span_lower _⟩
  upper := ⟨_, fun _ ht => (hd.span_small ht).le⟩
  small _ := hd.small
  norm_le _ := hd.norm_le
  down _ hw hv := by
    rcases hw with h | ⟨k, hk, h⟩
    · exact .inl ((norm_le_norm_of_abs_le_abs hv).trans_lt h)
    · exact .inr ⟨k, hk, hv.trans h⟩
  mem := hd.same_hours
  span_eq _ := hd.same_span
  width_eq _ := hd.same_width

end OK

namespace Sub

variable {d' d'' : Dial} (h : d.Sub d')

omit p in
theorem refl (d : Dial) : d.Sub d := ⟨le_rfl, le_rfl, le_rfl⟩

include h

omit p in
theorem trans (h' : d'.Sub d'') : d.Sub d'' :=
  ⟨h.stop.trans h'.stop, h'.beacon.trans h.beacon, h'.load.trans h.load⟩

theorem window : d.window ⊆ d'.window :=
  fun _ ht => ⟨ht.1, mem_sharpRight.mpr ((mem_sharpRight.mp ht.2).trans_le h.stop)⟩

theorem windowAt : d.windowAt k ⊆ d'.windowAt k := by
  unfold Dial.windowAt
  split
  · exact subset_rfl
  · exact h.window

theorem level (ht : d.Level k t) : d'.Level k t := ⟨ht.le, h.windowAt ht.mem⟩

theorem base (hd' : d'.OK) (t) : d.base t ≤ d'.base t :=
  div_le_div_of_nonneg_left (reach_pos t).le hd'.load_pos h.load

theorem radius (hd' : d'.OK) (k) : d.radius k ≤ d'.radius k :=
  div_le_div_of_nonneg_left (mul_pos (beat_pos _) (pow_pos Nscl_pos _)).le hd'.pos h.beacon

theorem width (hd' : d'.OK) (t) : d.width t ⊆ d'.width t := by
  rintro w (hw | ⟨k, hk, hw⟩)
  · exact .inl (hw.trans_le (h.base hd' t))
  · exact .inr ⟨_, h.level hk, hw.trans (h.radius hd' k)⟩

theorem span (hd' : d'.OK) (t) : d.span t ≤ d'.span t := by
  by_cases ht : ∃ k, d.Level k t
  · obtain ⟨k, hk⟩ := ht
    rw [span_level hk, span_level (h.level hk)]
    exact div_le_div_of_nonneg_left (mul_nonneg (reach_pos t).le (sq_nonneg _))
      hd'.beacon_norm_pos (norm_mono hd'.pos.le h.beacon)
  rw [span_default ht]
  exact (h.base hd' t).trans (hd'.base_le_span t)

theorem clock (hd' : d'.OK) : d.clock.Sub d'.clock :=
  ⟨subset_rfl, fun _ => h.span hd' _, fun _ => h.width hd' _⟩

end Sub

end Dial
end PressureFeedback.Ports

end

end OAI.MathematicalPhysics.NavierStokes
