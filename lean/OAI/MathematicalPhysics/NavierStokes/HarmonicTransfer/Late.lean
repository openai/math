module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Thicken

/-!
# Rates for late regular corrections; time domains

As Paper II A17's rate `ρ_E`, but joining across an external cut
(`Early`). Slow `latePre` continuations from the early side are used
elsewhere in the construction.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open AsymptoticField Set

/-- Depth of rapid suffix treatment, chosen after coarse costs and precision. -/
abbrev Ex.depth [p : Params] := p.K 1090

namespace Slot

section Rates

section Terminal
variable [Scale] {s t : 𝓡}

open scoped Classical in
/-- Late rate in terminal units, function of terminal time. -/
def late (t : 𝓡) := if Early t then ‖B‖ / ‖t‖ else ‖Om‖

open scoped Classical in
/-- Rate continuation from the left cut with a lower plateau. -/
def latePre (t : 𝓡) := if Early t then ‖B‖ / ‖t‖ else ‖B‖ / ‖emissionTimescale‖

theorem late_early (h : Early t) : late t = ‖B‖ / ‖t‖ := ite_eq_left h
theorem late_else (h : ¬ Early t) : late t = ‖Om‖ := ite_eq_right h

theorem latePre_early (h : Early t) : latePre t = ‖B‖ / ‖t‖ := ite_eq_left h
theorem latePre_else (h : ¬ Early t) : latePre t = ‖B‖ / ‖emissionTimescale‖ := ite_eq_right h

theorem late_pre_eq (h : Early t) : late t = latePre t := by rw [late_early h, latePre_early h]

private theorem pre_bound : ‖B‖ / ‖emissionTimescale‖ ≤ ‖Om‖ := by trop []

theorem latePre_le (t) : latePre t ≤ ‖B‖ / ‖emissionTimescale‖ := by
  by_cases h : Early t
  · exact (latePre_early h).trans_le (div_le_div_of_nonneg_left (norm_nonneg _)
      (norm_pos_iff.mpr emissionTimescale_pos.ne') h.norm_le)
  · exact (latePre_else h).le

theorem late_le (t) : late t ≤ ‖Om‖ := by
  by_cases h : Early t
  · exact (late_pre_eq h).trans_le ((latePre_le t).trans pre_bound)
  · exact (late_else h).le

theorem latePre_le_late (t) : latePre t ≤ late t := by
  by_cases h : Early t
  · exact (late_pre_eq h).ge
  · rw [late_else h, latePre_else h]
    exact pre_bound

theorem latePre_pos (t) : 0 < latePre t := by
  have hb := norm_pos_iff.mpr (cpowN_pos Ex.B).ne'
  unfold latePre
  split
  · rename_i h
    exact div_pos hb (norm_pos_iff.mpr h.neg.ne)
  · exact div_pos hb (norm_pos_iff.mpr emissionTimescale_pos.ne')

theorem late_pos (t) : 0 < late t :=
  (latePre_pos t).trans_le (latePre_le_late t)

theorem latePre_mono : Monotone latePre := by
  intro s t h
  by_cases ht : Early t
  · rw [latePre_early ht, latePre_early (ht.mono h)]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr ht.neg.ne)
    simpa using AsymptoticField.norm_mono (neg_nonneg.mpr ht.neg.le) (neg_le_neg h)
  · exact (latePre_le _).trans_eq (latePre_else ht).symm

theorem late_mono : Monotone late := by
  intro s t h
  by_cases ht : Early t
  · rw [late_pre_eq ht, late_pre_eq (ht.mono h)]
    exact latePre_mono h
  · exact (late_le _).trans_eq (late_else ht).symm

end Terminal

variable [Scale] {s t : 𝓡}

/-- Late rate in slot units, function of slot time. -/
def rhoS (s : 𝓡) := ‖hStar‖⁻¹ * late (term s)

/-- Left continuation rate in slot units. -/
def rhoPre (s : 𝓡) := ‖hStar‖⁻¹ * latePre (term s)

/-- Plateau value of `rhoS`. -/
abbrev plateau := ‖hStar‖⁻¹ * ‖Om‖

abbrev plateauPre := ‖hStar‖⁻¹ * (‖B‖ / ‖emissionTimescale‖)

private theorem pos : 0 < ‖hStar‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hStar_pos.ne')

theorem rhoS_slot (t) : rhoS (slot t) = ‖hStar‖⁻¹ * late t := by rw [rhoS, term_slot]

theorem rhoPre_slot (t) : rhoPre (slot t) = ‖hStar‖⁻¹ * latePre t := by rw [rhoPre, term_slot]

theorem rhoS_eq_pre (h : Early (term s)) : rhoS s = rhoPre s := by
  rw [rhoS, rhoPre, late_pre_eq h]

theorem rhoPre_pos (s) : 0 < rhoPre s := mul_pos pos (latePre_pos _)

theorem rhoS_pos (s) : 0 < rhoS s := mul_pos pos (late_pos _)

theorem rhoS_le (s) : rhoS s ≤ plateau := mul_le_mul_of_nonneg_left (late_le _) pos.le

theorem rhoPre_le (s) : rhoPre s ≤ plateauPre :=
  mul_le_mul_of_nonneg_left (latePre_le _) pos.le

theorem rhoS_mono : Monotone rhoS :=
  fun _ _ h => mul_le_mul_of_nonneg_left (late_mono (term_mono h)) pos.le

theorem rhoPre_mono : Monotone rhoPre :=
  fun _ _ h => mul_le_mul_of_nonneg_left (latePre_mono (term_mono h)) pos.le

theorem rhoPre_early (h : Early (term s)) : rhoPre s = ‖B‖ / ‖s - 1‖ := by
  rw [rhoPre, latePre_early h, term, norm_div, div_div_eq_mul_div, ← mul_div_assoc,
    mul_comm ‖B‖, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hStar_pos.ne')]

theorem rhoS_early (h : Early (term s)) : rhoS s = ‖B‖ / ‖s - 1‖ := by
  rw [rhoS_eq_pre h, rhoPre_early h]

theorem rhoS_else (h : ¬ Early (term s)) : rhoS s = plateau := by
  rw [rhoS, late_else h]

theorem rhoPre_else (h : ¬ Early (term s)) : rhoPre s = plateauPre := by
  rw [rhoPre, latePre_else h]

theorem not_early (h : 1 ≤ s) : ¬ Early (term s) := fun hs =>
  hs.neg.not_ge (term_one ▸ term_mono h)

theorem rhoS_late (h : 1 ≤ s) : rhoS s = plateau := rhoS_else (not_early h)

variable [Params]

section Onset

theorem term_onset_neg : term onset < 0 := (term_strictMono onset_lt_one).trans_eq term_one

theorem norm_term_onset : ‖term onset‖ = ‖t0‖ / ‖hStar‖ := by
  rw [term, norm_div, norm_onset_sub_one]

variable [FarApart]

theorem start_gt_term_onset : term onset < Time.start := by
  rw [← neg_lt_neg_iff]
  apply col_lt (neg_nonneg.mpr term_onset_neg.le)
  rw [norm_neg, norm_neg, Time.norm_start, norm_term_onset]
  trop []

theorem early_onset : Early (term onset) := early_start.mono start_gt_term_onset.le

theorem rhoS_onset : rhoS onset = ‖B‖ / ‖t0‖ := by
  rw [rhoS_early early_onset, norm_onset_sub_one]

end Onset

/-! ## End collar -/

/-- Collar width comparable to kick-to-end length. -/
abbrev collarWidth := ‖t0‖ / ‖Nscl‖ ^ 2

theorem collarWidth_pos : 0 < collarWidth :=
  div_pos (norm_pos_iff.mpr t0_pos.ne') (pow_pos (norm_pos_iff.mpr Nscl_pos.ne') _)

/-- Time cut for rapid corrections and matching. Includes the entire past. -/
def collar : Set 𝓡 := {s | s ≤ last ∨ ‖s - last‖ < collarWidth}

theorem mem_collar : s ∈ collar ↔ s ≤ last ∨ ‖s - last‖ < collarWidth := Iff.rfl

theorem le_mem_collar (h : s ≤ last) : s ∈ collar := Or.inl h

theorem collar_lower (ht : t ∈ collar) (h : s ≤ t) : s ∈ collar :=
  Fringe.of_le h ht

theorem collar_ord : collar.OrdConnected :=
  ⟨fun _ _ _ ht _ h => collar_lower ht h.2⟩

theorem collar_shift (hs : s ∈ collar) (h : ‖t - s‖ < collarWidth) : t ∈ collar :=
  (Fringe.ball h).trans hs

private theorem collar_clopen : IsClopen collar :=
  clopen_of_stable collarWidth_pos (fun _ _ => collar_shift)

theorem collar_open : IsOpen collar := collar_clopen.isOpen

theorem collar_closed : IsClosed collar := collar_clopen.isClosed

/-- Uniform collar norm bound. -/
theorem collar_norm {x y : 𝓡} {c : ℝ} (hs : s ∈ collar) (h : x ≤ s)
    (hx : ‖x - y‖ ≤ c) (hl : ‖last - y‖ ≤ c) (hw : collarWidth ≤ c) :
    ‖s - y‖ ≤ c := by
  rcases le_total s y with hy | hy
  · rw [norm_sub_rev] at hx ⊢
    exact (AsymptoticField.norm_mono (sub_nonneg.mpr hy) (sub_le_sub_left h _)).trans hx
  rcases hs with hs | hs
  · exact (AsymptoticField.norm_mono (sub_nonneg.mpr hy) (sub_le_sub_right hs _)).trans hl
  exact um_trans (hs.le.trans hw) hl

theorem collarWidth_le : collarWidth ≤ ‖t0‖ := by trop []

theorem phi_mem_collar : phi s ∈ collar ↔ s ≤ last ∨ ‖s - last‖ < ‖t0‖ := by
  rw [mem_collar]
  nth_rw 1 2 [← phi_last]
  rw [phi_strictMono.le_iff_le, phi_sub_phi, norm_div, norm_pow, collarWidth,
    div_lt_div_iff_of_pos_right (pow_pos (norm_pos_iff.mpr Nscl_pos.ne') 2)]

theorem phi_collar : MapsTo phi collar collar :=
  fun _ hs => phi_mem_collar.mpr ((mem_collar.mp hs).imp id (·.trans_le collarWidth_le))

theorem psi_collar (hs : s ∈ collar) : psi s ≤ last ∨ ‖psi s - last‖ < ‖t0‖ :=
  phi_mem_collar.mp (by rwa [phi_psi])

theorem one_mem_collar : (1 : 𝓡) ∈ collar := le_mem_collar one_lt_last.le

theorem onset_mem_collar : onset ∈ collar := le_mem_collar onset_lt_last.le

theorem kick_mem_collar : kick ∈ collar := le_mem_collar kick_lt_last.le

variable [FarApart]

theorem norm_le_one (hs : s ∈ collar) (h : 0 ≤ s) : ‖s‖ ≤ 1 := by
  have hl : ‖last - 0‖ ≤ 1 := by rw [sub_zero, norm_last]
  rw [← sub_zero s]
  exact collar_norm hs h (by simp) hl (by trop [])

theorem norm_sub_onset (hs : s ∈ collar) (h : onset ≤ s) : ‖s - onset‖ ≤ ‖t0‖ :=
  collar_norm hs h (by rw [sub_self, norm_zero]; exact norm_nonneg _)
    norm_last_sub_onset.le collarWidth_le

theorem norm_sub_kick (hs : s ∈ collar) (h : kick ≤ s) : ‖s - kick‖ ≤ collarWidth :=
  collar_norm hs h (by rw [sub_self, norm_zero]; exact collarWidth_pos.le)
    norm_last_sub_kick.le le_rfl

theorem norm_psi_le_one (hs : s ∈ collar) (h : 1 ≤ s) : ‖psi s‖ ≤ 1 := by
  rcases psi_collar hs with h' | h'
  · exact (AsymptoticField.norm_mono (by rw [← psi_one]; exact psi_mono h) h').trans norm_last.le
  trop [h', norm_last]

theorem term_lt_twice (hs : s ∈ collar) : term s < emissionTimescale + emissionTimescale := by
  rw [term_eq_psi, ← two_mul, mul_lt_mul_iff_of_pos_right emissionTimescale_pos]
  have h : Fringe 1 (psi s) 1 :=
    (Fringe.weaken (psi_collar hs) (by trop [])).trans
      (.ball (by rw [norm_last_sub_one]; trop []))
  exact h.upper one_lt_two (by norm_num)

theorem term_dom_of_collar (hs : s ∈ collar) (h : Time.start ≤ term s) :
    term s ∈ timeTile.dom :=
  Time.sub ⟨h, (term_lt_twice hs).le.trans Time.stop_bound⟩

theorem term_dom_or_early (hs : s ∈ collar) :
    term s ∈ timeTile.dom ∨ Early (term s) :=
  (le_total Time.start (term s)).imp (term_dom_of_collar hs) early_start.mono

theorem term_dom (hs : s ∈ collar) (h : 1 ≤ s) : term s ∈ timeTile.dom :=
  (term_dom_or_early hs).resolve_right (not_early h)

end Rates

/-!
## Rate envelope for the short returns

In A17 the fine suffix corrections can involve time scales repeatedly
compressed by `Nscl²`. We use a finite depth `Ex.depth`; it grows with
requested precision.
-/

section Rapid
variable [Scale] [Params]

/-- Rate after `m` compression steps. -/
def envelope : ℕ → 𝓡 → ℝ
  | 0 => rhoS
  | m + 1 => fun s => if kick < s then ‖Nscl‖ ^ 2 * envelope m (psi s) else rhoS s

/-- Rapid rate in slot units. -/
def rapid := envelope Ex.depth

variable {s t : 𝓡}

theorem envelope_zero (s) : envelope 0 s = rhoS s := rfl

theorem envelope_before (m) (h : s ≤ kick) : envelope m s = rhoS s := by
  cases m
  · rfl
  · simp only [envelope, ite_eq_right h.not_gt]

theorem rapid_before (h : s ≤ kick) : rapid s = rhoS s := envelope_before _ h

theorem envelope_after (m) (h : kick < s) :
    envelope (m + 1) s = ‖Nscl‖ ^ 2 * envelope m (psi s) := by
  simp only [envelope, ite_eq_left h]

theorem envelope_phi (m) (h : onset < s) :
    envelope (m + 1) (phi s) = ‖Nscl‖ ^ 2 * envelope m s := by
  rw [envelope_after _ (phi_strictMono h), psi_phi]

/-- Time increment cap in transport budgets. -/
def spanWidth (s : 𝓡) : ℝ := (max 1 (rapid s))⁻¹

theorem spanWidth_pos (s : 𝓡) : 0 < spanWidth s :=
  inv_pos.mpr (lt_max_of_lt_left zero_lt_one)

theorem spanWidth_le (s : 𝓡) : spanWidth s ≤ 1 :=
  inv_le_one_of_one_le₀ (le_max_left _ _)

variable [FarApart]

private theorem plateau_bound : plateau ≤ ‖Nscl‖ ^ 2 * rhoS onset := by
  rw [rhoS_onset]
  trop []

theorem envelope_depth_mono (s) : Monotone fun m => envelope m s := by
  refine monotone_nat_of_le_succ fun m => ?_
  induction m generalizing s with
  | zero =>
    rcases le_or_gt s kick with h | h
    · rw [envelope_before _ h, envelope_before _ h]
    · rw [envelope_after _ h, envelope_zero, envelope_zero]
      exact ((rhoS_le s).trans plateau_bound).trans
        (mul_le_mul_of_nonneg_left (rhoS_mono (phi_lt.mp h).le) (sq_nonneg _))
  | succ m ih =>
    rcases le_or_gt s kick with h | h
    · rw [envelope_before _ h, envelope_before _ h]
    · nth_rw 1 [envelope_after _ h]
      rw [envelope_after (m + 1) h]
      exact mul_le_mul_of_nonneg_left (ih _) (sq_nonneg _)

theorem rhoS_le_envelope (m s) : rhoS s ≤ envelope m s :=
  envelope_depth_mono s (Nat.zero_le m)

theorem rhoS_le_rapid (s) : rhoS s ≤ rapid s := rhoS_le_envelope _ _

theorem envelope_pos (m s) : 0 < envelope m s :=
  (rhoS_pos s).trans_le (rhoS_le_envelope m s)

theorem rapid_pos (s) : 0 < rapid s := envelope_pos _ _

theorem envelope_mono (m) : Monotone (envelope m) := by
  induction m with
  | zero => exact rhoS_mono
  | succ m ih =>
    intro s t h
    rcases le_or_gt s kick with hs | hs
    · rw [envelope_before _ hs]
      exact (rhoS_mono h).trans (rhoS_le_envelope _ _)
    rw [envelope_after _ hs, envelope_after _ (hs.trans_le h)]
    exact mul_le_mul_of_nonneg_left (ih (psi_mono h)) (sq_nonneg _)

theorem rapid_mono : Monotone rapid := envelope_mono _

/-- Lower bound after kick (for impulse). -/
theorem rapid_after (h : kick < s) : collarWidth⁻¹ ≤ rapid s := by
  refine le_trans ?_ (envelope_depth_mono s (show 1 ≤ Ex.depth from Params.K_pos _ _))
  change _ ≤ envelope (0 + 1) _
  rw [envelope_after _ h, envelope_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rhoS_mono (phi_lt.mp h).le) (sq_nonneg _))
  rw [rhoS_onset]
  trop []

theorem envelope_max (m s) : envelope m s ≤ envelope m last := by
  induction m generalizing s with
  | zero =>
    rw [envelope_zero, envelope_zero, rhoS_late one_lt_last.le]
    exact rhoS_le s
  | succ m ih =>
    rcases le_or_gt s last with hs | hs
    · exact envelope_mono _ hs
    rw [envelope_after _ (kick_lt_last.trans hs), envelope_after _ kick_lt_last, psi_last]
    exact mul_le_mul_of_nonneg_left (ih _) (sq_nonneg _)

theorem rapid_max (s) : rapid s ≤ rapid last := envelope_max _ _

theorem envelope_phi_le (m) (h : onset ≤ s) :
    envelope m (phi s) ≤ ‖Nscl‖ ^ 2 * envelope m s := by
  rcases h.eq_or_lt with rfl | h'
  · change envelope _ kick ≤ _
    rw [envelope_before _ le_rfl, envelope_before _ onset_lt_kick.le]
    exact (rhoS_le _).trans plateau_bound
  · rw [← envelope_phi _ h']
    exact envelope_depth_mono _ (Nat.le_succ m)

theorem rapid_phi_le (h : onset ≤ s) :
    rapid (phi s) ≤ ‖Nscl‖ ^ 2 * rapid s := envelope_phi_le _ h

theorem rapid_phi (s) : rapid (phi s) ≤ ‖Nscl‖ ^ 4 * max 1 (rapid s) := by
  rcases le_total onset s with h | h
  · exact (rapid_phi_le h).trans (mul_le_mul (by trop []) (le_max_right _ _) (rapid_pos s).le
      (pow_nonneg (norm_nonneg _) _))
  rw [rapid_before (phi_mono h)]
  apply (rhoS_le _).trans
  calc plateau ≤ ‖Nscl‖ ^ 4 * 1 := by trop []
       _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg (norm_nonneg _) _)

end Rapid

/-!
## Repeated clock changes

Repeated compression gives smaller and smaller "levels" converging
(in a suitable sense) to the right endpoint of a slot.
-/

open AsymptoticField Function
variable [Scale]

/-- Time unit after `k` compressions. -/
def beat (k : ℕ) := (Nscl ^ 2)⁻¹ ^ k

theorem beat_pos (k) : 0 < beat k :=
  pow_pos (inv_pos.mpr (pow_pos Nscl_pos _)) _

theorem norm_beat_pos (k) : 0 < ‖beat k‖ :=
  norm_pos_iff.mpr (beat_pos k).ne'

theorem norm_beat (k) : ‖beat k‖ = (‖Nscl‖ ^ 2)⁻¹ ^ k := by
  rw [beat, norm_pow, norm_inv, norm_pow]

theorem norm_beat_exp (k : ℕ) :
    ‖beat k‖ = Real.exp (k * -(↑(2 : ℕ) * Ex.N)) := by
  rw [norm_beat, norm_cpowN, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_nat_mul]

@[simp] theorem beat_zero : beat 0 = 1 := pow_zero _

theorem beat_add (k l) : beat (k + l) = beat k * beat l := pow_add _ _ _

theorem beat_succ (k) : beat (k + 1) = beat k / Nscl ^ 2 := by
  rw [beat, pow_succ, div_eq_mul_inv]; rfl

theorem beat_one : beat 1 = (Nscl ^ 2)⁻¹ := pow_one _

theorem norm_beat_strictAnti : StrictAnti (fun k => ‖beat k‖) :=
  strictAnti_nat_of_succ_lt fun k => by
    rw [beat_succ, norm_div]
    exact div_lt_self (norm_beat_pos _) (by trop [])

theorem norm_beat_le {k l} : k ≤ l → ‖beat l‖ ≤ ‖beat k‖ :=
  fun h => norm_beat_strictAnti.antitone h

theorem norm_beat_le_one (k) : ‖beat k‖ ≤ 1 := by
  simpa using norm_beat_le (Nat.zero_le k)

theorem norm_beat_lt {k l} : k < l → ‖beat l‖ < ‖beat k‖ :=
  fun h => norm_beat_strictAnti h

theorem norm_beat_succ (k) : ‖beat (k + 1)‖ = ‖beat k‖ / ‖Nscl‖ ^ 2 := by
  rw [beat_succ, norm_div, norm_pow]

@[simp] theorem phi_iter_last (k) : phi^[k] last = last :=
  IsFixedPt.iterate phi_last k

@[simp] theorem psi_iter_last (k) : psi^[k] last = last :=
  IsFixedPt.iterate psi_last k

@[simp] theorem phi_psi_iter (k s) : phi^[k] (psi^[k] s) = s :=
  LeftInverse.iterate phi_psi k s

@[simp] theorem psi_phi_iter (k s) : psi^[k] (phi^[k] s) = s :=
  LeftInverse.iterate psi_phi k s

theorem phi_iter_sub (k s t) : phi^[k] s - phi^[k] t = (s - t) * beat k := by
  induction k with
  | zero => rw [beat_zero, mul_one]; rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', phi_sub_phi, ih, beat_succ, mul_div_assoc]

theorem psi_iter_sub (k s t) : psi^[k] s - psi^[k] t = (s - t) / beat k := by
  rw [eq_div_iff (beat_pos k).ne', ← phi_iter_sub, phi_psi_iter, phi_psi_iter]

theorem phi_iter_sub_last (k s) : phi^[k] s - last = (s - last) * beat k := by
  simpa using phi_iter_sub k s last

theorem psi_iter_sub_last (k s) : psi^[k] s - last = (s - last) / beat k := by
  simpa using psi_iter_sub k s last

theorem norm_phi_iter_sub_last (k s) : ‖phi^[k] s - last‖ = ‖s - last‖ * ‖beat k‖ := by
  rw [phi_iter_sub_last, norm_mul]

theorem norm_psi_iter_sub_last (k s) : ‖psi^[k] s - last‖ = ‖s - last‖ / ‖beat k‖ := by
  rw [psi_iter_sub_last, norm_div]

theorem phi_iter_add (k s h) : phi^[k] (s + h) = phi^[k] s + h * beat k := by
  rw [← sub_eq_iff_eq_add', phi_iter_sub, add_sub_cancel_left]

theorem psi_iter_add (k s h) : psi^[k] (s + h) = psi^[k] s + h / beat k := by
  rw [← sub_eq_iff_eq_add', psi_iter_sub, add_sub_cancel_left]

variable {k : ℕ} {s t : 𝓡}

theorem phi_iter_le : phi^[k] s ≤ t ↔ s ≤ psi^[k] t := by
  rw [← (phi_strictMono.iterate k).le_iff_le (a := s), phi_psi_iter]

theorem psi_iter_le : psi^[k] s ≤ t ↔ s ≤ phi^[k] t := by
  rw [← (psi_strictMono.iterate k).le_iff_le (a := s), psi_phi_iter]

theorem phi_iter_lt : phi^[k] s < t ↔ s < psi^[k] t := by
  rw [← not_le, ← not_le, psi_iter_le]

theorem psi_iter_lt : psi^[k] s < t ↔ s < phi^[k] t := by
  rw [← not_le, ← not_le, phi_iter_le]

theorem le_phi (h : s ≤ last) : s ≤ phi s := by
  conv_rhs => rw [← sub_add_cancel (phi s) (phi last), phi_sub_phi, phi_last]
  rw [← sub_le_iff_le_add]
  rw [le_div_iff₀ (pow_pos Nscl_pos _)]
  exact (mul_le_mul_of_nonpos_left (one_le_pow₀ one_lt_Nscl.le) (sub_nonpos.mpr h)).trans_eq
    (mul_one _)

theorem psi_le_self (h : s ≤ last) : psi s ≤ s := psi_le.mpr (le_phi h)

theorem phi_iter_mono (h : s ≤ last) : Monotone fun k => phi^[k] s :=
  monotone_nat_of_le_succ fun k => (phi_mono.iterate k) (le_phi h)

theorem psi_iter_anti (h : s ≤ last) : Antitone fun k => psi^[k] s :=
  antitone_nat_of_succ_le fun k => (psi_mono.iterate k) (psi_le_self h)

variable [p : Params]

theorem envelope_iter_phi (m k) (h : onset < s) :
    envelope (m + k) (phi^[k] s) = envelope m s / ‖beat k‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : onset < phi^[k] s :=
      lt_of_le_of_lt (phi_iter_mono onset_lt_last.le (Nat.zero_le k)) (phi_strictMono.iterate k h)
    rw [Nat.add_succ, Function.iterate_succ_apply', envelope_phi _ hs, ih, norm_beat_succ]
    rw [div_div_eq_mul_div, ← mul_div_assoc, mul_comm _ (envelope m s)]

end Slot
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
