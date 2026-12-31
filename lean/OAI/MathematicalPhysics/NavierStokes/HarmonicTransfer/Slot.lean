module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Slot clocks and units

Common conventions of Paper II for two-way matching (`A17:clocks`,
"Units and notation"). The manuscript's slot scale ratio is `Nscl`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Slot
open Analysis.AsymptoticField
variable [Scale]

/-- Terminal time unit in slot units (`1/(n²T)`). -/
abbrev hStar : 𝓡 := (Nscl ^ 2 * emissionTimescale)⁻¹

/-- From child time to parent time. -/
def phi (s : 𝓡) : 𝓡 := 1 + s / Nscl ^ 2

/-- From parent time to child time. -/
def psi (s : 𝓡) : 𝓡 := (s - 1) * Nscl ^ 2

/-- Right endpoint of a slot. -/
def last : 𝓡 := Nscl ^ 2 / (Nscl ^ 2 - 1)

/-- From slot time to terminal time. -/
def term (s : 𝓡) : 𝓡 := (s - 1) / hStar

/-- From terminal time to slot time. -/
def slot (t : 𝓡) : 𝓡 := 1 + t * hStar

theorem Nscl_pos : 0 < Nscl := cpowN_pos _
theorem emissionTimescale_pos : 0 < emissionTimescale := cpowN_pos _
private theorem Nscl_sq_pos : 0 < Nscl ^ 2 := pow_pos Nscl_pos _
theorem hStar_pos : 0 < hStar := inv_pos.mpr (mul_pos Nscl_sq_pos emissionTimescale_pos)

@[simp] theorem psi_phi (s) : psi (phi s) = s := by
  rw [psi, phi, add_sub_cancel_left, div_mul_cancel₀ _ Nscl_sq_pos.ne']

@[simp] theorem phi_psi (s) : phi (psi s) = s := by
  rw [phi, psi, mul_div_cancel_right₀ _ Nscl_sq_pos.ne', add_sub_cancel]

@[simp] theorem slot_term (s) : slot (term s) = s := by
  rw [slot, term, div_mul_cancel₀ _ hStar_pos.ne', add_sub_cancel]

@[simp] theorem term_slot (s) : term (slot s) = s := by
  rw [term, slot, add_sub_cancel_left, mul_div_cancel_right₀ _ hStar_pos.ne']

@[simp] theorem phi_zero : phi 0 = 1 := by simp [phi]
@[simp] theorem psi_one : psi 1 = 0 := by simp [psi]
@[simp] theorem slot_zero : slot 0 = 1 := by simp [slot]
@[simp] theorem term_one : term 1 = 0 := by simp [term]

theorem phi_strictMono : StrictMono phi :=
  fun _ _ h => add_lt_add_right ((div_lt_div_iff_of_pos_right Nscl_sq_pos).mpr h) _

theorem psi_strictMono : StrictMono psi :=
  fun _ _ h => phi_strictMono.lt_iff_lt.mp (by rwa [phi_psi, phi_psi])

theorem term_strictMono : StrictMono term :=
  fun _ _ h => (div_lt_div_iff_of_pos_right hStar_pos).mpr (sub_lt_sub_right h _)

theorem slot_strictMono : StrictMono slot :=
  fun _ _ h => term_strictMono.lt_iff_lt.mp (by rwa [term_slot, term_slot])

variable {s t : 𝓡}

theorem phi_mono : Monotone phi := phi_strictMono.monotone
theorem psi_mono : Monotone psi := psi_strictMono.monotone
theorem term_mono : Monotone term := term_strictMono.monotone
theorem slot_mono : Monotone slot := slot_strictMono.monotone

theorem phi_le : phi s ≤ t ↔ s ≤ psi t := by rw [← phi_strictMono.le_iff_le (a := s), phi_psi]

theorem phi_lt : phi s < t ↔ s < psi t := by rw [← phi_strictMono.lt_iff_lt (a := s), phi_psi]

theorem psi_le : psi s ≤ t ↔ s ≤ phi t := by rw [← psi_strictMono.le_iff_le (a := s), psi_phi]

theorem psi_lt : psi s < t ↔ s < phi t := by rw [← psi_strictMono.lt_iff_lt (a := s), psi_phi]

theorem term_le : term s ≤ t ↔ s ≤ slot t := by rw [← term_strictMono.le_iff_le (a := s), term_slot]

theorem term_lt : term s < t ↔ s < slot t := by rw [← term_strictMono.lt_iff_lt (a := s), term_slot]

theorem slot_le : slot s ≤ t ↔ s ≤ term t := by rw [← slot_strictMono.le_iff_le (a := s), slot_term]

theorem slot_lt : slot s < t ↔ s < term t := by rw [← slot_strictMono.lt_iff_lt (a := s), slot_term]

theorem phi_sub_phi (s t) : phi s - phi t = (s - t) / Nscl ^ 2 := by
  rw [phi, phi, add_sub_add_left_eq_sub, sub_div]

theorem psi_sub_psi (s t) : psi s - psi t = (s - t) * Nscl ^ 2 := by
  rw [psi, psi, ← sub_mul, sub_sub_sub_cancel_right]

theorem slot_sub_slot (s t) : slot s - slot t = (s - t) * hStar := by
  rw [slot, slot, add_sub_add_left_eq_sub, sub_mul]

theorem term_sub_term (s t) : term s - term t = (s - t) / hStar := by
  rw [term, term, ← sub_div, sub_sub_sub_cancel_right]

theorem term_eq_psi (s) : term s = psi s * emissionTimescale := by
  rw [term, hStar, div_inv_eq_mul, psi, mul_assoc]

theorem psi_eq_term (s) : psi s = term s / emissionTimescale :=
  (eq_div_iff emissionTimescale_pos.ne').mpr (term_eq_psi s).symm

theorem term_phi (s) : term (phi s) = s * emissionTimescale := by rw [term_eq_psi, psi_phi]
theorem psi_slot (s) : psi (slot s) = s / emissionTimescale := by rw [psi_eq_term, term_slot]

section Last

theorem one_lt_Nscl : 1 < Nscl := col_lt Nscl_pos.le (by trop [])

private theorem den_pos : 0 < Nscl ^ 2 - 1 :=
  sub_pos.mpr (one_lt_pow₀ one_lt_Nscl (by decide))

theorem one_lt_last : 1 < last :=
  (one_lt_div den_pos).mpr (sub_lt_self _ zero_lt_one)

theorem last_pos : 0 < last := zero_lt_one.trans one_lt_last

theorem last_sub_one : last - 1 = 1 / (Nscl ^ 2 - 1) := by
  rw [last, div_sub_one den_pos.ne', sub_sub_cancel]

@[simp] theorem psi_last : psi last = last := by
  rw [psi, last_sub_one, one_div, mul_comm, ← div_eq_mul_inv, last]

@[simp] theorem phi_last : phi last = last := by simpa using phi_psi last

@[simp] theorem norm_last : ‖last‖ = 1 := by
  unfold last
  trop []

theorem norm_last_sub_one : ‖last - 1‖ = ‖Nscl‖⁻¹ ^ 2 := by
  rw [last_sub_one]
  trop []

end Last

variable [Params]

/-- Terminal length unit in slot units. -/
abbrev rStar := Rc / Nscl

/-- Terminal velocity unit in slot units. -/
abbrev vStar := rStar / hStar

abbrev bg : ℝ := 0.14 + 0.7 * Ex.b
abbrev Bg : 𝓡 := cpowN bg

/-- Time scale near the end of the quiet period (A6.1), in slot units. -/
abbrev t0 := Bg / vStar

/-- Onset of regular-return corrections. Cf. the left endpoint
of the interval `𝓘` in A17. -/
def onset := 1 - 0.9 * t0

/-- Onset of impulse calculation. -/
def kick := phi onset

theorem Rc_pos : 0 < Rc := cpowN_pos _
theorem rStar_pos : 0 < rStar := div_pos Rc_pos Nscl_pos
theorem vStar_pos : 0 < vStar := div_pos rStar_pos hStar_pos
theorem t0_pos : 0 < t0 := div_pos (cpowN_pos _) vStar_pos

theorem onset_lt_one : onset < 1 := sub_lt_self _ (mul_pos (by norm_num) t0_pos)

theorem term_onset : term onset = -(0.9 * t0) / hStar := by
  rw [term, onset, sub_right_comm, sub_self, zero_sub]

@[simp] theorem psi_kick : psi kick = onset := psi_phi onset

theorem norm_onset_sub_one : ‖onset - 1‖ = ‖t0‖ := by
  rw [onset, sub_right_comm, sub_self, zero_sub, norm_neg, norm_mul,
    show (0.9 : 𝓡) = 9 / 10 by norm_num, norm_div, norm_ofNat_col, norm_ofNat_col,
    div_one, one_mul]

theorem onset_lt_last : onset < last := onset_lt_one.trans one_lt_last
theorem kick_lt_last : kick < last := (phi_strictMono onset_lt_last).trans_eq phi_last

variable [FarApart]

theorem norm_t0_lt : ‖t0‖ < ‖Nscl‖⁻¹ := by trop []

theorem norm_onset : ‖onset‖ = 1 := by
  trop [norm_onset_sub_one, norm_t0_lt]

theorem onset_lower : 0.99 < onset := by
  rw [← sub_lt_sub_iff_left 1, show (1 : 𝓡) - 0.99 = 1 / 100 by norm_num]
  apply col_lt (by positivity)
  rw [norm_sub_rev, norm_onset_sub_one]
  trop []

theorem onset_pos : 0 < onset := lt_trans (by norm_num) onset_lower

theorem one_lt_kick : 1 < kick := phi_zero ▸ phi_strictMono onset_pos

theorem onset_lt_kick : onset < kick := onset_lt_one.trans one_lt_kick

theorem norm_last_sub_onset : ‖last - onset‖ = ‖t0‖ := by
  rw [← sub_sub_sub_cancel_right last onset 1]
  trop [norm_last_sub_one, norm_onset_sub_one]

theorem norm_last_sub_kick : ‖last - kick‖ = ‖t0‖ / ‖Nscl‖ ^ 2 := by
  rw [← phi_last, kick, phi_sub_phi, norm_div, norm_last_sub_onset, norm_pow]

end HarmonicTransfer.Slot

namespace HarmonicTransfer
open Analysis.AsymptoticField

namespace Slot
variable [Scale] [p : Params]

/-! ## Stress coefficient

For matching at prescribed stress (Paper II, A17, A19;
their τ, with string tension modulation γ separately).

In slot units. We normally vary the stress coefficient σ in
a germ around 0, solve the nonlinear stressed equations, and
then take the first jet at zero. The **matched readouts** use
the combined velocity (value at 0 plus τ times σ derivative).
The definition of the readout needs only that germ; its bounds
can cash in the working disk (τ smaller than its radius).

`Slot.Stress` specifies this **fixed** τ in a construction.
`Slot.sigLoose`, `Slot.sigWorking` are useful radii
for varying σ during individual calculations. These and all bounds
here use norms relative to T (the ambient `Scale`).
-/

abbrev sigLoose : ℝ := Real.exp (-p.B 255)

abbrev sigWorking : ℝ := Real.exp (-p.B 260)

/-- Upper bound on the norm of the fixed τ in matching. -/
abbrev tauBound : ℝ := Real.exp (-p.B 270)

/-- Prescribed coefficient for combined readings, in slot units. -/
class Stress where
  tau : 𝓡
  bound : ‖tau‖ ≤ tauBound

abbrev tau [Stress] : 𝓡 := Stress.tau

end Slot

namespace ChamberSolution
open Slot Set
variable [Scale] [Params]

/-- The stress multiplier in terminal units for a slot multiplier σ.
The change is as for an acceleration. -/
def terminalCoeff (σ : 𝓡) : 𝓡 := σ * (hStar ^ 2 / rStar)

lemma accel_mul (σ : 𝓡) : vStar / hStar * terminalCoeff σ = σ := by
  have k (x y : 𝓡) (hx : 0 < x) (hy : 0 < y) :
      x / y / y * (σ * (y ^ 2 / x)) = σ := by field_simp
  exact k _ _ rStar_pos hStar_pos

/-- Loose disk in stress. -/
def loose : Set 𝓡 := {σ | ‖σ‖ ≤ sigLoose}

/-- Working disk. -/
def disk : Set 𝓡 := {σ | ‖σ‖ < sigWorking}

theorem zero_mem_disk : 0 ∈ disk :=
  norm_zero.trans_lt (Real.exp_pos _)

def base (I : Set 𝓡) : Set (𝓡 × 𝓡) := I ×ˢ disk

end ChamberSolution
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
