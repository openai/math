module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Basic
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.FinalInsertion.Master

open Analysis.AsymptoticField Set Filter
open Real (exp)
open scoped Topology

/-- Slot 0 (flash), 1 (two angles), 2–15 (one angle), 16 (two angles). -/
def slot (i : Fin 19) : Fin 17 :=
  ⟨if i = 1 then 1 else min 16 (i.val - 1), by split_ifs <;> omega⟩

lemma slot_zero : slot 0 = 0 := rfl

lemma slot_mono : Monotone slot := by
  intro i j h
  simp [slot]
  split_ifs <;> omega

lemma slot_eq_zero {i} : slot i = 0 ↔ i = 0 := by
  simp only [slot, Fin.ext_iff]
  split_ifs <;> omega

lemma slot_eq_one {i} : slot i = 1 ↔ i = 1 ∨ i = 2 := by
  simp only [slot, Fin.ext_iff]
  split_ifs <;> omega

lemma slot_eq_mid {i j} (hj : 1 < j) (hj' : j < 16) :
    slot i = j ↔ i.val = j.val + 1 := by
  simp only [slot, Fin.ext_iff]
  split_ifs <;> omega

lemma slot_eq_last {i} : slot i = 16 ↔ i = 17 ∨ i = 18 := by
  simp only [slot, Fin.ext_iff]
  split_ifs <;> omega

/-- A non-probe angle of a slot. -/
def lead (j : Fin 17) : Fin 19 :=
  ⟨if j = 0 then 0 else j.val + 1, by split <;> omega⟩

lemma slot_lead (j) : slot (lead j) = j := by
  simp only [slot, lead, Fin.ext_iff]; split_ifs <;> omega

lemma lead_ne (j) : lead j ≠ 18 := by
  simp only [lead, Ne, Fin.ext_iff]; split <;> omega

lemma sparse {j i} (hj : j ≠ 1) (hi : slot i = j) : i = lead j ∨ i = 18 := by
  simp only [slot, Fin.ext_iff] at hi
  simp only [lead, Fin.ext_iff]
  split_ifs at * <;> omega

variable [Scale] [p : Params]

def gap : ℝ := p.B 825
def toll (j : Fin 18) : ℝ := p.B 835 + j.val * gap

/-- Wavelength scale, including closing gap for the dummy last slot. -/
def ell (j : Fin 18) : 𝓡 := cpowN (-toll j)

abbrev pitch (i : Fin 19) := ell (slot i).castSucc

/-- Aspect-ratio choice for slot 1. -/
def delta : 𝓡 := cpowN (Expo.κ * (-0.02))

/-- Horizontal multiplier of the scaled gradient. -/
def gamma (i : Fin 19) : 𝓡 :=
  if i = 1 then -(delta * ShearAmplifier.α)
  else if i = 17 then -ShearAmplifier.α₂
  else if i = 18 then ShearAmplifier.probe
  else 1

/-- Signed horizontal carrier frequency in cycles. -/
def freq (i : Fin 19) : 𝓡 := gamma i / pitch i

/-- Vertical schedule. Prepare even across the gaps between sectors. -/
structure Reed where
  axis : 𝓡 → AsymptoticVector2
  tilt : Fin 17 → 𝓡 → 𝓡

namespace Reed

variable (r : Reed)

/-- Vertical multiplier of the scaled gradient (before the off-sector
correction from axis change). -/
def slope (i : Fin 19) (z : 𝓡) : 𝓡 :=
  if i = 0 then -ShearAmplifier.α⁻¹
  else if i = 1 then delta
  else if i = 17 then 1
  else if i = 2 ∨ i = 18 then 0
  else r.tilt (slot i) z

def phase (x : AsymptoticVector3) (i : Fin 19) : 𝓡 :=
  freq i * (r.axis (x 2) ⬝ᵥ hor x) + intervalIntegral 0 (x 2) (r.slope i) / pitch i

/-- Normalized sector gradient. -/
def normal (i : Fin 19) (z : 𝓡) : AsymptoticVector3 :=
  mk3 (gamma i • r.axis z) (r.slope i z)

/-- Physical label gradient in cycles. -/
def grad (i : Fin 19) (x : AsymptoticVector3) : AsymptoticVector3 :=
  (pitch i)⁻¹ • (r.normal i (x 2) +
    mk3 0 (gamma i * (dirDerivWithin univ 1 r.axis (x 2) ⬝ᵥ hor x)))

/-- Criteria. All bounds sharp. -/
structure Ready : Prop where
  reg : Regular r.axis
  unit (z) : r.axis z ⬝ᵥ r.axis z = 1
  jet (z) : JetBound {v | ‖v‖ ≤ exp (-p.B 800)} r.axis z 1
  tilt_regular (j) : Regular (r.tilt j)
  tilt_jet (j z) : JetBound {v | ‖v‖ ≤ exp (-p.B 810.2)} (r.tilt j) z (exp (Expo.κ * 1.642))

end Reed

/-- Maximum angular frequencies used in the joint lattice tests.
More than needed by banner angles. -/
def ceiling (i : Fin 19) : ℝ :=
  if 17 ≤ i then exp (p.B 796.9) else exp (p.B 800)

/-- Arithmetic on the horizontal frequencies. -/
structure Order : Prop where
  ell_pos (j) : 0 < ell j
  norm_ell (j) : ‖ell j‖ = exp (-toll j)
  gamma_lo (i) : exp (-(Expo.κ * 1.641)) ≤ ‖gamma i‖
  gamma_hi (i) : ‖gamma i‖ ≤ 1
  lo (i) : exp (p.B 835) ≤ ‖freq i‖
  hi (i) : ‖freq i‖ ≤ exp (p.B 836)
  gap {i j} : i < j → exp (p.B 797) * ‖freq i‖ ≤ ‖freq j‖
  wide {i j} : i < j → i < 17 → exp (p.B 800) * ‖freq i‖ < ‖freq j‖
  pair (m : Fin 19 → 𝓡) : (∀ i, m i ∈ cInt) → (∀ i, ‖m i‖ ≤ ceiling i) →
    ∀ i, ‖m i * freq i‖ ≤ ‖m ⬝ᵥ freq‖

def window : Set AsymptoticVector3 := {v | ‖hor v‖ ≤ 1 ∧ ‖v 2‖ ≤ exp (-p.B 810.2)}

namespace Reed
variable (r : Reed)

def combo (m : Fin 19 → 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ∑ i, m i • r.grad i x

/-- Consequences for phases and their scaled slopes.
Positions here in a generous through-workspace range. -/
structure Works : Prop where
  reg : Regular r.phase
  grad_regular (i) : Regular (r.grad i)
  dirDerivWithin_phase (i v x) : dirDerivWithin univ v (fun y => r.phase y i) x = v ⬝ᵥ r.grad i x
  sector (i) (x : AsymptoticVector3) (e) : (r.axis =ᶠ[𝓝 (x 2)] fun _ => e) →
    pitch i • r.grad i x = mk3 (gamma i • e) (r.slope i (x 2))
  combo_h (m x) : hor (r.combo m x) = (m ⬝ᵥ freq) • r.axis (x 2)
  jet {x} : ‖x‖ ≤ exp (p.B 800) → JetBound window r.phase x (exp (p.B 836))
  grad_jet (i) {x} : ‖x‖ ≤ exp (p.B 800) →
    JetBound window (r.grad i) x (exp (p.B 801) / ‖pitch i‖)
  combo_jet (m) : (∀ i, m i ∈ cInt) → (∀ i, ‖m i‖ ≤ ceiling i) →
    ∀ x, ‖x‖ ≤ exp (p.B 800) → JetBound window (r.combo m) x (exp (p.B 802) * ‖m ⬝ᵥ freq‖)
  dual (i) : ∃ v : AsymptoticVector3 → AsymptoticVector3, Regular v ∧
    (∀ x, ‖x‖ ≤ exp (p.B 800) → JetBound window v x (exp (p.B 802))) ∧
    ∀ j, slot j = slot i → ∀ x, (v x) ⬝ᵥ (pitch j • r.grad j x) = if j = i then 1 else 0

end Reed

class Law : Prop where
  order : Order
  works (r : Reed) : r.Ready → r.Works

end PressureFeedback.FinalInsertion.Master

end

end OAI.MathematicalPhysics.NavierStokes
