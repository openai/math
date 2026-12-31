module

public import OAI.Analysis.AsymptoticField.Offset
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Core
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.MatrixCD

/-!
# Freezing the quiet bank

Paper II A14.4. At the end of the second program the loop is still.
Here we go from this meridian (plus a small displacement defining a
more accurate frozen reference) to the rescaled arclength geometry
for the ride.

`ice`-coordinates are slot units. To pass to the terminal meridian
we divide lengths by rStar.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.MovingLoop

open Analysis.AsymptoticField Set ChargingGeometry

variable [Scale] [MovingLoop] [Params]

structure Freeze (h₀ : 𝓡 → 𝓡) : Prop where
  reg : Regular h₀
  periodic : Function.Periodic h₀ 1
  jet (x) : JetBound (xcap (calm, x)) h₀ x (scalePowerNorm (-0.84) * ‖r (calm, x)‖)

variable [Wind]

variable (h₀ : 𝓡 → 𝓡)

def icePos (x : 𝓡) : 𝓡 × 𝓡 :=
  chart ((calm, x), h₀ x)

/-- Velocity of the frozen profile, relative to arclength on the old loop. -/
def Freeze.vel (x : 𝓡) : 𝓡 × 𝓡 := (g (calm, x))⁻¹ • dirDerivWithin univ 1 (icePos h₀) x

def Freeze.velSq (x : 𝓡) : 𝓡 := Meridian.dot (Freeze.vel h₀ x) (Freeze.vel h₀ x)

/-- Relative metric factor. -/
def iceL (x : 𝓡) : 𝓡 := csqrt (Freeze.velSq h₀ x)

def iceC : 𝓡 :=
  (intervalIntegral 0 1 fun x => iceL h₀ x * g (calm, x)) / len calm

/-- Normalized arclength of the frozen profile, so the period
is again `len calm`. -/
def iceArc (x : 𝓡) : 𝓡 :=
  (intervalIntegral 0 x fun y => iceL h₀ y * g (calm, y)) / iceC h₀

def iceLabel (s : 𝓡) : 𝓡 :=
  Function.invFun (iceArc h₀) s

@[implicit_reducible] def rail : EmissionCurve where
  r x := (icePos h₀ (iceLabel h₀ (Slot.rStar * x))).1 / Slot.rStar
  z x := (icePos h₀ (iceLabel h₀ (Slot.rStar * x))).2 / Slot.rStar
  nr x := (nu (calm, iceLabel h₀ (Slot.rStar * x))).1
  nz x := (nu (calm, iceLabel h₀ (Slot.rStar * x))).2
  per := len calm / Slot.rStar
  c := iceC h₀

/-- Certificate for use across the seam; see `Freeze.frozen`. -/
structure Frozen : Prop where
  regular_iceL : Regular (iceL h₀)
  jet_iceL (x) :
    JetBound (xcap (calm, x)) (fun y => iceL h₀ y - 1) x (scalePowerNorm (-0.84))
  jet_iceL_self (x) : JetBound (xcap (calm, x)) (iceL h₀) x 1
  norm_iceL (x) : ‖iceL h₀ x‖ = 1
  norm_iceC : ‖iceC h₀‖ = 1
  iceC_pos : 0 < iceC h₀
  iceL_pos (x) : 0 < iceL h₀ x
  iceC_close : ‖iceC h₀ - 1‖ ≤ scalePowerNorm (-0.84)
  regular_iceArc : Regular (iceArc h₀)
  dirDerivWithin_iceArc (x) : dirDerivWithin univ 1 (iceArc h₀) x = iceL h₀ x * g (calm, x) / iceC h₀
  iceArc_zero : iceArc h₀ 0 = 0
  iceArc_add (x) : iceArc h₀ (x + 1) = iceArc h₀ x + len calm
  jet_iceArc (x) : CJetOffset (xcap (calm, x)) (iceArc h₀) x 1
  regular_iceLabel : Regular (iceLabel h₀)
  iceArc_iceLabel (s) : iceArc h₀ (iceLabel h₀ s) = s
  iceLabel_iceArc (x) : iceLabel h₀ (iceArc h₀ x) = x
  iceLabel_add (s) : iceLabel h₀ (s + len calm) = iceLabel h₀ s + 1
  dirDerivWithin_iceLabel (s) :
    dirDerivWithin univ 1 (iceLabel h₀) s =
      iceC h₀ / (iceL h₀ (iceLabel h₀ s) * g (calm, iceLabel h₀ s))
  jet_iceLabel (s) :
    CJetOffset {d | ‖d‖ ≤ 1} (iceLabel h₀) s ‖g (calm, iceLabel h₀ s)‖⁻¹
  props : letI := rail h₀; EmissionCurve.Props
  norm_r (x) :
    ‖(rail h₀).r x‖ = ‖r (calm, iceLabel h₀ (Slot.rStar * x))‖ / ‖Slot.rStar‖

omit [MovingLoop] [Wind] in
theorem rail_scale_offset (x) : CJetOffset EmissionCurve.cap (fun y => Slot.rStar * y) x 1 :=
  ((CJetOffset.id_box _ EmissionCurve.span_pos'.le).const_mul Slot.rStar).mono mul_inv_le_one

end HarmonicTransfer.MovingLoop

/-!
## Coordinates across the quiet-time seam

See Paper II A14.3–4. The frozen bank is fixed independently of variations.
Its displacement in the quiet chart is `h₀`. We use the frozen curve to
read the charging/quiet solution at the overlap with the flight. With `x`
the terminal-scale meridional coordinate, the old label is `ξ x`.
-/

namespace HarmonicTransfer.Seam

open Analysis.AsymptoticField Slot MovingLoop Set

variable [Scale]

class Floe where
  h₀ : 𝓡 → 𝓡

export Floe (h₀)

variable [Floe] [MovingLoop] [Params] [Wind]

class Iced [rl : EmissionCurve] : Prop where
  freeze : Freeze h₀
  frozen : Frozen h₀
  rail : rl = MovingLoop.rail h₀

/-- The coordinate change and its inverse. -/
def ξ (x : 𝓡) : 𝓡 := iceLabel h₀ (rStar * x)
def arctic (u : 𝓡) : 𝓡 := iceArc h₀ u / rStar

def shift (x : 𝓡) : 𝓡 := h₀ (ξ x)

/-- Jacobian dξ/dx. -/
def dj (x : 𝓡) : 𝓡 :=
  rStar * iceC h₀ / (iceL h₀ (ξ x) * g (ChargingGeometry.calm, ξ x))

def oldHeight (x h : 𝓡) : 𝓡 := rStar * h + shift x

variable [EmissionCurve] [Iced]

lemma ξ_arctic (u) : ξ (arctic u) = u := by
  unfold arctic ξ
  rw [mul_div_cancel₀ _ rStar_pos.ne', Iced.frozen.iceLabel_iceArc]

lemma emissionCurve_per : EmissionCurve.per =
    len ChargingGeometry.calm / rStar := by rw [Iced.rail]; rfl

lemma ξ_add (x) : ξ (x + EmissionCurve.per) = ξ x + 1 := by
  unfold ξ
  rw [emissionCurve_per, mul_add, mul_div_cancel₀ _ rStar_pos.ne', Iced.frozen.iceLabel_add]

lemma shift_periodic : Function.Periodic shift EmissionCurve.per := by
  intro x
  unfold shift
  rw [ξ_add, Iced.freeze.periodic]

lemma nu_ξ (x) : nu (ChargingGeometry.calm, ξ x) = EmissionCurve.nu x := by rw [Iced.rail]; rfl

lemma pos_ξ (x) : icePos h₀ (ξ x) = rStar • EmissionCurve.pos x := by
  rw [Iced.rail]
  ext <;> exact (mul_div_cancel₀ _ rStar_pos.ne').symm

lemma Y_ξ (x) : MovingLoop.Y (ChargingGeometry.calm, ξ x) =
    rStar • EmissionCurve.pos x - shift x • EmissionCurve.nu x := by
  rw [← pos_ξ, ← nu_ξ]
  exact (add_sub_cancel_right ..).symm

lemma chart_ξ (x h) :
    chart ((ChargingGeometry.calm, ξ x), oldHeight x h) = rStar •
      (EmissionCurve.pos x + h • EmissionCurve.nu x) := by
  unfold chart oldHeight
  simp only [Y_ξ, nu_ξ, smul_add, add_smul, mul_smul]
  abel

lemma norm_r_ξ (x) :
    ‖r (ChargingGeometry.calm, ξ x)‖ = ‖EmissionCurve.r x‖ * ‖rStar‖ := by
  rw [Iced.rail, Iced.frozen.norm_r, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr rStar_pos.ne')]
  rfl

lemma regular_ξ : Regular ξ := Iced.frozen.regular_iceLabel.after ((RegularOn.const _).mul .id)

lemma regular_shift : Regular shift := Iced.freeze.reg.after regular_ξ

lemma ξ_offset (x) : CJetOffset EmissionCurve.cap ξ x ‖g (ChargingGeometry.calm, ξ x)‖⁻¹ :=
  (Iced.frozen.jet_iceLabel _).comp_ball (rail_scale_offset x)

lemma shift_jet (x) :
    JetBound EmissionCurve.cap shift x (scalePowerNorm (-0.84) * ‖r (ChargingGeometry.calm, ξ x)‖) :=
  (Iced.freeze.jet (ξ x)).comp_offset (ξ_offset x)

lemma dirDerivWithin_ξ (x) : dirDerivWithin univ 1 ξ x = dj x := by
  refine (dirDerivWithin_smul_pre (iceLabel h₀) rStar x 1).trans ?_
  rw [Iced.frozen.dirDerivWithin_iceLabel]
  exact (mul_div_assoc ..).symm

lemma norm_dj (x) : ‖dj x‖ = ‖rStar‖ / ‖g (ChargingGeometry.calm, ξ x)‖ := by
  rw [dj, norm_div, norm_mul, norm_mul, Iced.frozen.norm_iceC, Iced.frozen.norm_iceL,
    mul_one, one_mul]

lemma dj_pos (x) : 0 < dj x :=
  div_pos (mul_pos rStar_pos Iced.frozen.iceC_pos) (mul_pos (Iced.frozen.iceL_pos _) (g_pos _))

lemma dj_ne (x) : dj x ≠ 0 := (dj_pos x).ne'

lemma dj_periodic : Function.Periodic dj EmissionCurve.per := by
  intro x
  rw [← dirDerivWithin_ξ, ← dirDerivWithin_ξ, ← dirDerivWithin_comp_add_right,
    funext ξ_add, dirDerivWithin_add_const]

lemma regular_dj :
    Regular dj := by rw [← funext dirDerivWithin_ξ]; exact regular_ξ.cd uniqueDiffOn_univ 1

lemma dj_jet (x) : JetBound EmissionCurve.cap dj x ‖dj x‖ := by
  have h := (ξ_offset x).dirDerivWithin_ball EmissionCurve.span_pos' 1
  rw [funext dirDerivWithin_ξ, norm_one, one_mul, EmissionCurve.span, inv_div_inv] at h
  rwa [norm_dj]

end HarmonicTransfer.Seam

end

end OAI.MathematicalPhysics.NavierStokes
