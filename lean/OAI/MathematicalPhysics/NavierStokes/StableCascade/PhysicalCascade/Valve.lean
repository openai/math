module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SmoothPayloads
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.SlotSessions
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Wires
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Raw.Road


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField Set Mesh Calendar

variable [Scale] [p : Params] [SlotSession]

/-- Valve for a meshed slot. `minus` is unposed, through life (not clipped
to the minus chamber's window); `main` posed through Main.
Velocities as used in nominal time during the respective windows;
`minus` always same raw velocity contribution (multiply by `α`
for nominal-time Trip use).
`charge` is an intrinsic vorticity jump. -/
class Valve where
  minus : ∀ {i}, Session i → PktStream m (cash 218.1 i)
  main : ∀ {i}, Session i → PktStream m (cash 218.1 i)
  charge : ∀ {i}, Session i → Pkt m (1.42 * dRad i)

namespace Valve

open PoseLine (bundle)
open FrameRegistration.Raw (α P)
open scoped FastVector

variable [Valve] [Almanac] [Calendar] [Command] [PoseLine]

structure Good (i : ℕ) : Prop where
  minus_eq (s : Session i) (t : ℝ) : ⇑(minus s t) = gust s t
  main_eq (s : Session i) {t} : t ∈ FrameRegistration.Raw.main i →
    ⇑(main s t) = α (bundle s) t • (P (bundle s) t).seat.turn (gust s t)
  off_main (s : SlotSession.Session i) {t} : t ∉ FrameRegistration.Raw.main i → ⇑(main s t) = 0
  charge_eq (s : Session i) :
    ⇑(charge s) = (FrameRegistration.Raw.m (bundle s))⁻¹ ^ 2 •
      (P (bundle s) 0.18).seat.pull (grant s)
  minus_le (s : Session i) : ‖minus s‖ ≤ (high 956 i)⁻¹
  main_le (s : Session i) : ‖main s‖ ≤ (high 955 i)⁻¹
  core (s : Session i) {t y} : 0.18 ≤ t → 0.76 ≤ D i t y →
    ‖curl (main s t) y‖ ≤ chilly 0.0024 i
  charge_le (s : Session i) :
    ‖charge s‖ ≤ Real.exp (-(xFund i ^ (0.98 : ℝ)))
  spot (s : Session i) {y} : charge s y ≠ 0 → 0.55 ≤ D i 0.18 y
  past {s u : Session i} {a j} : Past s u a j → ∀ t < time i a j,
    minus s t = minus u t ∧ main s t = main u t
  charge_past {s u : Session i} {a j} : Past s u a j → Mature i a j → charge s = charge u
  blank (s : Session i) : Blank s → minus s = 0 ∧ main s = 0 ∧ charge s = 0

class Paid : Prop where
  good : Ev i, Good i

end Valve

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes
