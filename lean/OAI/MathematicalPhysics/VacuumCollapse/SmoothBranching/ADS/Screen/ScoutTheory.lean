module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Picture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk.CollarKiosk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Door

/-!
# Accuracy of the reading

ADS qscreen. A reader can be chosen once for a pilot. We compare in an
uncontrolled solution, given its picture. In station axes, the electric
reading of the regular filling is accurately recovered by the uncalibrated
reading.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo Kiosk

variable [Request] [Design] [Block] [Loom] [Tidy]

structure Scout (q : Pilot) (r : Kiosk.Reader) : Prop where
  ok : r.Ok
  accuracy {k P σ p b a} :
    Enabled q k P σ p none 0 →
    Cast q k P (regular P.s σ p) b a →
    Inside ⟨q, r, none⟩ σ b.Q a.sound →
    Kin.SameB ftn (Kin.clean q σ.ν ftn b.Q a.sound.1 a.sound.2) 0 →
      ∀ T, Price (life - 10^100 * lumen)
        (auspice q.width r (here b.Q a.sound) T -
          Spectrum.observe b.Q (lamp (regular P.s σ p) (ftn * T)))

class ScoutTheory : Prop where
  scout (q : Pilot) : q.Worthy → ∃ r, Scout q r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
