module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Picture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot.Worthy

/-!
# Inner comparison in a picture

An immediate use of the picture hypotheses: the instantaneous model
can be replaced by the plain pilot for moderately accurate comparisons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

public section

open ZoomCalc Wave Wave.Lab

variable [Request] [Design] [Block] [Loom]

class PictureTheory : Prop where
  budget {R : Range} {j} :
    R.Valid j → Budget R.k (s 500)

  pilot {q : Pilot} {R j g₀ b a} :
    q.Worthy → Picture q R j g₀ b a → Price (lumen / 4) (lapse g₀ - 1) → Price 0 b.omega →
      (∀ x ∈ innerBand (s 500),
        Price (lumen / 4) (Kin.inner ftn b.Q a.sound.1 x - q.g x)) ∧
      ∀ T n, Price (lumen / 4) (Knob.point n (a.sound.2 T - Kin.stand))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
