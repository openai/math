module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced

/-!
# Dark sensors: locality and growth window

The leading sensor response (Ci4.3) applies also for low regularity data.
Here we record:

* locality of the reading to a disk and time band;
* insensitivity to changes purely in scale;
* a bound even for fields growing rapidly away from the sensing time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Code

variable [Cal.Device]
local notation "ly" => Budget.level YY

/-- Sensor read window. -/
def InEar (t : Hy Trial) (g : Hy Gate) (i : Hy ℤ) (x : Hy (V 4)) : Prop :=
  Ev (rad (sp x) ≤ 0.130 ∧ |x 0 - cal.time i| ≤ (t.N g.bank + 1) * cal.P)

/-- Growth envelope for testing a sensor. Only first derivatives needed. -/
structure Audible (t : Hy Trial) (g : Hy Gate) (i : Hy ℤ) (m : Hy Fld) : Prop where
  cd {x : Hy (V 4)} : InEar t g i x → Ev (ContDiffAt ℝ 1 m x)
  bound {x : Hy (V 4)} : InEar t g i x →
    jnorm 1 m x ≲[ly] Real.exp (0.2 * Λ * |x 0 - cal.time i|)

class SensorAPI [Cal.Program] [Built] [Paint] : Prop where
  locality [Scale] {t : Hy Trial} {g : Hy Gate} : Dark t g →
    ∀ {i : Hy ℤ} {m n : Hy Fld},
    (∀ x : Hy (V 4), InEar t g i x →
      Ev (∃ c : ℝ, m x = n x + c • EAlg.Reduced.scale)) →
    Ev (Paint.sensor t g i m = Paint.sensor t g i n)
  limit_sensor [Scale] {t : Hy Trial} {g : Hy Gate} : Dark t g →
    ∀ {i : Hy ℤ} {m : Hy Fld}, Audible t g i m → Paint.sensor t g i m ≲[ly] 1

namespace Dark
export SensorAPI (locality limit_sensor)
end Dark

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
