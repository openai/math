module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.SensorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.GenericDetect

/-!
# Testing the dark sensors at generic model scale

To exploit detection by link readings, we work on a family with
a growth envelope in a long window, having a model-scale limit about
the link's echo. This yields a test relating an infinitesimal sensor
reading to vanishing (in the truncation limit) in the generic model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Code Stab Generic.Sense Filter
open scoped Topology Matrix.Norms.Elementwise

variable [Cal.Device]
local notation "ly" => Budget.level YY

structure Approaches (m : Hy Fld) (i : Hy ℤ) (n : Hy Fld) : Prop where
  std : Std YY n
  cd {x : Hy (V 4)} : Ev (rad (sp x) ≤ 0.130) → x 0 ≲[ly] 1 → Ev (ContDiffAt ℝ 1 n x)
  close {x : Hy (V 4)} : Ev (rad (sp x) ≤ 0.130) → x 0 ≲[ly] 1 →
    jnorm 1 (fun y => m (y + tx (cal.time i) 0) - n y) x ≺[ly] 1

def Misses [Bench] [Stock] [Scope] [Venue] [Display] [UIdx] (e : Link) (n : Fld) : Prop :=
  let c := Display.cmd generic
  let g := (Venue.site generic).i
  let s := sensor (c.kit.sample c.job g c.knobs 0) c.job.d e
  let d := fun x => fderiv ℝ EAlg.Reduced.decode ((Scope.u generic).uncurry x) (n x)
  Tendsto (fun ab : ℝ × ℝ => s.read g d ab.1 ab.2) (atBot ×ˢ atTop) (𝓝 0)

class SensorTest [Bench] [Stock] [Scope] [Venue] [Display]
    [Cal.Program] [Built] [Paint] : Prop where
  test [Scale] {t : Hy Trial} {g : Hy Gate} : Dark t g →
    ∀ {i : Hy ℤ} {m n : Hy Fld}, Audible t g i m → Approaches m i n →
      Paint.sensor t g i m ≺[ly] 1 → Ev (Misses (layout.sensor g) n)

namespace Dark
export SensorTest (test)
end Dark

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
