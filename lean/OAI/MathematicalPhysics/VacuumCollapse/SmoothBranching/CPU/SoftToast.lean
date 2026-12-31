module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumTuned
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual

/-!
# Soft anchor contracts (Cl4)

On each window use a single station book (nominal solution plus
variation for the anchor's perturbations and forcing). This
approximates the low-passed fields. We use two points of view:

* the damped station equation (damping is beyond the prices
  needed here);
* matching the fields themselves, with prices in spacetime
  frequencies. Both the equation and the high-solver replay
  will use those packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Ultra Param Low Stab
open scoped FastInstances

variable [Cal.Device] [Bench] [Stock] [Scope] [Annual]

/-- Station equation to first order in a book. -/
class BookLaw [Playback] : Prop where
  accel [Scale] {c : Hy ℝ} {R : Hy Fld} {bk : Hy Book} :
    Alive c → Force A R → BookOk c bk →
    let v : Hy Pair := play (focus c) R bk
    let tk : Hy Station := ticket (focus c)
    WindowJet c health 0 (A - 100) v.1 →
    (∀ t : Hy ℝ, NearTime c t → PairRead t (A - 100) v) →
    ∀ x : Hy (V 4), InCh x → NearTime c (x 0) →
      ‖accelT tk x + daccelT tk v.1 x - R x‖ ≲[sub] hh ^ (4 * b * S)

/-- The anchor field comparison. -/
class Toast [Drum] [Servo] : Prop where
  read [Scale] {c : Hy ℝ} {R m : Hy Fld} :
    Alive c → Force A R → WindowJet c healthLo 0 (100 * A) (sw R - m) →
    WindowJet c kReader 0 (90 * A) (softN R - m)
  pays [Scale] {c : Hy ℝ} {R m : Hy Fld} :
    Alive c → Force A R → WindowJet c healthLo 0 (100 * A) (sw R - m) →
    ∀ {x k : Hy (V 4)} {r : Hy ℝ}, InCh x → NearTime c (x 0) →
      Freq k r → Ev (r ≤ 3 * b) →
      Pays (Bsoft R - (uT (ticket (focus c)) + m)) x k (r*S + 50*A)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.deviceClock SmoothBranching.CPU.deviceClockOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
