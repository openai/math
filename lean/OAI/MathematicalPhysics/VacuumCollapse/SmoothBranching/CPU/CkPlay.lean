module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkLive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoPermit

/-!
# Playing back the circuit

Ck9, Cl, Cr. A solution of the logic equation,
with a guarantee on the writing source that the high solver
will use. This is a step towards showing what was written will
play back correctly in the overlap.

We'll write the actual source as:

* a field term, on which the solution operator regains a local field;
* the launch, which has a simple description in terms of tape;
* an error.

The error is cheap, but may not in general be cheap enough for
taking a big frequency drop in the solution. Our claim is that on
*seen* rays (big frequency drop possible with small kicks) it is
cheap enough.

In particular this version doesn't require a replay-input clamp.
We needn't show, for example, that certain wrong harmonics can't be
present in the writing source. We only need to check those that
could play back.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Cal Low Bridge

variable [Device] [Drum] [Servo] [Signals]
variable [Playback] [RedRead] [Low.Program] [Pulse]

def playError : Hy (Fld → Terms → Fld → Fld) :=
  fun R E W =>
    let n := softN R
    writing n (qOut n .write E) - lWave n W - launch n

structure PlaybackLaw (R : Hy Fld) (E : Hy Terms) (W : Hy Fld) : Prop where
  regular : Ch 1 (0.9989 * (S : ℝ)) W
  small [Scale] {x : Hy (V 4)} : InCh x →
    Ev (ContinuousAt (playError R E W) x) ∧
    ‖playError R E W x‖ ≲[sub] hh ^ (0.9985 * (S : ℝ))
  seen [Scale] {b : Hy Beam} {r a : Hy ℝ} :
    InCh b.x → Seen b → Freq b.k r → Ev (0.998 ≤ r ∧ r ≤ 1) →
    Std YY a → NarrowR (playError R E W) b a → Ev (r * S + 1.80 * A ≤ a)

variable [LiveGate]

structure Settlement (e : Hy (Fld → Fld → Terms)) : Prop extends Settled e where
  playback {R f : Hy Fld} :
    Force A R → Ch 1 (10 * (S : ℝ)) f →
    ∃ W : Hy Fld, PlaybackLaw R (e R f) W

class PlayAPI : Prop where
  solution : ∃ e : Hy (Fld → Fld → Terms), Settlement e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
