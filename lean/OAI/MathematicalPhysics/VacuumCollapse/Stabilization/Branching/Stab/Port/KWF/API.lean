module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.ScopeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Install
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Packet
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF

/-!
# The direct kernel

KWF (kernel wavefront) produces a suitable kernel before controller
design, and permits using that kernel after design to analyze pulses.

Hi2, Hk, Xn2; [V] I.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Filter SmoothBranching.Stab.Pigment
open scoped Topology ContDiff

/-- Kernel identities for a smooth passive sky send. -/
def KernelSends [Tracks] {e : Cal.Env} {n : ℕ} (b : Scope e n) (k : Kernel) : Prop :=
  ∀ (z : Sky), z ∈ b.O → ∀ (T : ℝ), Cruise b.s z T →
  ∃ U ∈ 𝓝 z, ∀ ρ : Sky → ℝ, ContDiff ℝ ∞ ρ → tsupport ρ ⊆ U →
    let f := Pigment.send b.g b.s.u.uncurry T ρ
    b.B f = (∫ y, ρ y • b.responses.S y) ∧
    ∀ w ∈ b.recv, (∀ y ∈ tsupport ρ, Free b.shell b.O y w ∨ w.t < y.t) →
      b.read (b.ret f) w = ∫ y, ρ y * k y w

class API [Tracks] [Stage] : Prop where
  kernel {e : Cal.Env} {n : ℕ} {b : Scope e n} :
    b.OK → ZoneOK e.farm b.shell b.O → Floor b.shell b.O →
    ∃ k, Sound b.shell b.O b.η b.responses k ∧ PulseAPI b b.responses k ∧ KernelSends b k
  cruise {e : Cal.Env} {n : ℕ} {b : Scope e n} {z : Sky} {T : ℝ} :
    b.OK → (b.Segment z (z.t + T) ↔ Cruise b.s z T)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF
