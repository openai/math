module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldSignalStrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Pre.Pre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Sign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalPassage

/-!
# Signals in the workspace

Supply broadcasts (inter-chamber signals after placement, to the whole
physical horizon) and use these broadcasts with an emitting observer, in
both problems. In A we can upgrade: we get point-to-point timelike arrival
in the physical spacetime to every horizon point from *all* late I points,
and robust broadcasting to a uniform pre strip.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false
public section

open Set Filter
open scoped Topology

class Signals : Prop where
  /-- Strip arrival (closed face). -/
  strip_signal {w : Workspace} {r gi ge rp G F s T red}
      (h : w.ShapeA r gi ge rp G F s) (chat : Chatter gi ge T red G.toRadGraph) :
    ∃ ε > 0, ∃ U ∈ 𝓝 red, ∀ᶠ k : ℕ in atTop, ∀ x ∈ U ∩ disk, ∀ p ∈ eCoords,
      p 0 = -(k * T) → -G.gap p ∈ Icc 0 ε →
      w.h.Chron w.P (w.ic.symm (tx ((k + 1 : ℝ) * T) x)) (w.ec.symm p)
  /-- Full arrival to the physical horizon (closed face). -/
  lateChron {w : Workspace} {r gi ge rp G F s T red}
      (h : w.ShapeA r gi ge rp G F s) (chat : Chatter gi ge T red G.toRadGraph) :
    ∀ y ∈ w.P ∩ w.hzA G s, ∃ t, ∀ x ∈ w.I, t ≤ w.τ x → w.g.Chron w.P x y
  broadcast {w : Workspace} {r gi ge rp G F s T red}
      (h : w.ShapeA r gi ge rp G F s) (chat : Chatter gi ge T red G.toRadGraph) :
    w.Broadcast T red (w.P ∩ w.hzA G s)
  /-- Broadcast to points with ancestors near the pin (creased case). -/
  broadcast_pin {w : Workspace} {gi ge T red pin} {H : Set w.N}
      (b : Beacon gi ge T red {pin}) (hT : 0 < T) (hw : w.Good)
      (ib : BoxMatch w.g w.ic iCoords gi) (eb : BoxMatch w.g w.ec w.ann ge)
      (full : eCoords ⊆ w.ann)
      (ancestor : ∀ p ∈ H, ∀ W ∈ 𝓝 pin, ∀ᶠ k : ℕ in atTop, ∃ z ∈ W,
        z ∈ annulus ∧ w.h.Causal w.W (w.ec.symm (tx (-(k * T)) z)) p) :
    w.Broadcast T red H
  /-- An emitter signals to broadcast targets in the physical closure. -/
  signal {w : Workspace} {p : Emitter.Profile} {B H : Set w.N} {winding massive a γ}
      (bc : w.Broadcast p.P p.x H)
      (hw : w.Good) (hb : w.Pre B)
      (hc : w.h.Cauchy (B ∩ w.P) (range w.σ)) (sub : H ⊆ closure B ∩ w.P)
      (dom : p.D = disk) (emit : w.g.IsEmitter (B ∩ w.P) winding massive a γ)
      (tip : Emitter.Tip p w.ic (fun t => (γ t).base) (𝓝[<] 0))
      (samples : Emitter.Samples p w.ic γ) :
    w.g.Signal (B ∩ w.P) w.σ w.P H B a γ

namespace Workspace.ShapeA
export Signals (strip_signal lateChron broadcast)
end Workspace.ShapeA

namespace Beacon
export Signals (broadcast_pin)
end Beacon

namespace Workspace.Broadcast
export Signals (signal)
end Workspace.Broadcast

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
