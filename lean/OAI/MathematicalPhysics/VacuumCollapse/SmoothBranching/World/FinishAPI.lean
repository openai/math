module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Pre.Pre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldReadyA
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalConclusion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Sign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Switch

/-!
# World stage outputs to headline assembly

`WinA` and its analogue for C concern *one sequence* of launched data. They give eventual
success at the causal conclusions.
They are intermediate: openness, incoming news, and e.g. possible-futures
multiplicity are handled elsewhere.

Also here, the workspace finish interface used within the crease construction.
Given a painted workspace after locating pre, panels and horizon signals,
the reduction yields the causal conclusions. In particular, here one can
end up using the past side of a maximal development as past slab; we don't
have to condition the future causal proofs on completeness results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Workspace

/-- An emitter with the basic seam-sampling and tip behavior. -/
structure Chip (w : Workspace) (p : Emitter.Profile) (M : Set w.N) (winding massive : Bool)
    (a : ℝ) (γ : ℝ → Tangent w.N) : Prop where
  emitter : w.g.IsEmitter M winding massive a γ
  tip : w.Tip (fun t => (γ t).base) (𝓝[<] 0)
  samples : Emitter.Samples p w.ic γ

/-- The A workspace wins (for one data set). Conclusion for *any* choice of the
two emitters with basic properties, so we can later pick emitters for observables. -/
structure WinsA (w : Workspace) (r : ℕ) (d : Data) (gi ge rp : V 4 → Mat 4 4)
    (G : Graph.Horizon) (F : Sky w.N) (s : Strip w.N) (p : Emitter.Profile) : Prop where
  sol : w.SolvedA r d gi ge rp G F s
  pre : w.Pre (w.preA G s)
  mg : w.g.MG (w.preA G s ∩ w.P) w.σ
  realizes : Emitter.Realizes p w.ic w.g (w.preA G s ∩ w.P) gi
  chips : ∃ (a : Bool → ℝ) (γ : Bool → ℝ → Tangent w.N),
    ∀ i, w.Chip p (w.preA G s ∩ w.P) true i (a i) (γ i)
  conclusion : ∀ (a : Bool → ℝ) (γ : Bool → ℝ → Tangent w.N),
    (∀ i, w.Chip p (w.preA G s ∩ w.P) true i (a i) (γ i)) →
    CausalConclusionA r w.g (w.preA G s ∩ w.P) w.σ w.P w.h (w.preA G s) w.D F
      (w.cylinder G s) a γ

/-- Causal success in C. -/
structure CompletesC (w : Workspace) (d : Data) (gi : V 4 → Mat 4 4) (F : Sky w.N)
    (p : Emitter.Profile) (B H : Set w.N) : Prop where
  ready : w.Ready ∞ d gi F
  pre : w.Pre B
  mg : w.g.MG (B ∩ w.P) w.σ
  realizes : Emitter.Realizes p w.ic w.g (B ∩ w.P) gi
  chips : ∃ (a : Bool → ℝ) (γ : Bool → ℝ → Tangent w.N),
    ∀ i, w.Chip p (B ∩ w.P) false i (a i) (γ i)
  conclusion : ∀ (a : Bool → ℝ) (γ : Bool → ℝ → Tangent w.N),
    (∀ i, w.Chip p (B ∩ w.P) false i (a i) (γ i)) →
    CreasedConclusion w.g (B ∩ w.P) w.σ w.P H w.h B w.D F a γ

end Workspace

class WinA [Run] [Chambers] [Closed.Passage] [Worlds] [Skies] [Strips] [EmitterStart] :
    Prop where
  success : ∀ᶠ n in atTop,
    (Worlds.w n).WinsA Run.r (Run.d n) (Chambers.gi n) (Chambers.ge n)
      (Closed.Passage.repaired n) (Closed.Passage.h n) (Skies.sky n)
      (Strips.s n) EmitterStart.profile

/-- The chamber transition map at the common rim. -/
class SwitchMap [Worlds] : Prop where
  ok : ∀ᶠ n in atTop, ∀ x ∈ (Worlds.w n).I ∩ (Worlds.w n).E,
    (Worlds.w n).ec ∘ (Worlds.w n).ic.symm =ᶠ[𝓝 ((Worlds.w n).ic x)] switch

class FinishAPI : Prop where
  finishC {w : Workspace} {d : Data} {gi : V 4 → Mat 4 4} {F : Sky w.N} {B M H S : Set w.N}
    {p : Emitter.Profile}
    (ready : w.Ready ∞ d gi F)
    (pre : w.Pre B)
    (m : M = B ∩ w.P)
    (h : w.P ∩ frontier M = H)
    (star : S ⊆ H)
    (panels : w.g.Panels M S)
    (almost : w.N.Null 3 (H \ S))
    (domain : p.D = disk)
    (emission : Emitter.EngineI p gi false)
    (broadcast : w.Broadcast p.P p.x H)
    (sky : F.Paint w.g w.h M B w.P w.D)
    (crease : ∃ x, w.g.CreaseAt H x)
    (visible : ∀ x ∈ range w.σ, w.h.Visible M B x) :
      w.CompletesC d gi F p B H

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
