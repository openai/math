module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.TapeImage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.ScopeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tent.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

open scoped Names

open_stabilization_methods

/-!
# Roof conditions at a scope

Geometric background for testing away from tents, zooming, and filling.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open SmoothBranching.Distr SmoothBranching.Bichar
open scoped ContDiff
open scoped Matrix.Norms.Elementwise

lemma ample {θ : Turf} (h : θ.Valid) : θ.a + 100 ≤ θ.display := by
  unfold Turf.display Turf.xt
  upar at h.tower

namespace Scope

variable {e : Cal.Env} {n : ℕ} [Cal.SiteCore]

structure Hut (b : Scope e n) : Prop extends Tent.Roof b where
  radius {x} : x ∈ b.closedInside → rad (sp x) < 0.12
  regular {x : V 4} : rad (sp x) < 0.12 → Regular b.g x
  hem : Hem e false b.s
  west : Set.EqOn b.g b.τ.I {x | sp x ∈ Ha.ki}
  step : ∀ x ∈ b.closedInside, PDE.PastStep b.τ.I b.closedInside x
  right : b.τ.setup.RightI ⊤ b.P
  high : ContDiff ℝ e.θ.display b.g
  u_sm (x) : x ∈ b.heart → Sm b.τ.u.uncurry x
  matched : b.sheet.Matched b.g b.P b.shell.src b.shell.sink b.τ.rates
    (fun t => (b.τ.slots t).frame)
  ready : Frame.Ready b.P b.g b.τ.rates (fun t => (b.τ.slots t).frame)
  red (t) : (b.shell.red t).1 = (b.τ.slots t).frame.X 0

namespace Hut

variable {b : Scope e n} (h : b.Hut)
include h

lemma valid : e.θ.Valid := h.header.farm.turf

lemma warm {x} (hx : x ∈ b.heart) : x ∈ b.warm :=
  ⟨hx.2, h.radius hx.1, h.sm _ hx, h.u_sm _ hx⟩

lemma warm_reg {x} (hx : x ∈ b.warm) : Regular b.g x := h.regular hx.2.1

lemma align :
    Frame.Aligned b.P b.g b.τ.rates (fun t => (b.τ.slots t).frame) :=
  h.ready.toAligned

lemma pos : 0 < b.P := h.align.pos

lemma periodic_g : Function.Periodic b.g (tx b.P 0) := h.align.periodic_g

lemma rates_valid : b.τ.rates.Valid e.θ.a := h.align.valid

lemma slot_ok (t) : (b.τ.slots t).frame.OK := (h.align.good t).ok

end Hut

end Scope

class HutAPI [Cal.SiteCore] [Tracks] [Stage] : Prop where
  hut {e n} {b : Scope e n} : b.OK → b.Hut

namespace Scope.OK

export HutAPI (hut)
end Scope.OK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port
