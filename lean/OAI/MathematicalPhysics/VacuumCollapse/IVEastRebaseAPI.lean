module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.IVEastRebase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastBase
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Rebasing

Smoothness with derivative loss, and closeness estimates. Also
preservation of stability if rebasing doesn't change the
gauge on the chamber. Similarly for changing the extension of the field
off the shrinking chamber.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Topology ContDiff ENat Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

open Stabilization

namespace SmoothBranching.Ha

class RebaseAPI : Prop where
  smooth_local {k γ : ℕ} {a P : ℝ} {s : Setup} {u : U}
      (hk : 1 ≤ k) (hs : Shape (k+1 : ℕ∞) (s.plain a))
      (hp : s.Periodic P) (hr : Ready γ univ u)
      (hu : (Cyclic P (k+2)).mem u) (n : ℕ) :
    (Cyclic P (k+2)).SmoothNear (Cyclic P k) n
      (fun v => (s.recenter a v).localS) u
  smooth_wires {k γ : ℕ} {a P : ℝ} {s : Setup} {u : U}
      (hk : 1 ≤ k) (hs : Shape (k+1 : ℕ∞) (s.plain a))
      (hp : s.Periodic P) (hr : Ready γ univ u)
      (hu : (Cyclic P (k+2)).mem u) (n : ℕ) :
    (Cyclic P (k+2)).SmoothNear (Setup.iso k) n
      (fun v => (s.recenter a v).wires) u

  rebase_close {θ γ P k s u} (h : East.Base θ γ P (k+1) s u)
      {s' : Hy Setup} {u' : Hy U}
      (hc : East.Close P (k+1) s u s' u') :
    East.Close P k (s.rebase u) u (s'.rebase u') u'

  rebase {θ γ P k s u} (h : East.Stable θ γ P (k+1) s u)
      (low : 600000 ≤ k)
      (hc : ∀ t, ∀ x ∈ East.core, (s.expand 0).C u t x = 0) :
    East.Stable θ γ P k (s.rebase u) u

  recenter_close {θ γ P k s u} (h : West.Base θ γ P (k+1) s u)
      (hr : Ready γ univ u)
      {s' : Hy Setup} {u' : Hy U}
      (hc : West.Close P (k+1) s u s' u') :
    West.Close P k (s.recenter (-1) u) u (s'.recenter (-1) u') u'

  recenter {θ γ P k s u} (h : West.Stable θ γ P (k+1) s u)
      (hr : Ready γ univ u)
      (low : 600000 ≤ k)
      (hc : ∀ t, ∀ x ∈ West.core, s.shrink.C u t x = 0) :
    West.Stable θ γ P k (s.recenter (-1) u) u

  change_extension {θ γ P k s u} (h : West.Stable θ γ P k s u)
      {v : U} (hv : Profile k v) (hp : Function.Periodic v P)
      (he : ∀ t, ∀ x ∈ West.core, u t x = v t x) :
    West.Stable θ γ P k s v ∧
      ∀ t, ∀ x ∈ West.core, s.shrink.C u t x = s.shrink.C v t x

  dF {θ γ P k s u} (h : West.Stable θ γ P k s u)
      {s' v} (h' : West.Stable θ γ P k s' v)
      (hc : ∃ b, s' = {s with localS := b})
      (he : ∀ t, ∀ x ∈ West.core, u t x = v t x)
      (hs : ∀ t, ∀ x ∈ West.core, s.localS t x = s'.localS t x)
      (w t x) (hx : x ∈ West.core) :
    s.shrink.dF u w t x = s'.shrink.dF v w t x

end SmoothBranching.Ha

namespace Stabilization.East.Base

export SmoothBranching.Ha.RebaseAPI (rebase_close)
end Stabilization.East.Base

namespace Stabilization.East.Stable

export SmoothBranching.Ha.RebaseAPI (rebase)
end Stabilization.East.Stable

namespace Stabilization.West.Base

export SmoothBranching.Ha.RebaseAPI (recenter_close)
end Stabilization.West.Base

namespace Stabilization.West.Stable

export SmoothBranching.Ha.RebaseAPI (recenter change_extension dF)
end Stabilization.West.Stable

end
end

end OAI.MathematicalPhysics.VacuumCollapse
