module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastStation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish

open Stabilization

/-!
# Persistence, agreement on collar, and isometry invariant
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching
open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Regauge
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.Ground Stabilization.Branching.Ground

abbrev Asymmetric (u : Ground (Ten ℝ)) :=
  Coord.NoKilling (physical u) {z | 0.130 < radF (sp z)}

class API : Prop where
  persist {θ γ P k s u} (hu : East.Base θ γ P k s u) (hn : Asymmetric u) :
    ∃ δ > (0 : ℝ), ∀ {k' s' v}, East.Base θ γ P k' s' v → Iso 4 univ (v - u) δ →
      Asymmetric v

  collar {θ γ P k k' s u v} (hu : East.Base θ γ P k s u) (hv : East.Base θ γ P k' s v)
      (safe : ∀ t, East.shop.Safe t (v t - u t))
      (eq : (s.expand 0).F v = (s.expand 0).F u)
      (t x) (hx : radF x ∈ Icc 0.123 0.133) :
    v t x = u t x

  abs_det {θ γ P k β s u v} {d : ℕ} {R : East.Reader d}
      (hu : East.Frame θ γ P k s u β R) (hv : East.Frame θ γ P k s v β R)
      (huc : (s.expand 0).C u = 0) (hvc : (s.expand 0).C v = 0)
      (huw : ∀ z, sp z ∈ East.core → weft .e u z = 0)
      (hvw : ∀ z, sp z ∈ East.core → weft .e v z = 0)
      (hn : Asymmetric u)
      (iso : IsoChamber.Isometric (rflip 0.130) (physical u) (physical v)) :
    |((East.ret γ P β s u).action R).det| = |((East.ret γ P β s v).action R).det|

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish
