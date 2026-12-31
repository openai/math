module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Ex
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep.Outbound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.CrossAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Scan

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Scanning an eligible chord with crossing packets

Any number of copies. They may all differ from the prescribed chord:
the construction only needs clearance and agreement of readings to
infinitesimal error. Stencil fixed once, before any zoom.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter
open SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Cyl SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open Stabilization.Branching.Cal SmoothBranching.Stab.Pigment Stabilization.Beam Stabilization.Branching.Cal.Beam
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

/-!
## A standard bench in high-frequency zoom

The physical metric and expanding background are fixed at level 2;
in particular the period is macro and we can use all finite-order
estimates. No control of how the macro constants depend on the bench
is required.
-/

def avoid (a : Shell) : Set (V 4) := ofI '' {z | a.sheet.gap z ≤ 0}

structure Bench [SiteCore] [Zoom] (φ : Hy Farm) (a : Hy Shell)
    (B : Hy BackgroundE) (u : Hy U) : Prop where
  farm : Std 2 φ
  shell : Std 2 a
  background : Std 2 B
  cell : Std 2 u
  rate : Ev (φ.θ.S = S)
  vacuum : Ev (Render.grav a.g = 0)
  cd (k : ℕ) : Ev (IsCd k a.g)
  matched : Ev (Ex.Matched φ a u)
  body : Ev (u.uncurry = B.u)
  point : Ev (∀ x ∈ Sweep.hall, B.Point x)
  compact : Ev (∃ K, Reduced.RayCompact K ∧ ∀ x ∈ Sweep.hall, B.data x ∈ K)
  mild : Mild a.P u
  params : Mild a.P (Ground.curry B.p)
  energies : Ev (ContDiff ℝ 1 B.energies)

/-! ## Conclusion -/

structure Input [SiteCore] [Zoom] {d : ℕ}
    (φ : Hy Farm) (a : Hy Shell) (B : Hy BackgroundE)
    (u : Hy U) (v w : Hy (Fin d → U)) : Prop
    extends Bench φ a B u where
  lin : Std 2 v
  dual : Std 2 w
  lin_cont : Ev (∀ j, Continuous (v j).uncurry)
  dual_cont : Ev (∀ j, Continuous (w j).uncurry)
  dual_period : Ev (∀ j, Function.Periodic (w j) a.P)

class API [SiteCore] : Prop where
  scan : ∃ s : Stencil, ∀ [Zoom] [Early] {d : ℕ} (m : ℕ) (quad : Bool)
    {φ : Hy Farm} {a : Hy Shell} {B : Hy BackgroundE}
    {u : Hy U} {v w : Hy (Fin d → U)} {h : Hy Chord},
    Input φ a B u v w → Std 2 h → Ev (Ex.Eligible φ a u s h) →
      ∃ c : Hy (Cross.Choir m), ∃ k : Hy (McRepair.BeamList m Fabric),
        Cross.Sounding B a.P c ∧
        Sweep.Outbound a.p a.P a.g B (avoid a) c.stage c.k c.φ c.w k ∧
        Slots.Echo B c v w (Ex.Y u v h) (Ex.Z u w h) quad

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Scan
