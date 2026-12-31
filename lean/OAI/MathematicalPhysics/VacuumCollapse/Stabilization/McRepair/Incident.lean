module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Clip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Spaces
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair

open Stabilization

/-!
# Incident fields for Mc repair

These are variations in the chamber wave field and in the global physical metric.
We ask for exact compatibility by linearization of reduced decoding on a collar,
where incident packets for different legs are disjoint. In this collar and further
outside we ask for tiny residual of the linearized physical vacuum equations; in
the collar we also ask for tiny residual of the linearized constraint equation.
Both tests are common-scale ("tiny" = smaller than every power at zoom).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Cyl SmoothBranching.Render Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra SmoothBranching.Rig SmoothBranching.Rig.Zoom
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- Part of physical space strictly outside a given chamber radius. -/
def outside (r : ℝ) : Set (V 4) :=
  {x | x ≠ 0 ∧ (x ∈ domD → radF (sp (toF x)) < r)}

abbrev BeamList (m : ℕ) (E : Type*) := Fin 4 → Fin m → E
abbrev Phys (p k : ℕ) : Gauge Tensor := loopsG p (cdGauge k)

local notation "U" => Ground (Ten ℝ)

variable {m : ℕ} [Zoom]

/-- Compatible incident data for repair. -/
structure Launches (p γ : Hy ℕ) (g : Hy Tensor) (s : Hy Scene) (u : Hy U)
    (w : Hy (BeamList m U)) (h : Hy (BeamList m Tensor)) : Prop where
  disjoint_c {i i' : Fin 4} (hne : i ≠ i') (j j' : Fin m) :
    Ev (∀ y : V 4, torRadF (sp y) < 0.131 →
      (w i j).uncurry =ᶠ[𝓝 y] 0 ∨ (w i' j').uncurry =ᶠ[𝓝 y] 0)
  constraint (i j) (k : ℕ) (y : Hy (V 4)) :
    Ev (torRadF (sp y) ∈ Ioo 0.1275 0.131) →
      jnorm k ((clip γ).dlocalC s u (w i j)).uncurry y ≺₀[poly] 1
  matching (i j) :
    Ev (∀ y : V 4, radF (sp y) ∈ Ioo 0.1275 0.128 →
      dmet u (w i j) y = geP (h i j) y)
  bound (i j) (k : ℕ) : h i j ≲g[poly, Phys p k] 1
  disjoint_h {i i' : Fin 4} (hne : i ≠ i') (j j' : Fin m) :
    Ev (∀ x ∈ outside 0.128, h i j =ᶠ[𝓝 x] 0 ∨ h i' j' =ᶠ[𝓝 x] 0)
  gravity (i j) (k : ℕ) (x : Hy (V 4)) :
    Ev (x ∈ outside 0.128) → cnorm k (gravLin g (h i j)) x ≺₀[poly] 1

/-- Smallness of singleton wave residual in the working chamber. -/
def Quiet (γ : Hy ℕ) (s : Hy Scene) (u : Hy U) (w : Hy (BeamList m U)) : Prop :=
  ∀ (i j) (k : ℕ) (y : Hy (V 4)), Ev (0.1275 < torRadF (sp y)) →
    jnorm k ((clip γ).deval s u (w i j)).uncurry y ≺₀[poly] 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair
