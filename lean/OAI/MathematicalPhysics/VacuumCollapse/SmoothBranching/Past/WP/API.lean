module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Interior evolution of past developments: interface

Given the following inputs:
* a standard reference solution on the half-space, with conormal estimates
  on the interior,
* a converging family of vacuum Cauchy data,
* given solutions on the exterior (outflow seam) with collar estimates;

we solve the vacuum equations globally on the half-space while preserving the
exterior and obtaining interior decay. All data here are in the half-space
coordinates (*after* marking change), with second form oriented towards
positive time coordinate (*physical past*).

Analog of the continuation step in CLK W6–7.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.WP

set_option autoImplicit false
noncomputable section

open Filter Topology Ultra LR
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

abbrev MetricFn := V 4 → Mat 4 4

def α (p : V 4) : ℝ := t p - rad (sp p) - 2

structure VacuumAt (k : ℕ∞ω) (g : MetricFn) (p : V 4) : Prop where
  cd : ContDiffAt ℝ k g p
  sliced : ∀ᶠ q in 𝓝 p, Sliced (g q)
  ricci : ∀ᶠ q in 𝓝 p, Coord.ricci g q = 0

/-- Gauge estimates including a spare derivative (to freeze the gauge). -/
structure Gauge (g : Hy MetricFn) (p : Hy (V 4)) : Prop where
  gauge : J 61 ((t p) ^ (-1.25 : ℝ)) (H g) p
  gradGauge : J 60 ((t p) ^ (-2 : ℝ) * (Q p) ^ (-0.2 : ℝ)) (grad (H g)) p

structure Ref (T : ℝ) (g : MetricFn) : Prop where
  vacuum (p : V 4) : T ≤ t p → VacuumAt 100 g p
  decay {p : Hy (V 4)} :
    Near atTop (t p) → Ev (-1 ≤ α p) → Gauge g p ∧ InitialBounds g p

structure Ext (T : ℝ) (d : Data) (e : MetricFn) : Prop where
  vacuum (p : V 4) : T ≤ t p → α p ≤ 1 → VacuumAt 100 e p
  data (x : V 3) : α (tx T x) ≤ 1 → Coord.sliceData e T x = d x
  seam (p : V 4) : T ≤ t p → α p = 0 → (Cone.ofSlice (e p)).mono (grad α p)

structure Input (T : ℝ) (g : MetricFn) (d : Hy Data) (e : Hy MetricFn) : Prop where
  time : 20 ≤ T
  ref : Ref T g
  cauchy : Ev (ContDiff ℝ 100 d ∧ ∀ x, d.VacAt x)
  tendsData (x : V 3) : TendsCAt 100 ultra (@d) (Coord.sliceData g T) x
  exterior : Ev (Ext T d e)
  tendsExt {p : Hy (V 4)} {p₀ : V 4} :
    Near (𝓝 p₀) p → Ev (T ≤ t p ∧ α p ≤ 1) → Near (𝓝 0) (jnorm 100 (e - g) p)
  collar {p : Hy (V 4)} :
    Near atTop (t p) → Ev (|α p| ≤ 1) → Gauge e p ∧ CollarBounds e p

structure Global (T : ℝ) (d : Data) (e g : MetricFn) : Prop where
  vacuum (p : V 4) : T ≤ t p → VacuumAt 63 g p
  data : Coord.sliceData g T = d
  agree (p : V 4) : T ≤ t p → α p ≤ 0 → g =ᶠ[𝓝 p] e

structure Output (T : ℝ) (d : Hy Data) (e g : Hy MetricFn) : Prop where
  globalSol : Ev (Global T d e g)
  decay {p : Hy (V 4)} :
    Near atTop (t p) → Ev (-1 ≤ α p) → Decay g p

class API : Prop where
  solve {T : ℝ} {g₀ : MetricFn} {d : Hy Data} {e : Hy MetricFn} :
    Input T g₀ d e → ∃ g : Hy MetricFn, Output T d e g

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.WP
