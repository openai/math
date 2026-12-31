module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Scatter
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.SweepStage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair.Incident
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Incident data in the exterior

In addition to packets on the periodic chamber, we supply here the
corresponding physical probes on the full punctured space, for use
in realizing perturbations of exact vacuum metrics.

The chamber probes `w` are the singles at the base solution (not at a
shifted background); `h` are the physical probes. `k` are polarization
targets, `φ` the local complex phases of the beams used.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter
open SmoothBranching.Cyl SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Beam
open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open Stabilization.Branching.Rig.Probe Stabilization.Branching.Rig.Probe.Gaussian
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "P4" => V 4

section
open SmoothBranching.Render
open Stabilization.McRepair (BeamList Phys outside)

variable {m : ℕ} [Zoom]

structure Outbound (p : Hy ℕ) (P : Hy ℝ) (g : Hy Tensor) (B : Hy BackgroundE)
    (avoid : Hy (Set P4)) (s : Hy (Stage m)) (k : Hy (BeamList m (Ten ℂ)))
    (φ : Hy (BeamList m (P4 → ℂ))) (w : Hy (BeamList m (Ground G)))
    (h : Hy (BeamList m Tensor)) : Prop where
  active : Active B P s
  prepared (i j) : Prepared B P s i j (k i j) (φ i j) (w i j)
  matching (i j) : Ev (∀ y : P4, radF (sp y) ∈ Ioo 0.1275 0.128 →
    dmet (fun t z => B.u (tx t z)) (w i j) y = geP (h i j) y)
  bound (i j) (n : ℕ) : h i j ≲g[poly, Phys p n] 1
  disjoint_h {i i' : Fin 4} (hne : i ≠ i') (j j' : Fin m) :
    Ev (∀ x ∈ outside 0.128, h i j =ᶠ[𝓝 x] 0 ∨ h i' j' =ᶠ[𝓝 x] 0)
  gravity (i j) (n : ℕ) (x : Hy P4) :
    Ev (x ∈ outside 0.128) → cnorm n (gravLin g (h i j)) x ≺₀[poly] 1
  vanish : Ev (∀ i j, ∀ x ∈ avoid, h i j =ᶠ[𝓝 x] 0)

/-- Packets can be prepared with any admissible polarization targets. -/
structure Usable (p : Hy ℕ) (P : Hy ℝ) (g : Hy Tensor) (B : Hy BackgroundE)
    (avoid : Hy (Set P4)) (s : Hy (Stage m)) : Prop where
  active : Active B P s
  prepare (k : Hy (BeamList m (Ten ℂ))) :
    (∀ i j, Target B (s.lane i j) (k i j)) →
      ∃ φ w h, Outbound p P g B avoid s k φ w h

end

/-!
## Producing a usable packet stage

Geometry interface between the ray layout and the periodic WKB construction.
-/

section
open Stabilization.McRepair (BeamList)
open SmoothBranching.Stab.Pigment

variable {m : ℕ}

structure Plan (m : ℕ) where
  p : ℕ
  g : Fabric
  B : BackgroundE
  avoid : Set P4
  event : Fin m → P4
  lane : BeamList m Lane
  path : BeamList m BeamPath
deriving Inhabited

abbrev Plan.P (a : Plan m) := Cyl.shift a.p

/-- Radial progress of the ray through a fixed entrance collar.
The `pass` can be just barely into the working region of the chamber. -/
structure Progress (l : Lane) (d : BeamPath) (r : ℝ) : Prop where
  hall (t : ℝ) : t ∈ l.interval → 0.1261 ≤ radF (sp (l.z t))
  incoming : ∀ q ∈ d.interval, q ≤ Real.exp l.gate₂ → ∀ x,
    0.127 ≤ radF (sp x) → d.center q ≠ ofF x
  below (t : ℝ) : t ∈ l.interval → t ≤ l.pass →
    radF (sp (l.z t)) ≤ 0.130 + r ^ (0.1 : ℝ)
  above (t : ℝ) : t ∈ l.interval → l.pass ≤ t →
    0.130 + r ^ (0.1 : ℝ) ≤ radF (sp (l.z t))
  event : 0.14 ≤ radF (sp (l.z l.event))

variable [Zoom]

structure Track (p : Hy ℕ) (g : Hy Fabric) (B : Hy BackgroundE) (avoid : Hy (Set P4))
    (l : Hy Lane) (d : Hy BeamPath) : Prop where
  base : Base B l
  physical : Physical d
  chart : Chart B l d
  fabric : Ev (d.g = g)
  progress : Ev (Progress l d r)
  extent : Ev (d.lo = -Real.exp (4 * T) ∧ d.hi = Real.exp (4 * T))
  avoid_subset : Ev (avoid ⊆ Cyl.X)
  misses : Ev (∀ x ∈ avoid, ∀ n : ℤ, dy (n * p) x ∉ d.tube (width r))

structure Layout (a : Hy (Plan m)) : Prop where
  clock : Ev (0 < a.p)
  time : a.P ≐[mac] 1
  echo : Ev (Echo a.p a.g)
  body : Mild a.P (Ground.curry a.B.u)
  params : Mild a.P (Ground.curry a.B.p)
  track (i j) : Track a.p a.g a.B a.avoid (a.lane i j) (a.path i j)
  center : Ev (∀ i j, let l := a.lane i j; l.z l.event = a.event j)
  clear : Scatter.Clear a.p (fun i j => (a.path i j).center)
    (fun j => ofF (a.event j) 0)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep
