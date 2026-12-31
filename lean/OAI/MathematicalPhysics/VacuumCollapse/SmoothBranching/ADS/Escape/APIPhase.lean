module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSense
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Core frequency correction

Compare ADS `yescape` on eikonals near the core. This contract takes
a close-to-Minkowski metric on a small coordinate box, assuming also:

* small Ricci curvature;
* control on tubes;
* a frequency ceiling `Λ`, here formulated using a very smooth
  approximant to the first derivatives.

It delivers a corrected spatial momentum approximately conserved
along the actual null bicharacteristic flow. Its transport error is
controlled again on tubes.

All tubes are parallel-time slices along an arbitrary 1-Lipschitz
path. We measure this speed by Euclidean radius, as distinct from
box sizes measured in max norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open RM Ultra Years MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Request] [Design]

namespace FL

def box : Set (V 4) := {y | ‖y‖ ≤ 0.00002}
def inner : Set (V 4) := {y | ‖y‖ ≤ 0.00001}

/-- Spatial path for tube measurements. -/
def Walk (P : ℝ → V 3) : Prop :=
  ∀ t s, rad (P t - P s) ≤ |t - s|

/-- Measuring the maximum over each slice in L² of time. -/
def Peaks (S : Set (V 4)) (cost : V 4 → ℝ) (c : ℝ) : Prop :=
  ∃ b : ℝ → ℝ, MemLp b 2 volume ∧ lpNorm b 2 volume ≤ c ∧
    ∀ y ∈ S, cost y ≤ b (y 0)

abbrev Gradient := Fin 4 → Mat 4 4

def grad (g : V 4 → Mat 4 4) (y : V 4) : Gradient :=
  fun i => pd i g y

def slice (S : Set (V 4)) (t : ℝ) : Set (V 3) :=
  {x | vecT t x ∈ S}

/-- RMS on spatial cells, intersected with the tube but normalized by cell scale. -/
def rms (S : Set (V 4)) (dg : V 4 → Gradient) (k : ℝ) (y : V 4) : ℝ :=
  k ^ (1.5 : ℝ) * lpNorm (fun x => dg (vecT (y 0) x)) 2
    (volume.restrict (slice S (y 0) ∩ Metric.closedBall (space y) k⁻¹))

/-- Drift of a corrected momentum. -/
def drift (g : V 4 → Mat 4 4) (s : Sense) (B : V 4 × V 3 → V 3)
    (y : V 4) (ξ : V 3) : V 3 :=
  fderiv ℝ B (y, ξ)
    (rootRay (g y) s ξ, fun i => -pd i.succ (fun z => s.val * hroot (g z) s ξ) y)

section Internal
variable [Moment]

def tolerance : ℝ := N ^ (-1000 * kap)
def error : ℝ := N ^ (-50 * kap)

def tube (P : ℝ → V 3) : Set (V 4) :=
  {y ∈ box | ‖space y - P (y 0)‖ ≤ N ^ (-0.01 : ℝ)}

def tunnel (P : ℝ → V 3) : Set (V 4) :=
  {y ∈ inner | ‖space y - P (y 0)‖ ≤ N ^ (-0.02 : ℝ)}

/-- Bounds along one path. -/
structure TubeControl (Λ : ℝ) (g : V 4 → Mat 4 4) (P : ℝ → V 3) : Prop where
  val : Peaks (tube P) (fun y => ‖g y - ESU.eta‖) (tolerance / √Λ)
  first : Peaks (tube P) (fun y => ‖grad g y‖) (tolerance * √Λ)
  area (t : ℝ) :
    lpNorm (fun x => grad g (vecT t x)) 2 (volume.restrict (slice (tube P) t)) ≤ tolerance / √Λ
  cells (k : ℝ) (lo : N ^ (0.25 : ℝ) ≤ k) (hi : k ≤ Λ) :
    Peaks (tube P) (rms (tube P) (grad g) k) (tolerance * √k)

/-- Internal input bounds on the metric. -/
structure Input (Λ : ℝ) (g : V 4 → Mat 4 4) : Prop where
  smooth (y) : y ∈ box → ContDiffAt ℝ ∞ g y
  symm (y) : y ∈ box → (g y)ᵀ = g y
  small (y) : y ∈ box → ‖g y - ESU.eta‖ ≤ tolerance
  ricci (y) : y ∈ box → ‖Coord.ricci g y‖ ≤ tolerance
  tube (P) : Walk P → TubeControl Λ g P

/-- Internal output bounds on the corrected spatial momentum. -/
structure Output (g : V 4 → Mat 4 4) (s : Sense) (B : V 4 × V 3 → V 3) : Prop where
  smooth (y) : y ∈ inner → ∀ ξ : V 3, ξ ≠ 0 → ContDiffAt ℝ ∞ B (y, ξ)
  scaling (y) : y ∈ inner → ∀ ξ : V 3, ξ ≠ 0 →
    ∀ r : ℝ, 0 < r → B (y, r • ξ) = r • B (y, ξ)
  close (y) : y ∈ inner → ∀ ξ : V 3, ξ ≠ 0 →
    ‖B (y, ξ) - ξ‖ ≤ error * ‖ξ‖
  fee (P) : Walk P →
    ∃ b : ℝ → ℝ, Integrable b volume ∧ (∫ t, |b t|) ≤ error ∧
      ∀ᵐ t : ℝ, ∀ y ∈ tunnel P, y 0 = t →
        ∀ ξ : V 3, ξ ≠ 0 → ‖drift g s B y ξ‖ ≤ b t * ‖ξ‖

end Internal

variable [Scene]

structure Clip (Λ : Hy ℝ) (g : Hy (V 4 → Mat 4 4)) (c : Hy (V 4 → Gradient)) : Prop where
  smooth : Ev (∀ y ∈ box, ContDiffAt ℝ ∞ c y)
  close : Ev (∀ y ∈ box, ‖grad g y - c y‖ ≤ tolerance)
  jet (j : ℕ) : Ev (∀ y ∈ box,
    ‖iteratedFDeriv ℝ j c y‖ ≤ m ^ (-1000000 : ℝ) * (Λ * N ^ kap) ^ j)

/-- Input assumptions on the box. -/
structure Licensed (Λ : Hy ℝ) (g : Hy (V 4 → Mat 4 4)) : Prop where
  lower : Ev (N ^ (0.9 : ℝ) ≤ Λ)
  upper : Λ ≲[coarse] 1
  input : Ev (Input Λ g)
  clipped : ∃ c : Hy (V 4 → Gradient), Clip Λ g c

/-- Estimates on the correction. -/
structure Corrected (g : Hy (V 4 → Mat 4 4)) (s : Sense) (B : Hy (V 4 × V 3 → V 3)) :
    Prop where
  output : Ev (Output g s B)
  jet (y : Hy (V 4)) (hy : Ev (y ∈ inner))
      (ξ : Hy (V 3)) (hξ : ‖ξ‖ ≐ 1) (j : ℕ) :
    ‖iteratedFDeriv ℝ j B (y, ξ)‖ ≲[coarse] 1

abbrev Factory := ℝ → (V 4 → Mat 4 4) → Sense → V 4 × V 3 → V 3

end FL

/-- Corrected momenta can be chosen as an internal function of the data. -/
class PhaseAPI [Scene] : Prop where
  build : ∃ maker : Hy FL.Factory,
    ∀ (Λ : Hy ℝ) (g : Hy (V 4 → Mat 4 4)), FL.Licensed Λ g →
    ∀ s : Sense, FL.Corrected g s (maker Λ g s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape
