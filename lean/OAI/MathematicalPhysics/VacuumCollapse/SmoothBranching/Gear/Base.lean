module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabTurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Graph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Slot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Geometric hypotheses for stabilization

Cross-reference: Ha1 (trapped frequencies), Hc2/I specifications, Hb3,5
(bridges, DAG) and He (renewal, including detuning).

* `Zephyr`: mild-frequency chamber with spacelike rims, either time sense.
  Used e.g. for transport bounds of the auxiliary equations in Ha3.
* `Warm`: reference geometry in I sufficient for *renewal*, at an undetuned
  profile. This includes red dynamics and DAG geometry.
* `Weather`: geometric inputs when applying renewal, including admissibility
  of the actual detuning. No allocator, equations, gauge settings, or symbolic
  hypotheses here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear

set_option autoImplicit false

@[expose] public section

noncomputable section

open Bichar Code Set Filter Ultra
open scoped Topology Matrix Matrix.Norms.Elementwise

/-- Closed annular domain of the principal coefficient. -/
def shell (a b : ℝ) : Set (V 3) := {x | rad x ∈ Icc a b}

def disk : Set (V 3) := {x | rad x ≤ 0.133}

/-- One-way face at radius `r`. -/
def Face (g : Met) (r : ℝ) : Prop :=
  (∀ x, rad (sp x) = r → (Cone.ofSlice (g x)).temporal
    (grad (fun y => rad (sp y)) x)) ∨
  (∀ x, rad (sp x) = r → (Cone.ofSlice (g x)).temporal
    (-grad (fun y => rad (sp y)) x))

/-- Frequency bound on closed-contained rays. -/
def Mild (K : Set (V 3)) (g : Met) (ν : ℝ) : Prop :=
  ∃ C : ℝ, ∀ s t e, Through g (sp ⁻¹' K) s e t →
    rad (ray g s e t).2 ≤ C * Real.exp (ν * |t-s|) * rad e.2

/-- Periodic chamber geometry with mild frequency bound. -/
structure Zephyr (P ν : ℝ) (g : Met) (K : Set (V 3)) : Prop where
  one : 1 ≤ P
  shape : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b < 1/2 ∧ K = shell a b ∧
    (a ≠ 0 → Face g a) ∧ Face g b
  period : Function.Periodic g (tx P 0)
  reg : ∀ z, sp z ∈ K → Regular g z
  mild : Mild K g ν

/-- Bridge detuning settings. -/
@[ext]
structure Rack where
  nodes : Finset Node
  slot : Node → Hb.Setting
  deriving Inhabited

namespace Rack

variable (r : Rack)

def cell (g : Met) (n : Node) : Hb.Cell := (r.slot n).cell g
def bridge (g : Met) (n : Node) : Phase := (r.cell g n).dir 0
def detune (g : Met) (n : Node) : ℝ := (r.cell g n).chart.d
def paths (g : Met) : Set (ℝ → V 3) :=
  (fun n t => (ray g 0 (r.bridge g n) t).1) '' (r.nodes : Set Node)

def keep : Set (V 4) := ⋃ n ∈ r.nodes, (r.slot n).keep

/-- Allowed detuning size at damping frequency `k`; if `k=0`, detuning disabled. -/
def Admit (θ : Turf) (P k : ℝ) (g : Met) : Prop :=
  ∃ D ≥ (0:ℝ), D * Real.log (max k 2) ≤ θ.Λ * P / 10^6 ∧ (k = 0 → D = 0) ∧
    ∀ n ∈ r.nodes, |r.detune g n| ≤ D^2

end Rack

/-- Predicate of correct geometry and rack at an exact reference.
`κ` is the contact rate (log multiplier divided by period) at the red
source; `src` gives that unit source direction at time zero. -/
class Climate where
  Warm : (θ : Turf) → (P κ : ℝ) → (src : Phase) → (g : Met) → Rack → Prop

export Climate (Warm)

/-- Actual geometry for renewal, at a varying detuning frequency. -/
structure Weather [Climate] (θ : Turf) (P κ : ℝ) (src : Phase) (g : Met)
    (r : Rack) (k : Hy ℝ) (g' : Hy Met) : Prop where
  warm : Warm θ P κ src g r
  tends : ∀ z ∈ r.keep, TendsCAt 200000 uf (@g') g z
  regular : ∀ z ∈ r.keep, ∀ᶠ y in uf ×ˢ 𝓝 z, Regular (@g' y.1) y.2
  admit : Ev (r.Admit θ P k g')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear
