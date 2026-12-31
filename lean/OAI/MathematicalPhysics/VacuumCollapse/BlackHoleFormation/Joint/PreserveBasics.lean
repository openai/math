module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission.Mission
public import OAI.MathematicalPhysics.VacuumCollapse.VIPhysicalArrivals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldBase
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Shared notions for preserving a visible future
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix
open Set Filter Topology SmoothBranching.Lor
open scoped ContDiff

open SmoothBranching.Cau.Plus
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

/-- Lipschitz (chart criterion on the compact sphere), with a crease, i.e.,
the set of angles of nondifferentiability is nonempty (VI §JL). -/
def Creased (l : sph 2 → ℝ) : Prop :=
  (∀ x, ∃ C, ∀ᶠ p in 𝓝 (x, x), |l p.1 - l p.2| ≤
    C * ‖(sph 2).chart x p.1 - (sph 2).chart x p.2‖) ∧
  ∃ x, ∀ A, ¬ HasJacAt (sph 2) line l A x

variable {N : Mfd 4}

/-- Local Hölder-½ estimate on derivatives (for use with C¹ metrics). -/
def ThreeHalf (h : Lor N) (x : N) : Prop :=
  ∃ c, IsChart N 3 c ∧ x ∈ c.source ∧ ∃ C, ∀ᶠ p in 𝓝 (c x, c x),
    let m : V 4 → Mat 4 4 := (h.inChart c).mat
    ‖fderiv ℝ m p.1 - fderiv ℝ m p.2‖ ≤ C * √ ‖p.1 - p.2‖

def Generates (g : Lor N) (U E : Set N) (x : N) : Prop :=
  ∃ p : Tangent N, p.base = x ∧ Light g p ∧ Ici 0 ⊆ g.life U p ∧
    MapsTo (g.pos U p) (Ici 0) E

/-- Future affine completeness of horizon generators.
Through each point there is a complete generator; thus for an achronal
horizon every generator segment continues. -/
def Generators (g : Lor N) (U E : Set N) : Prop :=
  ∀ x ∈ E, Generates g U E x

/-- Additional regularity of collar, used right to the face. -/
structure Polished (c : Collar N) : Prop extends c.Sound where
  holder : ∀ x ∈ c.D \ c.P, ThreeHalf c.h x
  chart3 : ∀ x ∈ c.D \ c.P, ∃ e, c.Chart x e ∧ IsChart N 3 e

/-- Refinement for a workspace (allows changing ambient extensions). -/
def Refined (w : World.Workspace) (F : Sky w.N) : Prop :=
  ∃ g h : Lor w.N, EqOn g.cone w.g.cone w.P ∧ EqOn h.cone w.h.cone w.D ∧
    Polished ⟨g, h, F.Ω, w.P, w.D⟩

class GeneratorsAPI : Prop where
  all {X : Mission} (hx : X.Valid) {V : Set X.M} (hv : V ⊆ X.U) (ho : IsOpen V)
    (hp : X.g.PastSet X.U V) (later : V ⊆ X.g.past X.U (X.after ∩ V)) :
    let E := frontier V ∩ X.U
    (∀ x ∈ X.after ∩ E, Generates X.g X.U E x) → Generators X.g X.U E

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint
