module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNSeatDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBicharCut

/-!
# Hinges

The hinges (Na1.1) are sections at the bridges in the cavity. Each hinge
includes a specific frame: in the coordinates given by this frame we will
program a lens in the weak step, using the hinge inequalities.

* `Vertex.cut`: spacelike cut coordinates attached to a vertex; these
  agree with the impulse coordinates when the hinge ray has axial direction.
* `Aligned`: valid vertex for a particular ray.
* `Hinge`: hinge conditions for a bridge (given by its state at time zero).
  The Hessian inequalities are expressed directly in this cut. There is
  **no** need to adapt coordinates to a center curve, to make the mixed
  block nonsymmetric, or to have a particular determinant sign (we use
  pinching, not an ellipticity condition).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Bichar Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
sb_fix_matrix

structure Aligned (g : Met) (e : Phase) (v : Vertex) : Prop where
  seat : Seat g v
  scale : v.L = 1
  pos : sp v.x = e.1
  aim : ∃ μ : ℝ, 0 < μ ∧ e.2 = μ • sp (v.k axis)

namespace Vertex

/-- Linear spatial coordinates: axial null coordinate, transverse coordinates. -/
def sectionMap (v : Vertex) : V 3 →L[ℝ] Cut.Pos :=
  (txCLE 2).symm.toContinuousLinearMap.comp (matCL 3 3 v.axialMat)

def fromSection (v : Vertex) : Cut.Pos →L[ℝ] V 3 :=
  (matCL 3 3 v.axialMat⁻¹).comp (txCLE 2).toContinuousLinearMap

def cut (v : Vertex) : Cut where
  coord z := v.sectionMap (z - sp v.x)
  space z := v.fromSection z + sp v.x

theorem d_cut_coord (v : Vertex) (z : V 3) : fderiv ℝ v.cut.coord z = v.sectionMap :=
  (v.sectionMap.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const _)).fderiv

theorem d_cut_space (v : Vertex) (z : Cut.Pos) : fderiv ℝ v.cut.space z = v.fromSection :=
  (v.fromSection.hasFDerivAt.add_const _).fderiv

theorem cd_cut_coord (v : Vertex) {n : ℕ∞ω} : ContDiff ℝ n v.cut.coord :=
  v.sectionMap.contDiff.comp (contDiff_id.sub contDiff_const)

theorem cd_cut_space (v : Vertex) {n : ℕ∞ω} : ContDiff ℝ n v.cut.space :=
  v.fromSection.contDiff.add contDiff_const

/-- Return from the vertex section to the echo of that section. -/
def bounce (v : Vertex) (P : ℝ) (g : Met) : Hb.Phase → Hb.Phase :=
  Cut.flight g (v.x 0) (v.x 0 + P) v.cut v.cut

end Vertex

namespace Hinge

open Hb hiding Phase
open scoped RealInnerProductSpace

/-- The period-leg Hessian space. -/
abbrev Form := Ends →L[ℝ] Ends →L[ℝ] ℝ

/-- Using Euclidean norms on transverse vectors. -/
def plane : Side ≃L[ℝ] V 2 :=
  PiLp.continuousLinearEquiv 2 ℝ _

/-- Vary initial transverse position (in the contact plane). -/
def src (η : V 2) : Side →L[ℝ] Ends :=
  let s := plane.toContinuousLinearMap
  (((dotProductB η).comp s).prod s).prod 0

def dst : Side →L[ℝ] Ends :=
  ContinuousLinearMap.prod 0 plane.toContinuousLinearMap

/-- `⟪x,block H a b y⟫ = H (b y) (a x)`. -/
def block (H : Form) (a b : Side →L[ℝ] Ends) : Block :=
  InnerProductSpace.continuousLinearMapOfBilin (H.flip.comp a |>.flip.comp b)

def A (η : V 2) (H : Form) : Block := block H (src η) (src η)
def B (η : V 2) (H : Form) : Block := block H (src η) dst
def C (H : Form) : Block := block H dst dst
def D (η : V 2) (H : Form) : Block := A η H + C H

def form (L : Ends → ℝ) (q : Ends) : Form := fderiv ℝ (fderiv ℝ L) q

structure Strong (Λ P : ℝ) (H : Form) : Prop where
  diag : ∀ x : Side, ‖x‖ = 1 → 2 < ⟪x, D 0 H x⟫
  tiny : ‖B 0 H‖ < Real.exp (-3 * Λ * P - 10)
  axial : H along along < -10 * ‖D 0 H‖

end Hinge

/-- A hinge at the bridge of `e`, at positive exponent scale `Λ` and
chamber period `P`. We use this on periodic metrics with `e` returning
to itself with full momentum; those hypotheses are given separately. -/
structure Hinge (Λ P : ℝ) (g : Met) (e : Phase) (v : Vertex) : Prop where
  inside : v.x 0 ∈ Ioo 0 P
  aligned : Aligned g (ray g 0 e (v.x 0)) v
  leg : ∃ L, Hb.LegAt (v.bounce P g) L 0 ∧
    Hb.launch L 0 = 0 ∧ Hinge.Strong Λ P (Hinge.form L 0)

class SectionAPI : Prop where
  /-- Global cut at a valid vertex. -/
  global_cut {g v} : Seat g v → v.cut.Global
  valid {g e v} : Aligned g e v → v.cut.Valid e
  center {g e v} : Aligned g e v → v.cut.chart e = 0

export SectionAPI (global_cut)
namespace Aligned
export SectionAPI (valid center)
end Aligned

class SlideAPI : Prop where
  slide {Λ P g e v} (h : Hinge Λ P g e v)
      (per : Function.Periodic g (tx P 0))
      (reg : Through g {z | ContDiffAt ℝ 4 g z} 0 e P)
      (fix : ray g 0 e P = e) :
    ∃ w : ℝ → Vertex, ContinuousAt w (v.x 0) ∧ w (v.x 0) = v ∧
      ∀ᶠ τ in 𝓝 (v.x 0), (w τ).x 0 = τ ∧ Hinge Λ P g e (w τ)

namespace Hinge
export SlideAPI (slide)
end Hinge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
