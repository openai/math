module

public import OAI.GeometricTopology.SmoothEmbedding.SupportedMotion
public import Mathlib.Analysis.Complex.Basic

namespace OAI

@[expose] public section

/-!
Complex spatial and normal coordinates for the embedded solid torus.
-/
namespace GeometricTopology.TorusEmbedding
open Function Set Metric Filter Topology TopologicalSpace SmoothEmbedding

set_option autoImplicit false
noncomputable section

abbrev ComplexPlanePair := ℂ × ℂ
abbrev closedDisk (r : ℝ) := closedBall (0 : ℂ) r
abbrev radiusCircle (r : ℝ) := sphere (0 : ℂ) r
abbrev openDisk (r : ℝ) := ball (0 : ℂ) r
def unitCircle := radiusCircle 1

/-- Clock hands in a compact intrinsic circle. -/
abbrev UnitCircle := ↥unitCircle
abbrev circleCoord (θ : UnitCircle) := θ.val
@[simp] theorem circleCoord_norm (θ : UnitCircle) : ‖circleCoord θ‖= 1 := mem_sphere_zero_iff_norm.mp θ.prop
instance : CompactSpace UnitCircle := isCompact_iff_compactSpace.mp (isCompact_sphere ..)

abbrev solidTorus (r : ℝ := 1) : Set ComplexPlanePair := unitCircle ×ˢ closedDisk r
abbrev openFiberTorus : Set ComplexPlanePair := unitCircle ×ˢ openDisk 1
abbrev openDiskCylinder : Set ComplexPlanePair := openDisk 1 ×ˢ univ
abbrev torusPoint (x : UnitCircle) (v : ℂ) : ComplexPlanePair := (circleCoord x, v)
abbrev polarPoint (x y : UnitCircle) (r : ℝ) := torusPoint x (r • circleCoord y)

lemma solidTorus_closed (r : ℝ) : IsCompact (solidTorus r) :=
    (isCompact_sphere ..).prod (isCompact_closedBall ..)
@[simp] theorem mem_openDiskCylinder (x : ComplexPlanePair) : x ∈ openDiskCylinder ↔ ‖x.1‖<1 := (and_iff_left (mem_univ x.2)).trans mem_ball_zero_iff
lemma cap_in : openFiberTorus ⊆ solidTorus 1 := prod_mono Subset.rfl ball_subset_closedBall
lemma strap_mono {a b : ℝ} (h : a ≤ b) : solidTorus a ⊆ solidTorus b :=
    prod_mono Subset.rfl (closedBall_subset_closedBall h)
@[simp] lemma cap_test (x : UnitCircle) (v : ℂ) : torusPoint x v ∈ openFiberTorus ↔ ‖v‖<1 := (and_iff_right x.prop).trans mem_ball_zero_iff
@[simp] lemma solidTorus_test (x : UnitCircle) (v : ℂ) (r : ℝ) : torusPoint x v ∈ solidTorus r ↔ ‖v‖ ≤ r := (and_iff_right x.prop).trans mem_closedBall_zero_iff
@[simp] lemma hand_angle (r : ℝ) (x : UnitCircle) : ‖r • circleCoord x‖ = |r| := by rw [norm_smul, Real.norm_eq_abs, circleCoord_norm, mul_one]

@[ext] structure TorusParametrization where
 f : ComplexPlanePair → ComplexPlanePair
 smooth_embedding : RegularEmbedding f (solidTorus 1)

namespace TorusParametrization
instance : CoeFun TorusParametrization (fun _ => ComplexPlanePair → ComplexPlanePair) := ⟨f⟩
def identity : TorusParametrization := ⟨id, RegularEmbedding.id⟩
variable {p q : TorusParametrization} {U : Set ComplexPlanePair} (P : SmoothHomeomorph ComplexPlanePair)

/-- Pushing forward the apparatus. -/
def composeMotion (p : TorusParametrization) : TorusParametrization :=
    ⟨P ∘ p, p.smooth_embedding.compose (P.regularEmbedding univ) (fun _ _ => mem_univ _)⟩

def scale (p : TorusParametrization) (r : ℝ) (h : 0 < r) (l : r ≤ 1) : TorusParametrization where
 f x := p (x.1, r • x.2)
 smooth_embedding := by
   let a : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (R₁:=ℝ) (Units.mk0 r h.ne')
   have A : ∀ x, a x = r • x := fun _ => rfl
   change RegularEmbedding ((p : ComplexPlanePair → ComplexPlanePair) ∘ fun x : ComplexPlanePair => (x.1, r • x.2)) _
   simp_rw [← A]; refine RegularEmbedding.compose ((RegularEmbedding.id (K := unitCircle)).prodMap (RegularEmbedding.equiv (K := closedDisk 1) a)) p.smooth_embedding ?_
   intro x e; refine ⟨e.1,?_⟩; change a x.2 ∈ _; rw [A]; apply mem_closedBall_zero_iff.mpr
   rw [norm_smul_of_nonneg h.le]; exact (mul_le_mul l (mem_closedBall_zero_iff.mp e.2) (by positivity) (by norm_num)).trans_eq (one_mul _)

/-- Inlets. Can read at every strict portion of the foot. The rider identifies how the
open working region sits near those feet in this chart. -/
structure AdmissibleRegion (p : TorusParametrization) (U : Set ComplexPlanePair) : Prop where
 isOpen : IsOpen U
 near_inner (x : ComplexPlanePair) (h : x∈openFiberTorus) : ∀ᶠ y in 𝓝 x, p y∈ U ↔ y∈ openDiskCylinder

lemma AdmissibleRegion.outside_region (k : AdmissibleRegion p U) (x : ComplexPlanePair)
    (h : x ∈ openFiberTorus) : p x ∉ U := by
 rw [show p x ∈ U ↔ x ∈ openDiskCylinder from mem_of_mem_nhds (x := x) (k.near_inner x h)]; have f : ‖x.1‖= 1 := mem_sphere_zero_iff_norm.mp h.1; simp [f]
lemma AdmissibleRegion.shift (k : AdmissibleRegion p U) : AdmissibleRegion (p.composeMotion P)
    (P '' U) := ⟨P.homeomorph.isOpenMap _ k.isOpen, fun x h => (k.near_inner x h).mono (fun _ d => P.homeomorph.injective.mem_set_image.trans d)⟩
end TorusParametrization
end
end GeometricTopology.TorusEmbedding

end

end OAI
