module

public import OAI.GeometricTopology.Schoenflies.Recognition

/-! The complement of an open chart ball carries a radial collar. -/

namespace OAI

@[expose] public section
/-! The exterior of the chart ball carries a collar obtained by radial dilation. -/
namespace GeometricTopology.Schoenflies
open Topology Filter Set Function Metric TopologicalSpace
open scoped ContDiff Manifold
structure EuclideanChart (X : Type*) [TopologicalSpace X] where
 f : E4 → X
 openEmbedding : IsOpenEmbedding f
variable {X : Type*} [TopologicalSpace X]
namespace EuclideanChart
variable (a : EuclideanChart X)
noncomputable section
abbrev punctured := puncture (a.f 0)
abbrev exterior := (a.f '' ball 0 1)ᶜ
abbrev boundarySphere := a.f '' sphere 0 1
theorem mem_exterior_iff {x : E4} :
    a.f x ∈ a.exterior ↔ 1 ≤‖x‖ := by rw [exterior, mem_compl_iff, a.openEmbedding.injective.mem_set_image, mem_ball_zero_iff]; exact not_lt
theorem isClosed_exterior : IsClosed a.exterior :=
    (a.openEmbedding.isOpenMap _ isOpen_ball).isClosed_compl
theorem isClosed_boundarySphere [T2Space X] : IsClosed a.boundarySphere :=
    ((isCompact_sphere (0 : E4) 1).image a.openEmbedding.continuous).isClosed
def closedBallImage := a.f '' closedBall 0 1
lemma isClosed_closedBallImage [T2Space X] : IsClosed a.closedBallImage :=
    ((isCompact_closedBall (0 : E4) 1).image a.openEmbedding.continuous).isClosed
def toPuncture : a.exterior → a.punctured := fun x => ⟨x.val, fun h => x.prop ⟨0, mem_ball_self zero_lt_one, (show x.val = a.f 0 from h).symm⟩⟩
abbrev modelExterior : Set E4 := {v|1 ≤‖v‖}
def radialHomeomorph : (UnitSphere E4 × Ray)≃ₜ modelExterior where
 toFun x := ⟨ (1+x.2.val) • x.1.val, show 1 ≤ ‖(1+x.2.val) • x.1.val‖ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg zero_le_one x.2.prop), RadialCollapse.norm_eq_one, mul_one]; exact le_add_of_nonneg_right x.2.prop⟩
 invFun y := (RadialCollapse.direction (show 0<‖y.val‖ from zero_lt_one.trans_le y.prop), ⟨‖y.val‖-1, (show 0 ≤‖y.val‖-1 from sub_nonneg.mpr y.prop)⟩)
 left_inv x := by
   apply Prod.ext <;> apply Subtype.ext
   · change ‖(1+x.2.val) • x.1.val‖⁻¹ • (1+x.2.val) • x.1.val = x.1.val
     rw [norm_smul, Real.norm_eq_abs, abs_of_pos (add_pos_of_pos_of_nonneg zero_lt_one x.2.prop), RadialCollapse.norm_eq_one, mul_one,
       smul_smul, inv_mul_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one x.2.prop).ne', one_smul]
   change ‖_ • x.1.val‖ -1 = x.2.val
   rw [norm_smul, Real.norm_eq_abs, abs_of_pos (add_pos_of_pos_of_nonneg zero_lt_one x.2.prop), RadialCollapse.norm_eq_one]; ring
 right_inv y := by
   apply Subtype.ext
   change (1+(‖y.val‖-1)) • ‖y.val‖⁻¹ • y.val = y.val
   rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ (zero_lt_one.trans_le (show 1 ≤‖_‖ from y.prop)).ne', one_smul]
 continuous_toFun := by fun_prop
 continuous_invFun := by
   apply Continuous.prodMk
   · unfold RadialCollapse.direction; fun_prop (disch := intro x; exact (zero_lt_one.trans_le (show 1 ≤ ‖_‖ from x.prop)).ne')
   apply Continuous.subtype_mk; fun_prop

def exteriorMap : modelExterior → a.exterior := fun x => ⟨a.f x.val, a.mem_exterior_iff.mpr x.prop⟩
lemma exterior_openEmbedding : IsOpenEmbedding a.exteriorMap := by
 have h : IsEmbedding a.exteriorMap := (a.openEmbedding.isEmbedding.comp (IsEmbedding.subtypeVal (p := fun x => x ∈ modelExterior))).codRestrict _ _
 refine ⟨h,?_⟩
 rw [show range a.exteriorMap = Subtype.val ⁻¹' (range a.f) from by
       ext x; constructor; rintro ⟨x, rfl⟩; exact ⟨x.val, rfl⟩
       rintro ⟨y, h⟩; exact ⟨⟨y, a.mem_exterior_iff.mp (h ▸ x.prop)⟩, Subtype.ext h⟩]
 exact a.openEmbedding.isOpen_range.preimage continuous_subtype_val

def collar : Collar a.exterior E4 :=
    ⟨_, a.exterior_openEmbedding.comp radialHomeomorph.isOpenEmbedding⟩
theorem collar_boundary : a.collar.boundary = Subtype.val ⁻¹' a.boundarySphere := by
 have l (x : UnitSphere E4) : (a.collar.ray (zeroSection E4 x)).val = a.f x.val := by
    change a.f ((1+(0 : ℝ)) • x.val) = _; rw [add_zero, one_smul]
 ext x
 constructor; rintro ⟨v, rfl⟩
 change (a.collar.ray (zeroSection E4 v)).val ∈ a.boundarySphere; rw [l]; exact mem_image_of_mem _ v.prop
 rintro ⟨y, h, e⟩
 exact ⟨⟨y, h⟩, Subtype.ext ((l _).trans e)⟩
lemma interior_eq_compl : a.exterior\a.boundarySphere = (a.f '' closedBall 0 1)ᶜ := by
 ext x; constructor; rintro ⟨m, n⟩ ⟨y, h, rfl⟩
 rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp h) with i|j
 · exact (a.mem_exterior_iff.mp m).not_gt i
 exact n (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr j))
 intro v
 exact ⟨fun k => v (image_mono ball_subset_closedBall k), fun k => v (image_mono sphere_subset_closedBall k)⟩

theorem interior_openEmbedding [T2Space X] : IsOpenEmbedding
    (Subtype.val ∘ Subtype.val : (a.collar.boundaryᶜ : Set a.exterior) → X) := by
 rw [a.collar_boundary]; refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,?_⟩
 rw [show range _ = a.exterior\a.boundarySphere from by
      ext x; constructor; rintro ⟨w, rfl⟩; exact ⟨w.val.prop, w.prop⟩
      rintro ⟨i, j⟩; exact ⟨(⟨⟨x, i⟩, j⟩ : (((Subtype.val : a.exterior → X) ⁻¹' a.boundarySphere)ᶜ : Set a.exterior)), rfl⟩]
 rw [a.interior_eq_compl]
 exact a.isClosed_closedBallImage.isOpen_compl
end
end EuclideanChart
end GeometricTopology.Schoenflies

end

end OAI
