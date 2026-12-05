module

public import OAI.GeometricTopology.TorusSubdivision.Diameter

namespace OAI

@[expose] public section
namespace GeometricTopology.TorusSubdivision
open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking NestedDecomposition InvarianceOfDomain Point
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint
set_option autoImplicit false
noncomputable section

namespace Rect

abbrev closedBox (s t : ℝ) := closedBall (0 : Plane) s ×ˢ closedBall (0 : Plane) t
abbrev closed (s t : ℝ) : Set CompactifiedSpace := point '' closedBox s t
abbrev radii (s t : ℝ) := ball (0 : Plane) s ×ˢ ball (0 : Plane) t
abbrev openBoxes (s t : ℝ) : Set CompactifiedSpace := point '' radii s t

@[simp] lemma mem_closed {x : PlaneProduct} {s t} : point x ∈ closed s t ↔ ‖x.1‖ ≤ s ∧ ‖x.2‖ ≤ t := by
  simp [closed, closedBox]
@[simp] lemma mem_openBox {x : PlaneProduct} {s t} : point x ∈ openBoxes s t ↔ ‖x.1‖<s ∧ ‖x.2‖<t := by
  simp [openBoxes, radii]
lemma compact (s t : ℝ) : IsCompact (closed s t) :=
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..)).image
  OnePoint.continuous_coe
lemma isOpen_box (s t : ℝ) : IsOpen (openBoxes s t) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_ball.prod isOpen_ball)

variable {s t : ℝ} (p : 0<s) (q : 0<t)

-- elementary radial squeeze machinery applies to full standard ends
def scale : PlaneProduct ≃ₜ PlaneProduct :=
    (Homeomorph.smulOfNeZero s p.ne').prodCongr (Homeomorph.smulOfNeZero t q.ne')

include p q
lemma image_closedBall : scale p q '' closedBall 0 1 = closedBox s t := by
  ext x; obtain ⟨x, rfl⟩ := (scale p q).surjective x
  rw [(scale p q).injective.mem_set_image, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, closedBox, mem_prod,
    mem_closedBall_zero_iff, mem_closedBall_zero_iff]
  change _ ↔ ‖s • x.1‖ ≤ s ∧ ‖t • x.2‖ ≤ t
  rw [norm_smul_of_nonneg p.le, norm_smul_of_nonneg q.le]
  apply and_congr <;> constructor <;> intro m <;> nlinarith

lemma image_point (X : Set PlaneProduct) : point '' (scale p q '' X) =
    (scale p q).onePointCongr '' (point '' X) := by
  simp_rw [image_image]; rfl

lemma interior_box : interior (closed s t) = openBoxes s t := by
  rw [closed, inside_map _ OnePoint.isOpenEmbedding_coe, closedBox, interior_prod_eq, interior_closedBall _ p.ne', interior_closedBall _ q.ne']

lemma outer : (openBoxes s t)ᶜ = (scale p q).onePointCongr ''
    (inversionHomeomorph PlaneProduct '' (point '' closedBall 0 1)) := by
  rw [← interior_box p q, closed, ← image_closedBall p q, image_point, ← Homeomorph.image_interior, ← Homeomorph.image_compl,
    inside_map _ OnePoint.isOpenEmbedding_coe, interior_closedBall _ one_ne_zero,image_compl_ball _ zero_lt_one, inv_one] -- def goal?

-- one unit ball under an open embedding.
omit p q in
theorem shrinkable_image (e : PlaneProduct → CompactifiedSpace) (h : IsOpenEmbedding e) :
    Shrinkable (e '' closedBall 0 1) := by
  let z : PlaneProduct ≃ₜ PlaneProduct := Homeomorph.smulOfNeZero (2:ℝ) (by norm_num : (2:ℝ)≠0)
  let T : Set (Ball PlaneProduct) := Subtype.val ⁻¹' closedBall (0 : PlaneProduct) (1/2)
  let f := e ∘ z ∘ (Subtype.val : Ball PlaneProduct → PlaneProduct)
  have u : Shrinking.RadiallyClosed T := ⟨(isClosed_closedBall.preimage continuous_subtype_val).isCompact,
    mem_closedBall_self (by norm_num), fun x y t h v => ?_⟩
  · have t : e '' closedBall 0 1 = f '' T := by
      ext x; constructor
      · rintro ⟨x, h, rfl⟩
        have k : ‖(1/2 : ℝ) • x‖ ≤ 1/2 := by rw [norm_smul_of_nonneg (by norm_num)]; nlinarith [mem_closedBall_zero_iff.mp h]
        refine ⟨⟨(1/2 : ℝ) • x, mem_closedBall_zero_iff.mpr (by linarith)⟩, mem_closedBall_zero_iff.mpr k,?_⟩
        change e ((2 : ℝ) • (1/2 : ℝ) • x) = _; rw [smul_smul]; norm_num
      rintro ⟨x, b, rfl⟩; refine ⟨(2 : ℝ) • x.val, mem_closedBall_zero_iff.mpr ?_, rfl⟩
      rw [norm_smul_of_nonneg (by norm_num)]; nlinarith [mem_closedBall_zero_iff.mp (show x.val ∈ _ from b)]
    have d : IsEmbedding f := h.toIsEmbedding.comp (z.isEmbedding.comp IsEmbedding.subtypeVal)
    have v : IsOpen (f '' rimᶜ) := by
      have p : (Subtype.val : Ball PlaneProduct → PlaneProduct) '' (rimᶜ : Set (Ball PlaneProduct)) = ball 0 1 := by
        ext x; constructor
        · rintro ⟨x, b, rfl⟩; exact mem_ball_zero_iff.mpr ((within_ball _).mp b)
        intro b; exact ⟨⟨x, ball_subset_closedBall b⟩, (within_ball _).mpr (mem_ball_zero_iff.mp b), rfl⟩
      unfold f; rw [image_comp, image_comp, p]; exact h.isOpenMap _ (z.isOpenMap _ isOpen_ball)
    have o : T ⊆ rimᶜ := fun x t => (within_ball _).mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp t) (by norm_num))
    rw [t]; exact (Collapsible.local_of d u.compact ⟨_, u.zero⟩ o v (u.collapsible o)).shrinkable
  · apply mem_closedBall_zero_iff.mpr; rw [← v, norm_smul_of_nonneg t.prop.1]
    apply le_trans _ (mem_closedBall_zero_iff.mp (show x.val ∈ _ from h))
    simpa using mul_le_mul_of_nonneg_right t.prop.2 (norm_nonneg x.val)

lemma shrinkable_closed : Shrinkable (closed s t) := by
  rw [closed, ← image_closedBall p q, ← image_comp]; exact shrinkable_image _ (OnePoint.isOpenEmbedding_coe.comp (scale p q).isOpenEmbedding)
lemma shrinkable_exterior : Shrinkable (openBoxes s t)ᶜ := by
  rw [outer p q, ← image_comp, ← image_comp]; exact shrinkable_image _ (((scale p q).onePointCongr.isOpenEmbedding.comp
    (inversionHomeomorph PlaneProduct).isOpenEmbedding).comp OnePoint.isOpenEmbedding_coe)

end Rect
end
end GeometricTopology.TorusSubdivision

end

end OAI
