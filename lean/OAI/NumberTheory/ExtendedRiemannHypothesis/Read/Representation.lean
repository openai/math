module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Mask
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Decompose
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Generate

/-!
# Representing profiles by masks

Every profile (nonnegative homogeneous PL function) has a finite mask
representation as in the definition of a finite read. Rather than the
cone-wise Lipschitz argument we use the convex decomposition theory in
`Pressure.PL`, as our definition of PL directly generates by lattice
operations from affine functions.

We also give calculus with the profile mass and mask constructions.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Profile

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise

section mass
variable (f g : Profile)

lemma integrable : Integrable f angular := f.continuous.integrable_angular

theorem mass_mono : Monotone mass :=
  fun f g => integral_mono f.integrable g.integrable

theorem mass_nonneg : 0 ≤ f.mass :=
  mass_zero ▸ mass_mono f.zero_le

theorem mass_add : (f + g).mass = f.mass + g.mass :=
  integral_add f.integrable g.integrable

theorem mass_sup_add_mass_inf :
    (f ⊔ g).mass + (f ⊓ g).mass = f.mass + g.mass := by
  rw [← mass_add, ← mass_add]
  congr 1
  ext
  exact max_add_min ..

theorem mass_scale {a : ℝ} (ha : 0 ≤ a) : (f.scale a).mass = a * f.mass := by
  simp_rw [mass, scale_apply _ ha]
  exact integral_const_mul ..

end mass

section span

theorem span_union (s t : Finset Plane) : span (s ∪ t) = span s ⊔ span t := by
  rw [span, Cell.hull_union, Cell.profile_sup]
  rfl

@[simp]
theorem span_insert_zero (s : Finset Plane) : span (insert 0 s) = span s := by
  rw [span, Cell.hull_insert, Cell.seg_zero, sup_eq_right.mpr (Cell.zero_le _)]
  rfl

theorem span_add {s t : Finset Plane} (hs : 0 ∈ s) (ht : 0 ∈ t) :
    span (s + t) = span s + span t := by
  rw [span, Cell.hull_add s t hs ht, Cell.profile_add]
  rfl

theorem span_image_smul (s : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    span (s.image (a • ·)) = (span s).scale a := by
  rw [span, Cell.hull_image_smul, Cell.profile_smul _ ha]
  rfl

end span

section masks
variable {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
variable (s : ι → Finset Plane) (t : κ → Finset Plane)

theorem mask_sumElim :
    mask (Sum.elim s t) = mask s ⊓ mask t := by
  apply eq_of_forall_le_iff
  intro
  simp [le_mask]

theorem mask_comp (i : κ → ι) (hi : Function.Surjective i) :
    mask (s ∘ i) = mask s := by
  apply eq_of_forall_le_iff
  intro
  rw [le_mask, le_mask]
  symm
  exact hi.forall

theorem mask_transform_apply (u : ι → Finset Plane) (p : Plane)
    (F : ℝ → ℝ) (hF : Monotone F) (hu : ∀ i, span (u i) p = F (span (s i) p)) :
    mask u p = F (mask s p) := by
  obtain ⟨j, hj⟩ := exists_mask_eq s p
  refine le_antisymm ((mask_le _ j p).trans ?_) ((le_mask_apply _).mpr fun i => ?_)
  · simp [hu, hj]
  · rw [hu]
    exact hF (mask_le s i p)

theorem mask_union_span (x : Finset Plane) :
    mask (fun i => s i ∪ x) = mask s ⊔ span x := by
  ext p
  exact mask_transform_apply s _ p (max · (span x p))
    (fun _ _ h => max_le_max h le_rfl) (by simp [span_union])

theorem mask_union :
    mask (fun i : ι × κ => s i.1 ∪ t i.2) = mask s ⊔ mask t := by
  ext p
  obtain ⟨i, hi⟩ := exists_mask_eq s p
  obtain ⟨j, hj⟩ := exists_mask_eq t p
  refine le_antisymm ((mask_le _ (i, j) p).trans ?_) ((le_mask_apply _).mpr fun k => ?_)
  · simp [span_union, hi, hj]
  · rw [span_union]
    exact max_le_max (mask_le s k.1 p) (mask_le t k.2 p)

theorem mask_image_smul {a : ℝ} (ha : 0 ≤ a) :
    mask (fun i => (s i).image (a • ·)) = (mask s).scale a := by
  ext p
  rw [scale_apply _ ha]
  exact mask_transform_apply s _ p (a * ·) (fun _ _ h => mul_le_mul_of_nonneg_left h ha)
    (by simp [span_image_smul _ ha, scale_apply _ ha])

end masks

/-- Every profile can be implemented by a finite, nonempty mask family. -/
theorem exists_mask (f : Profile) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → Finset Plane), mask s = f := by
  obtain ⟨t, ht, eq⟩ := f.homog.exists_cell_inf' f.nonneg
  have : Nonempty t := ht.coe_sort
  refine ⟨t, inferInstance, inferInstance, fun K => K.1.vertices, eq_of_forall_le_iff ?_⟩
  intro g
  rw [le_mask]
  simp_rw [span_vertices]
  change (∀ K : t, g.toPL ≤ K.1.support) ↔ g.toPL ≤ f.toPL
  rw [eq]
  simp

/-- Common-addition convexification used in the lower baseline bound:
by adding a support, the profile becomes a support too. -/
theorem exists_add_span (f : Profile) :
    ∃ s t : Finset Plane, f + span s = span t := by
  obtain ⟨K, hf⟩ := f.homog.exists_cvx_add_cell
  change (f + K.profile).toPL.Cvx at hf
  obtain ⟨L, eq⟩ := hf.exists_cell (homog _) (nonneg _)
  refine ⟨K.vertices, L.vertices, ?_⟩
  rw [span_vertices, span_vertices]
  exact toPL_injective eq.symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.Profile
