module

public import OAI.NumberTheory.Langlands.Bose.Body

/-!
# Operations on polygon bodies
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Bose.Body

open Tensor
open scoped Classical RealInnerProductSpace

instance : Add Body where
  add B C := {
    pts := Finset.image₂ (· + ·) B.pts C.pts
    zero_mem := Finset.mem_image₂.mpr ⟨0, B.zero_mem, 0, C.zero_mem, add_zero _⟩ }

instance : Max Body where
  max B C := {
    pts := B.pts ∪ C.pts
    zero_mem := Finset.mem_union_left _ B.zero_mem }

instance : SMul ℝ Body where
  smul t B := {
    pts := B.pts.image (t • ·)
    zero_mem := Finset.mem_image.mpr ⟨0, B.zero_mem, smul_zero t⟩ }

variable (B C : Body) (z : ℂ)

lemma pts_add : (B+C).pts = Finset.image₂ (· + ·) B.pts C.pts := rfl
lemma pts_sup : (B ⊔ C).pts = B.pts ∪ C.pts := rfl
lemma pts_smul (t : ℝ) : (t • B).pts = B.pts.image (t • ·) := rfl

@[simp]
lemma add_apply : (B+C) z = B z + C z := by
  apply le_antisymm
  · obtain ⟨x,hx,e⟩ := (B+C).exists_eq z
    rw [pts_add] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp hx
    rw [e, inner_add_right]
    exact add_le_add (B.inner_le z ha) (C.inner_le z hb)
  · obtain ⟨a,ha,e⟩ := B.exists_eq z
    obtain ⟨b,hb,e'⟩ := C.exists_eq z
    rw [e, e', ← inner_add_right]
    apply inner_le
    rw [pts_add]
    exact Finset.mem_image₂.mpr ⟨_,ha,_,hb,rfl⟩

@[simp]
lemma sup_apply : (B ⊔ C) z = max (B z) (C z) := by
  simp only [apply_eq]
  exact Finset.sup'_union B.nonempty C.nonempty _

lemma smul_apply {t : ℝ} (ht : 0 ≤ t) : (t • B) z = t * B z := by
  apply le_antisymm
  · obtain ⟨x,hx,e⟩ := (t • B).exists_eq z
    rw [pts_smul] at hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    rw [e, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (B.inner_le z ha) ht
  · obtain ⟨a,ha,e⟩ := B.exists_eq z
    rw [e, ← real_inner_smul_right]
    apply inner_le
    rw [pts_smul]
    exact Finset.mem_image_of_mem _ ha

end OAI.NumberTheory.Langlands.Bose.Body
