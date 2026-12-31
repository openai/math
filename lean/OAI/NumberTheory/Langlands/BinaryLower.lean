module

public import OAI.NumberTheory.Langlands.MGL.Swap

/-!
# Lower binary parabolic and conjugation by block swap
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {a b n : ℕ} {R : Type} [CommRing R]

namespace Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

lemma lowerUnipotent_le_lower : s.lowerUnipotent R ≤ s.lower R :=
  fun _ h => s.unipotent_le_parabolic (s.mem_lowerUnipotent_iff_contragredient.mp h)

lemma mem_lowerUnipotent_iff_proj (g : s.lower R) :
    g.val ∈ s.lowerUnipotent R ↔ s.lowerProj g = 1 := by
  change (s.lowerEquiv g).val ∈ s.unipotent R ↔ _
  rw [s.mem_unipotent_iff_proj, funext_iff, funext_iff]
  simp [s.lowerProj_def]

end Blocks

namespace MGL

open scoped Matrix

/-- Binary Levi projection for lower parabolic. -/
def lowerProj₂ (a b : ℕ) {n : ℕ} (h : a + b = n) :
    (Blocks.bin a b h).lower R →* MGL a R × MGL b R :=
  (pairEquiv a b h).symm.toMonoidHom.comp (Blocks.bin a b h).lowerProj

variable (h : a + b = n)

local notation "s" => Blocks.bin a b h

lemma lowerProj₂_apply (g : (s).lower R) :
    lowerProj₂ a b h g = ((s).lowerProj g false, (s).lowerProj g true) := rfl

@[simp] lemma lowerProj₂_block₂ (d : MGL a R × MGL b R) :
    lowerProj₂ a b h ⟨block₂ a b h d, block₂_mem_lower h d⟩ = d := by
  change (pairEquiv a b h).symm ((s).lowerProj ⟨(s).block _, _⟩) = d
  rw [(s).lowerProj_block]
  exact (pairEquiv a b h).symm_apply_apply d

lemma mem_bin_lowerUnipotent_iff_lowerProj₂ (g : (s).lower R) :
    g.val ∈ (s).lowerUnipotent R ↔ lowerProj₂ a b h g = 1 := by
  rw [(s).mem_lowerUnipotent_iff_proj, ← (pairEquiv a b h).symm.injective.eq_iff, map_one]
  rfl

lemma mul_block₂_inv_lowerProj₂_mem (g : (s).lower R) :
    g.val * (block₂ a b h (lowerProj₂ a b h g))⁻¹ ∈ (s).lowerUnipotent R := by
  let m : (s).lower R := ⟨_, block₂_mem_lower h (lowerProj₂ a b h g)⟩
  exact (mem_bin_lowerUnipotent_iff_lowerProj₂ h (g * m⁻¹)).mpr (by simp [m])

lemma transpose_rad₂_mem_lowerUnipotent (X : Matrix (Fin a) (Fin b) R) :
    transpose (rad₂ a b h X) ∈ (s).lowerUnipotent R := by
  rw [(s).mem_lowerUnipotent_iff_transpose, transpose_transpose]
  exact rad₂_mem_unipotent h X

lemma mem_bin_lowerUnipotent_iff (g : MGL n R) :
    g ∈ (s).lowerUnipotent R ↔ ∃ X, g = transpose (rad₂ a b h X) := by
  constructor
  · intro hg
    rw [(s).mem_lowerUnipotent_iff_transpose] at hg
    exact ⟨_, congrArg transpose (rad₂_slice h hg).symm⟩
  · rintro ⟨X, rfl⟩
    exact transpose_rad₂_mem_lowerUnipotent h X

local notation "h'" => Eq.trans (Nat.add_comm b a) h
local notation "t" => Blocks.bin b a h'

lemma swap₂_mul_transpose_rad₂ (X : Matrix (Fin a) (Fin b) R) :
    swap₂ a b h * transpose (rad₂ a b h X) =
    rad₂ b a h' Xᵀ * swap₂ a b h := by
  apply ext_mulVec_cat h
  intro x y
  rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    swap₂_mulVec_cat, val_transpose, Matrix.mulVec_transpose,
    cat_vecMul_rad₂, swap₂_mulVec_cat, rad₂_mulVec_cat, Matrix.mulVec_transpose, add_comm y]

lemma swap₂_mul_rad₂ (X : Matrix (Fin a) (Fin b) R) :
    swap₂ a b h * rad₂ a b h X =
    transpose (rad₂ b a h' Xᵀ) * swap₂ a b h := by
  apply mul_left_cancel (a := (swap₂ a b h)⁻¹)
  rw [inv_mul_cancel_left, ← mul_assoc, inv_swap₂, swap₂_mul_transpose_rad₂,
    Matrix.transpose_transpose, ← inv_swap₂ R h, inv_mul_cancel_right]

lemma swap₂_conj_mem_unipotent {g : MGL n R} (hg : g ∈ (s).lowerUnipotent R) :
    swap₂ a b h * g * (swap₂ a b h)⁻¹ ∈ (t).unipotent R := by
  obtain ⟨X, rfl⟩ := (mem_bin_lowerUnipotent_iff h g).mp hg
  rw [swap₂_mul_transpose_rad₂, mul_inv_cancel_right]
  exact rad₂_mem_unipotent h' _

lemma swap₂_conj_mem_lowerUnipotent {g : MGL n R} (hg : g ∈ (s).unipotent R) :
    swap₂ a b h * g * (swap₂ a b h)⁻¹ ∈ (t).lowerUnipotent R := by
  rw [← rad₂_slice h hg, swap₂_mul_rad₂, mul_inv_cancel_right]
  exact transpose_rad₂_mem_lowerUnipotent h' _

lemma swap₂_conj_mem_unipotent_iff (g : MGL n R) :
    swap₂ a b h * g * (swap₂ a b h)⁻¹ ∈ (t).unipotent R ↔
    g ∈ (s).lowerUnipotent R := by
  refine ⟨fun hg => ?_, swap₂_conj_mem_unipotent h⟩
  have e := swap₂_conj_mem_lowerUnipotent h' hg
  rwa [← inv_swap₂ R h, ← mul_assoc, inv_mul_cancel_left, inv_inv, inv_mul_cancel_right] at e

lemma swap₂_conj_mem_lowerUnipotent_iff (g : MGL n R) :
    swap₂ a b h * g * (swap₂ a b h)⁻¹ ∈ (t).lowerUnipotent R ↔ g ∈ (s).unipotent R := by
  rw [← swap₂_conj_mem_unipotent_iff h', ← inv_swap₂ R h,
    ← mul_assoc, inv_mul_cancel_left, inv_inv, inv_mul_cancel_right]

end MGL

end OAI.NumberTheory.Langlands
