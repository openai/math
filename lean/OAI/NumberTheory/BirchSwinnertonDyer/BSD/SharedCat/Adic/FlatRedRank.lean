module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatRed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Length in flat reductions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive

variable {C : Type*} [Category* C] [Abelian C] {q : ℕ} {X Y : C} {π : X ⟶ Y}
variable {M : Type*} [AddCommMonoid M] [PartialOrder M]

lemma IsReduction.rk_le [IsOrderedAddMonoid M] (h : IsReduction q π)
    (L : Len C M) {Z W : C} (f : Z ⟶ X) (g : X ⟶ W) :
    L.rk (f ≫ g) ≤ L.rk (f ≫ π) + L.rk (q • g) := by
  have e : imageSubobject (q • 𝟙 X) = kernelSubobject π :=
    h.pair.sc.exact_iff_image_eq_kernel.mp h.pair.exact
  rw [show q • g = (q • 𝟙 X) ≫ g by rw [nsmul_comp, id_comp],
      L.rk_comp_eq_defect, L.rk_comp_eq_defect, L.rk_comp_eq_defect, e]
  exact L.defect_triangle ..

variable [IsOrderedAddMonoid M] {f : X ⟶ X} {g : Y ⟶ Y}

lemma FlatRed.rk_step {k : ℕ} (h : FlatRed q k π) (L : Len C M)
    (hf : f ≫ f = f) (w : f ≫ π = π ≫ g)
    (m : ℕ) (hm : m ∣ k) :
    L.rk (m • f) = L.rk g + L.rk ((q*m) • f) := by
  have := h.epi
  apply le_antisymm
  · have t := h.toIsReduction.rk_le L f (m • f)
    rwa [comp_nsmul, hf, w, L.rk_epi_comp, ← mul_smul] at t
  · have e : imageSubobject h.inc = kernelSubobject (q • 𝟙 X) :=
      h.inc_pair.sc.exact_iff_image_eq_kernel.mp h.inc_pair.exact
    have hi : imageSubobject (g ≫ h.inc) ≤ imageSubobject (m • f) := by
      obtain ⟨c,rfl⟩ := hm
      rw [← h.inc_comm h w,
        ← Subobject.push_top, ← Subobject.image_eq_top_iff.mpr h.epi,
        ← Subobject.image_comp, h.fac_assoc, nsmul_comp, id_comp,
        show (m*c) • f = (c • 𝟙 X) ≫ (m • f) by rw [mul_smul, comp_nsmul, nsmul_comp, id_comp]]
      exact imageSubobject_comp_le ..
    rw [← L.size_inf_add_rk_comp (m • f) (q • 𝟙 X), comp_nsmul, comp_id, ← mul_smul,
      ← L.rk_comp_mono g h.inc, ← L.size_imageSubobject (g ≫ h.inc), ← e]
    exact add_le_add_left (L.size_mono (le_inf hi (imageSubobject_comp_le ..))) _

lemma FlatRed.rk_eq {n : ℕ} (h : FlatRed q (q^n) π) (L : Len C M)
    (hf : f ≫ f = f) (w : f ≫ π = π ≫ g) :
    L.rk f = (n+1) • L.rk g := by
  suffices aux : ∀ i ≤ n + 1, L.rk f = i • L.rk g + L.rk (q^i • f) by
    rw [aux (n + 1) (by rfl), pow_succ', show (q*q^n) • f = 0 by
        rw [← id_comp f, ← nsmul_comp, h.ann, zero_comp],
      L.rk_zero, add_zero]
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ih (by omega), h.rk_step L hf w _ (pow_dvd_pow q (by omega)), pow_succ', succ_nsmul, add_assoc]

lemma FlatRed.len_eq {n : ℕ} (h : FlatRed q (q^n) π) (L : Len C M) :
    L X = (n+1) • L Y := by
  simpa using h.rk_eq L (id_comp (𝟙 X)) (g := 𝟙 Y) (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic
