module

public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross

/-!
# Words for plain arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open DG.Brand

variable {C D : Type} [SmallCategory C] [SmallCategory D]
variable {x y z x' y' z' : C} {u v w : Brand C}

def Plot (w : Brand C) (f : x ⟶ y) : Prop := ∃ e : x ≅ y, sig e = w ∧ e.hom = f

namespace Plot

lemma iso (e : x ≅ y) : Plot (sig e) e.hom := ⟨_,rfl,rfl⟩

lemma fits {f : x ⟶ y} (p : Plot w f) : w.Fits x y := by
  obtain ⟨e,rfl,_⟩ := p
  exact Brand.fits e

lemma map {f : x ⟶ y} (p : Plot w f) (F : C ⥤ D) : Plot (Brand.map F w) (F.map f) := by
  obtain ⟨e,rfl,rfl⟩ := p
  exact ⟨F.mapIso e, sig_map .., rfl⟩

lemma of_cross {a : x' ⟶ y'} (h : Across u v (𝟙 x) a) : Plot (u⁻¹*v) a := by
  refine ⟨h.left.iso.symm ≪≫ h.right.iso,?_,?_⟩
  · simp
  · rw [Iso.trans_hom,Iso.symm_hom,Iso.inv_comp_eq,← h.comm,Category.id_comp]

lemma pull {a : z ⟶ x} (p : Plot w a) {f : x ⟶ y} {g : x' ⟶ y'}
    (h : Across u v f g) :
    Across (w*u) v (a ≫ f) g := by
  obtain ⟨e,rfl,rfl⟩ := p
  have l := h.left
  rw [← l.sig_iso, ← sig_trans, ← h.right.sig_iso, across]
  rw [Iso.trans_hom,Category.assoc,h.comm,Category.assoc]

lemma start {f : x ⟶ y} (p : Plot w f) (g : y ⟶ z) : Across w 1 (f ≫ g) g :=
  mul_one w ▸ p.pull (.refl g)

end Plot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
