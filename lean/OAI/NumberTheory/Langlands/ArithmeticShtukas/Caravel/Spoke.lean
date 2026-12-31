module

public import OAI.NumberTheory.Langlands.Price.Scan

/-! # Agreement up to isomorphism -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open CategoryTheory

variable {C : TriCat.{0}} {X X' X'' Z Z' Z'' : C}

/-- Two arrows agree up to isomorphisms at both ends. -/
def Spoke (f : X ⟶ Z) (f' : X' ⟶ Z') : Prop :=
  ∃ (a : X ≅ X') (b : Z ≅ Z'), f ≫ b.hom = a.hom ≫ f'

namespace Spoke
variable {f : X ⟶ Z} {f' : X' ⟶ Z'} {f'' : X'' ⟶ Z''}

theorem refl (f : X ⟶ Z) : Spoke f f :=
  ⟨Iso.refl _, Iso.refl _, by simp⟩

theorem trans : Spoke f f' → Spoke f' f'' → Spoke f f'' := by
  rintro ⟨a, b, h⟩ ⟨c, d, k⟩
  refine ⟨a ≪≫ c, b ≪≫ d, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, h, Category.assoc, k, Iso.trans_hom, Category.assoc]

theorem symm : Spoke f f' → Spoke f' f := by
  rintro ⟨a, b, h⟩
  refine ⟨a.symm, b.symm, ?_⟩
  rw [← cancel_epi a.hom, ← Category.assoc, ← h]
  simp

end Spoke
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
