module

public import OAI.NumberTheory.BSD.C03.Place.Tensor
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-! The quotient by a cross of reduction cylinders. -/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} [A.Tensor] (v : A.BarePlace)

@[expose] def cross (t : ℝ) (B D : A.Bundle) (X : (v.R t B).Cut) (Y : (v.R t D).Cut) :
    (v.R t (B ⊗ᵦ D)).Cut :=
  v.cyl t B D X ⊔ v.cyl' t B D Y

variable [v.IsMonoidal] (t : ℝ) (B D : A.Bundle)
  (X : (v.R t B).Cut) (Y : (v.R t D).Cut)

theorem redTens_cross :
    (v.redTens t B.obj D.obj).hom.map (v.cross t B D X Y) = X.cross Y := by
  rw [cross, Hom.map_sup, redTens_cyl, redTens_cyl', Cut.cross, tensRight_cut, tensLeft_cut]

theorem ker_proj_tens_redTens :
    ((X.proj ⊗ₕ Y.proj) ∘ₒ (v.redTens t B.obj D.obj).hom).ker = v.cross t B D X Y := by
  rw [Hom.ker_comp, Cut.ker_proj_tens_proj, ← v.redTens_cross]
  exact Hom.comap_map_of_injective (v.redTens ..).injective _

def cylQuotIso :
    (v.cross t B D X Y).quot ≅ₒ X.quot ⊗ₒ Y.quot :=
  Hom.quotIso ((X.proj ⊗ₕ Y.proj) ∘ₒ (v.redTens t B.obj D.obj).hom)
    ((Hom.tens_surjective X.proj_surjective Y.proj_surjective).comp (v.redTens ..).surjective)
    (v.ker_proj_tens_redTens t B D X Y)

theorem cylQuotIso_proj (x) :
    v.cylQuotIso t B D X Y ((v.cross t B D X Y).proj x) =
      (X.proj ⊗ₕ Y.proj) (v.redTens t B.obj D.obj x) := by
  simp only [cylQuotIso]
  rfl

theorem cylQuotIso_comp_proj :
    (v.cylQuotIso t B D X Y).hom ∘ₒ (v.cross t B D X Y).proj =
      (X.proj ⊗ₕ Y.proj) ∘ₒ (v.redTens t B.obj D.obj).hom :=
  Hom.ext (v.cylQuotIso_proj t B D X Y)

private theorem inj :
    Function.Injective (v.redTens t B.obj D.obj).hom.map :=
  Function.LeftInverse.injective (Hom.comap_map_of_injective (v.redTens ..).injective)

theorem cross_bot : v.cross t B D X ⊥ = v.cyl t B D X := by
  apply v.inj t B D
  rw [redTens_cross, Cut.cross_bot, redTens_cyl, tensRight_cut]

theorem bot_cross : v.cross t B D ⊥ Y = v.cyl' t B D Y := by
  apply v.inj t B D
  rw [redTens_cross, Cut.bot_cross, redTens_cyl', tensLeft_cut]

variable (X' : (v.R t B).Cut) (Y' : (v.R t D).Cut)

theorem cross_sup_sup :
    v.cross t B D (X ⊔ X') (Y ⊔ Y') = v.cross t B D X Y ⊔ v.cross t B D X' Y' := by
  apply v.inj t B D
  simp only [Hom.map_sup, redTens_cross]
  rw [Cut.cross_sup_sup]

theorem sup_cross :
    v.cross t B D (X ⊔ X') Y = v.cross t B D X Y ⊔ v.cross t B D X' Y := by
  rw [← cross_sup_sup, sup_idem]

theorem cross_sup :
    v.cross t B D X (Y ⊔ Y') = v.cross t B D X Y ⊔ v.cross t B D X Y' := by
  rw [← cross_sup_sup, sup_idem]

end OAI.NumberTheory.BSD.AC.BarePlace
