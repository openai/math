module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale.Resolution
import Mathlib.AlgebraicGeometry.Sites.Proetale

/-!
# Units on the big étale site
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pic

open CategoryTheory Limits AlgebraicGeometry
open BSDSpec.Abelian.Etale (J)
open Comparator.Abelian.Etale (Sec res)
open BSDSpec.Tariff Match

abbrev fluid := Match.units ⋙ AddCommGrpCat.uliftFunctor.{1}

private abbrev ring := CommRingCat.of (AddMonoidAlgebra ℤ ℤ)

private def unitEquiv (R : CommRingCat.{0}) :
    (ring ⟶ R) ≃ Rˣ :=
  Equiv.trans ⟨fun f => f.hom.toIntAlgHom, fun f => CommRingCat.ofHom f.toRingHom,
    fun _ => rfl, fun _ => rfl⟩ <|
  (AddMonoidAlgebra.lift ℤ R ℤ).symm.trans <|
  MonoidHom.toHomUnitsMulEquiv.toEquiv.trans (zpowersHom _).symm

private def represents : (fluid ⋙ forget _).RepresentableBy (Spec ring) where
  homEquiv {X} :=
    (ΓSpec.adjunction.homEquiv X (.op ring)).symm.trans <|
      (opEquiv _ _).trans <|
      (unitEquiv _).trans <| Additive.ofMul.trans Equiv.ulift.symm
  homEquiv_comp f g := by
    erw [Equiv.trans_apply, Adjunction.homEquiv_naturality_left_symm]

lemma isSheaf : Presheaf.IsSheaf J fluid := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget _), isSheaf_iff_isSheaf_of_type]
  have : J.Subcanonical := .of_le Scheme.etaleTopology_le_proetaleTopology
  have := represents.isRepresentable
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

def fluidEquiv (X : Scheme.{0}) : Additive Γ(X, ⊤)ˣ ≃+ Sec gm X :=
  have := isIso_toSheafify J isSheaf
  AddEquiv.ulift.symm.trans
    (((asIso (toSheafify J fluid)).app (.op X)).addCommGroupIsoToAddEquiv)

variable {X Y : Scheme.{0}}

/-- Identify units with sections. -/
def gas : Γ(X, ⊤)ˣ ≃ Sec gm X :=
  Additive.ofMul.trans (fluidEquiv X).toEquiv

lemma gas_one : gas (X := X) 1 = 0 := map_zero (fluidEquiv X)

lemma gas_pow (u : Γ(X, ⊤)ˣ) (n : ℕ) :
    gas (u^n) = n • gas u :=
  map_nsmul (fluidEquiv X) n (Additive.ofMul u)

lemma gas_res (f : X ⟶ Y) (u : Γ(Y, ⊤)ˣ) :
    res f (gas u) = gas (Units.map f.appTop.hom.toMonoidHom u) :=
  (ConcreteCategory.congr_hom ((toSheafify J fluid).naturality f.op)
    (.up (Additive.ofMul u))).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pic
