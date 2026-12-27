module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Etale

/-!
# Matching Picard groups

`Parallel` asks for a Galois-equivariant isomorphism between
the maximal divisible subgroups of the geometric Picard groups.
Here the Picard group is H¹ of the sheaf of units on the big
étale site.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff

open CategoryTheory AlgebraicGeometry Moon.Coh
open Abelian.Etale (free Sh J)
open scoped Abelian.Etale

variable {X Y : Scheme.{0}} {K : Type} [Field K]

namespace Match

/-- Units of the global functions, written additively. -/
def units : Scheme.{0}ᵒᵖ ⥤ Ab.{0} where
  obj X := .of (Additive Γ(X.unop, ⊤)ˣ)
  map f := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    (Units.map f.unop.appTop.hom.toMonoidHom))
  map_id X := by rw [unop_id, Scheme.Hom.id_appTop]; rfl
  map_comp f g := by rw [unop_comp, Scheme.Hom.comp_appTop]; rfl

/-- Units as a sheaf on the big étale site. -/
def gm : Sh :=
  (presheafToSheaf J Ab.{1}).obj (units ⋙ AddCommGrpCat.uliftFunctor)

/-- H¹ of the sheaf of units. -/
abbrev Pic (X : Scheme.{0}) := Abelian.Ext.{1} (free.obj X) gm 1

def pullback (f : X ⟶ Y) : Pic Y →+ Pic X :=
  (Abelian.Ext.mk₀ (free.map f)).precomp _ (zero_add 1)

/-- Maximal divisible subgroup (sum of all divisible subgroups). -/
def divPart (G : Type 1) [AddCommGroup G] : AddSubgroup G :=
  sSup {H | ∀ (n : ℕ), 0 < n → ∀ x ∈ H, ∃ y ∈ H, n • y = x}

/-- Divisible part of the geometric Picard group. -/
abbrev part (f : X ⟶ Spec (.of K)) := divPart (Pic (geo f))

end Match

/-- After base change to the algebraic closure, the maximal divisible
subgroups of the two Picard groups admit a Galois-equivariant isomorphism. -/
def Parallel (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K)) : Prop :=
  ∃ e : Match.part f ≃+ Match.part g, ∀ σ (x : Match.part f), ∃ y : Match.part f,
    Match.pullback (galois f σ) x.val = y.val ∧
    Match.pullback (galois g σ) (e x).val = (e y).val

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff
