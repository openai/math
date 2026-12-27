module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.ComparatorAbelianIsogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Ops

/-!
# The operations on morphisms in the standalone formulas

Most comparisons of the [operations in the specification](../../../BSDSpec/Abelian/Points/Ops.lean)
are definitional; we record some equalities here. Base change with
transport (e.g. Galois action on morphisms) uses a propositional
comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open CategoryTheory BSDSpec.Abelian

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {X Y Z : GS R}

/-- Inverse to `homLinearEquiv`: same functions on points. -/
@[instance_reducible] def NatHom.spec (u : X ⟶ Y) : X.spec ⟶ Y.spec :=
  ⟨u.app, u.naturality⟩

lemma spec_injective :
    Function.Injective (fun u : X ⟶ Y => u.spec) :=
  (homLinearEquiv X Y).symm.injective

lemma spec_surjective :
    Function.Surjective (fun u : X ⟶ Y => u.spec) :=
  (homLinearEquiv X Y).symm.surjective

lemma spec_inj {u v : X ⟶ Y} : u.spec = v.spec ↔ u = v :=
  spec_injective.eq_iff

@[instance_reducible] def specIso : (X ≅ Y) ≃ (X.spec ≅ Y.spec) where
  toFun e := {
    hom := e.hom.spec
    inv := e.inv.spec
    hom_inv_id := congrArg NatHom.spec e.hom_inv_id
    inv_hom_id := congrArg NatHom.spec e.inv_hom_id }
  invFun e := {
    hom := homLinearEquiv _ _ e.hom
    inv := homLinearEquiv _ _ e.inv
    hom_inv_id := congrArg (homLinearEquiv _ _) e.hom_inv_id
    inv_hom_id := congrArg (homLinearEquiv _ _) e.inv_hom_id }
  left_inv _ := rfl
  right_inv _ := rfl

namespace NatHom

lemma spec_isIso (u : X ⟶ Y) : IsIso u.spec ↔ IsIso u := by
  constructor
  · intro h
    exact (specIso.symm (asIso u.spec)).isIso_hom
  · intro h
    exact (specIso (asIso u)).isIso_hom

lemma spec_isIsogeny (u : X ⟶ Y) : u.spec.IsIsogeny ↔ u.IsIsogeny :=
  Points.spec_isIsogeny_iff X Y u

lemma spec_id : spec (𝟙 X) = 𝟙 _ := rfl

lemma spec_comp (u : X ⟶ Y) (v : Y ⟶ Z) :
    (u ≫ v).spec = u.spec ≫ v.spec := rfl

lemma spec_zsmul (n : ℤ) (u : X ⟶ Y) : (n • u).spec = n • u.spec := rfl

lemma spec_add (u v : X ⟶ Y) :
    (u + v).spec = u.spec + v.spec := rfl

end NatHom

lemma spec_prod :
    (X.prod Y).spec = X.spec.prod Y.spec := rfl

lemma spec_bc (f : R →+* S) :
    (X.bc f).spec = X.spec.bc f := rfl

namespace NatHom

lemma spec_bc (u : X ⟶ Y) (f : R →+* S) :
    (u.bc f).spec = u.spec.bc f := rfl

/-- Compatibility with `bcMap`. Due to expected-type elaboration,
we put an explicit type on the right. -/
lemma spec_bcMap {f : R →+* S} {g : R →+* T}
    (u : X.bc f ⟶ Y.bc f) (i : S →+* T) (h : i.comp f = g) :
    (u.bcMap i h).spec =
      u.spec.bcMap (A := X.spec) (B := Y.spec) (f := f) i h := by
  subst g
  rfl

variable [Algebra R S] [Algebra R T]

/-- `u.spec` labeled as an element of the specification `HomOver`. -/
abbrev specOver (u : X.HomOver Y S) : X.spec.HomOver Y.spec S := u.spec

lemma spec_mapOver (u : X.HomOver Y S) (i : S →ₐ[R] T) :
    (u.mapOver i).specOver = u.specOver.mapOver i :=
  spec_bcMap _ _ _

lemma spec_gal (u : X.HomOver Y S) (σ : S ≃ₐ[R] S) :
    (u.gal σ).specOver = u.specOver.gal σ :=
  spec_mapOver _ _

end NatHom
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
