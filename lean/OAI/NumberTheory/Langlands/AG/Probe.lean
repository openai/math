module

public import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
public import OAI.NumberTheory.Langlands.AG.Locally
public import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Probing immersions by finitely many functions

Parametrized to allow perfect geometry.
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space QC

variable {k : Type} [CommRing k] {X Y Z : Space k}

@[expose] def HasProbe (f : X ⟶ Y) (D : Space k → Prop) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (s : ι → (unit X).Sec),
    ∀ ⦃T V : Space k⦄ (j : T ⟶ X) (a : T ⟶ V) (b : V ⟶ Y),
      OpenImm j → IsAffine V → D V → a ≫ b = j ≫ f →
      (∀ i, ∃ t : (unit V).Sec, (s i).pull j = t.pull a) → Immersion a

lemma HasProbe.of_comp {f : X ⟶ Y} {g : Y ⟶ Z} {D} (h : HasProbe (f ≫ g) D) :
    HasProbe f D := by
  obtain ⟨ι, hι, s, hs⟩ := h
  refine ⟨ι, hι, s, fun _ _ j a b hj hv hd he => hs j a (b ≫ g) hj hv hd ?_⟩
  rw [← Category.assoc, he, Category.assoc]

variable {A B : CommAlgCat.{0} k} {ι : Type}

lemma hasProbe_affSpace [Finite ι] {i : X ⟶ AffSpace Y ι} (hi : Immersion i) (D) :
    HasProbe (i ≫ AffSpace.π _ _) D := by
  refine ⟨ι, inferInstance, fun l => (AffSpace.coord _ l).pull i, ?_⟩
  intro T V j a b hj hv _ he h
  choose t ht using h
  let p := AffSpace.lift b t
  have he' : j ≫ i = a ≫ p :=
    AffSpace.hom_ext (by rwa [Category.assoc, Category.assoc, eq_comm]) (fun l => ht l)
  have := hv.qcSepScheme
  have hs : Separated (p ≫ toPt _) := QcSepScheme.sep V
  exact Immersion.of_comp (g := p) (he' ▸ hj.immersion.comp hi) hs.of_comp

lemma exists_affSpace_closed {f : X ⟶ Spec A}
    (hf : LocallyFiniteType f) (hx : IsAffine X) :
    ∃ (ι : Type) (_ : Finite ι) (i : X ⟶ AffSpace (Spec A) ι),
      ClosedImm i ∧ i ≫ AffSpace.π _ _ = f := by
  obtain ⟨B, ⟨e⟩⟩ := hx
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.hom ≫ f)
  have hm : LocallyFiniteType (Spec.map φ) :=
    hφ.symm ▸ ((OpenImm.of_isIso e.hom).locally _).comp hf
  let : Algebra A B := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.hom.commutes x).symm
  have hft : Algebra.FiniteType A B := hm.spec
  obtain ⟨ι, _, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp hft
  let ψ : AffSpace.Poly A ι ⟶ B := CommAlgCat.ofHom (g.restrictScalars k)
  have hc : ClosedImm (Spec.map ψ) := (affineWith_spec ψ).mpr hg
  have ht : AffSpace.polyMap A ι ≫ ψ = φ := by
    apply CommAlgCat.hom_ext
    exact AlgHom.ext g.commutes
  refine ⟨ι, inferInstance, e.inv ≫ Spec.map ψ ≫ AffSpace.ofSpec _ _,
    (.of_isIso _ : ClosedImm _).comp (hc.comp (.of_isIso _)), ?_⟩
  rw [Category.assoc, Category.assoc, AffSpace.ofSpec_π, ← Spec.map_comp,
    ht, hφ, e.inv_hom_id_assoc]

lemma hasProbe_locallyFiniteType {f : X ⟶ Y}
    (hf : LocallyFiniteType f) (hx : IsAffine X) (hy : IsAffine Y) (D) :
    HasProbe f D := by
  obtain ⟨A, ⟨e⟩⟩ := hy
  obtain ⟨ι, _, i, hi, he⟩ :=
    exists_affSpace_closed (hf.comp ((OpenImm.of_isIso e.inv).locally _)) hx
  exact HasProbe.of_comp (g := e.inv) (he ▸ hasProbe_affSpace hi.immersion D)

end OAI.NumberTheory.Langlands.AG
