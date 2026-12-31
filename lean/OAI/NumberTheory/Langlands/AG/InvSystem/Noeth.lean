module

public import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.AG.InvSystem.SpreadLocal
import Mathlib.RingTheory.Smooth.NoetherianDescent

/-! # Noetherian models of affines -/

noncomputable section
open TensorProduct

namespace OAI.NumberTheory.Langlands.AG.InvSystem

@[expose] public def AlgModels (P : RingProperty) : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B],
    P (algebraMap A B) →
    ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S) (_ : Algebra R A) (_ : Algebra R S),
      Algebra.FiniteType ℤ R ∧ Algebra.FinitePresentation R S ∧
      P (algebraMap R S) ∧ Nonempty (B ≃ₐ[A] A ⊗[R] S)

namespace AlgModels

open Langlands

variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B]

public lemma smooth : AlgModels RingHom.Smooth := by
  intro A B _ _ _ _ h
  have := RingHom.smooth_algebraMap.mp h
  obtain ⟨R, S, _, _, fg, h', e⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ A B
  exact ⟨R, S, _, _, _, _, R.fg_iff_finiteType.mp fg, inferInstance,
    RingHom.smooth_algebraMap.mpr h', e⟩

public lemma etale : AlgModels RingHom.Etale := by
  intro A B _ _ _ _ h
  have := RingHom.etale_algebraMap.mp h
  obtain ⟨R, S, _, _, fg, h', e⟩ := Algebra.Etale.exists_subalgebra_fg ℤ A B
  exact ⟨R, S, _, _, _, _, R.fg_iff_finiteType.mp fg, inferInstance,
    RingHom.etale_algebraMap.mpr h', e⟩

public lemma fp : AlgModels RingHom.FinitePresentation := by
  intro A B _ _ _ _ _
  let p := Algebra.Presentation.ofFinitePresentation A B
  exact ⟨p.Core, p.ModelOfHasCoeffs p.Core, _, _, _, _, inferInstance, inferInstance,
    RingHom.finitePresentation_algebraMap.mpr inferInstance,
    ⟨(p.tensorModelOfHasCoeffsEquiv p.Core).symm⟩⟩

private lemma noGen (h : Function.Surjective (algebraMap A B)) :
    ∃ n, Nonempty (Algebra.Presentation A B PEmpty.{1} (Fin n)) := by
  let g : Algebra.Generators A B PEmpty.{1} := .ofSurjectiveAlgebraMap h
  obtain ⟨_, _, e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    g.fg_ker_of_finitePresentation
  exact ⟨_, ⟨⟨g, _, e⟩⟩⟩

private lemma quotient_surj {R : Type} [CommRing R] (I : Ideal (MvPolynomial PEmpty.{1} R)) :
    Function.Surjective (algebraMap R (MvPolynomial PEmpty.{1} R ⧸ I)) := by
  rintro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  let e := MvPolynomial.isEmptyAlgEquiv R PEmpty.{1}
  refine ⟨e p, congrArg (Ideal.Quotient.mk I) (?_ : algebraMap R _ (e p) = p)⟩
  exact e.injective (e.commutes _)

public lemma surjective : AlgModels (fun f => Function.Surjective f) := by
  intro A B _ _ _ _ h
  obtain ⟨_, ⟨p⟩⟩ := noGen A B h
  exact ⟨p.Core, p.ModelOfHasCoeffs p.Core, _, _, _, _, inferInstance, inferInstance,
    quotient_surj _, ⟨(p.tensorModelOfHasCoeffsEquiv p.Core).symm⟩⟩

open _root_.CategoryTheory Limits

variable {P : RingProperty}

open CommRingCat

private abbrev zeta (R : CommRingCat.{0}) : CommRingCat.of ℤ ⟶ R :=
  ofHom (algebraMap ℤ R)

private lemma abs_model (h : AlgModels P) {X Y : CommRingCat.{0}} (f : X ⟶ Y)
    (hf : f.hom.FinitePresentation) (hp : P f.hom) :
    ∃ (R S : CommRingCat.{0}) (a : R ⟶ X) (b : S ⟶ Y) (g : R ⟶ S),
      IsPushout a g f b ∧ (zeta R).hom.FinitePresentation ∧
      g.hom.FinitePresentation ∧ P g.hom := by
  let := f.hom.toAlgebra
  have : Algebra.FinitePresentation X Y := RingHom.finitePresentation_algebraMap.mp hf
  obtain ⟨R, S, _, _, _, _, fr, fs, pg, ⟨e⟩⟩ := h X Y hp
  let i := e.symm.toRingEquiv.toCommRingCatIso
  refine ⟨CommRingCat.of R, CommRingCat.of S, ofHom (algebraMap R X),
    ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ i.hom,
    ofHom (algebraMap R S), ?_,
    RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp fr),
    RingHom.finitePresentation_algebraMap.mpr fs, pg⟩
  refine (isPushout_tensorProduct R X S).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) i
    (by simp) (by simp) ?_ (by simp)
  ext t
  exact e.symm.commutes t

private lemma move_cr (P : RingProperty) [StableRingProperty P]
    {W X Y Z : CommRingCat.{0}} {a : W ⟶ X} {b : Y ⟶ Z} {f : W ⟶ Y} {g : X ⟶ Z}
    (sq : IsPushout a f g b) (hp : P f.hom) : P g.hom :=
  have : (RingHom.toMorphismProperty P).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      StableRingProperty.isStableUnderBaseChange
  MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty P) sq hp

private lemma rel_model (h : AlgModels P) [StableRingProperty P]
    {k X Y : CommRingCat.{0}} (x : k ⟶ X) (f : X ⟶ Y)
    (hf : f.hom.FinitePresentation) (hp : P f.hom) :
    ∃ (R S : CommRingCat.{0}) (t : k ⟶ R) (a : R ⟶ X) (b : S ⟶ Y) (g : R ⟶ S),
      t ≫ a = x ∧ IsPushout a g f b ∧ t.hom.FinitePresentation ∧
      g.hom.FinitePresentation ∧ P g.hom := by
  obtain ⟨R, _, a, b, g, m, fr, fg, pg⟩ := abs_model h f hf hp
  have p := IsPushout.of_hasPushout (zeta k) (zeta R)
  obtain ⟨a', e, rfl⟩ := p.exists_desc x a (by ext; simp)
  have q := IsPushout.of_hasPushout (pushout.inr (zeta k) (zeta R)) g
  obtain ⟨b', e', rfl⟩ := q.exists_desc (a' ≫ f) b (by rw [← Category.assoc, m.w])
  exact ⟨_, _, _, _, _, _, e, .of_left m e'.symm q,
    move_cr RingHom.FinitePresentation p fr,
    move_cr RingHom.FinitePresentation q fg, move_cr P q pg⟩

public lemma model (h : AlgModels P) [StableRingProperty P]
    {k : Type} [CommRing k] {X Y : CommAlgCat.{0} k} (f : X ⟶ Y)
    (hf : f.hom.toRingHom.FinitePresentation) (hp : P.holds f) :
    ∃ (R S : CommAlgCat.{0} k) (a : R ⟶ X) (b : S ⟶ Y) (g : R ⟶ S),
      IsPushout a g f b ∧ (algebraMap k R).FinitePresentation ∧
      g.hom.toRingHom.FinitePresentation ∧ P.holds g := by
  obtain ⟨R, S, t, a, b, g, e, m, fr, fg, pg⟩ :=
    rel_model h (ofHom (algebraMap k X)) (toCR f) hf hp
  let := t.hom.toAlgebra
  let := (t ≫ g).hom.toAlgebra
  refine ⟨CommAlgCat.of k R, CommAlgCat.of k S,
    CommAlgCat.ofHom {a.hom with commutes' := fun x => congrArg (· x) e},
    CommAlgCat.ofHom {b.hom with commutes' := ?_},
    CommAlgCat.ofHom {g.hom with commutes' := fun _ => rfl},
    isPushout_cr.mpr m, fr, fg, pg⟩
  intro x
  change ((t ≫ g) ≫ b) x = _
  rw [Category.assoc, ← m.w, ← Category.assoc, e]
  exact f.hom.commutes _

open Space

variable {k : Type} [CommRing k]

public lemma families (h : AlgModels P) [StableRingProperty P]
    (Q : MorProp k) [BaseStable Q]
    (eq : ∀ ⦃X Y : CommAlgCat.{0} k⦄ (φ : Y ⟶ X), φ.hom.toRingHom.FinitePresentation →
      (Q (Spec.map φ) ↔ P.holds φ)) :
    Families Q := by
  rintro _ _ ⟨X, ⟨x⟩⟩ ⟨Y, ⟨y⟩⟩ f hf hq
  obtain ⟨φ, e⟩ := Spec.map_surjective (x.hom ≫ f ≫ y.inv)
  have sq : IsPullback x.hom (Spec.map φ) f y.hom :=
    .of_horiz_isIso ⟨by simp [e]⟩
  have fp := (finitePresentation_spec _).mp (hf.base sq)
  obtain ⟨R, _, _, _, g, m, fr, fg, pg⟩ := h.model φ fp
    ((eq _ fp).mp (BaseStable.base (P := Q) hq sq))
  have t : IsPullback x.inv f (Spec.map φ) y.inv :=
    .of_horiz_isIso ⟨by simp [e]⟩
  refine ⟨_, _, _, _, _, t.paste_horiz m.flip.spec, ?_,
    (finitePresentation_spec _).mpr fg, (eq _ fg).mpr pg⟩
  exact (((finitePresentation_spec (fromBase R)).mpr fr).comp
    (.of_isIso (ptIso k).inv)).1

public lemma families_locally (h : AlgModels P) [LocalRingProperty P] :
    Families (Locally (k := k) P) :=
  h.families _ (fun _ _ _ _ => locally_spec)

end AlgModels

public theorem spreadLaw [AffineLimitLaw]
    [∀ {k : Type} [CommRing k], TargetLocal (k := k) Affine]
    [∀ {k : Type} [CommRing k], TargetLocal (k := k) ClosedImm] : AffineSpreadLaw := by
  have closed {k : Type} [CommRing k] : Spreads k ClosedImm :=
    (AlgModels.surjective.families ClosedImm (fun _ _ φ _ => closedImm_spec φ)).spreads_target _
      (fun _ _ _ h => h.affine)
  exact {
    isIso := by
      intro _ _
      exact spreads_isIso
    affine := by
      intro _ _
      exact (AlgModels.fp.families Affine (fun _ _ φ hf =>
          iff_of_true (affine_spec φ) hf)).spreads_target _ (fun _ _ _ h => h)
    openImm := by
      intro _ _
      exact spreads_open
    closedImm := by
      intro _ _
      exact closed
    separated := by
      intro _ _
      exact spreads_separated closed
    smooth := by
      intro _ _
      exact AlgModels.smooth.families_locally.spreads_locally _
    etale := by
      intro _ _
      exact AlgModels.etale.families_locally.spreads_locally _
    descend := by
      intro _ _ _ _ _ _ _ _ _ h _ _ hg _ hp hpg
      apply hp.descends h _ hpg
      obtain ⟨_, _, _, _, m, f, -⟩ := AlgModels.fp.families_locally.desc _ h hg hg.1
      exact ⟨_, _, _, _, m, f, trivial⟩
  }

end OAI.NumberTheory.Langlands.AG.InvSystem
