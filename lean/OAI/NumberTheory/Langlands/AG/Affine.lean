module

public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
public import OAI.NumberTheory.Langlands.AG.RingProperty
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Integral
import Mathlib.RingTheory.RingHom.Surjective

/-! # Affine morphisms and affine properties -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

variable {A B C : CommAlgCat.{0} k}

lemma Spec.map_injective :
    Function.Injective (Spec.map : (A ⟶ B) → _) :=
  fun _ _ e => congrArg (fun f => f.app (𝟙 B)) e

instance : BaseStable (k := k) Affine where
  base h sq := Relative.base h sq

lemma Affine.base {f : X ⟶ Z} (h : Affine f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) : Affine b :=
  BaseStable.base (P := Affine) h sq

lemma Affine.pb_snd {f : X ⟶ Z} (h : Affine f) (g : Y ⟶ Z) :
    Affine (pb.snd f g) :=
  h.base (pb.isPullback f g)

lemma Affine.pb_fst {f : X ⟶ Z} (h : Affine f) (g : Y ⟶ Z) :
    Affine (pb.fst g f) :=
  h.base (pb.isPullback g f).flip


lemma Affine.representable {f : X ⟶ Y} (h : Affine f) : Representable f :=
  fun _ _ _ _ _ sq => (h sq).scheme

lemma Affine.isAffine {f : X ⟶ Y} (h : Affine f) (hy : IsAffine Y) : IsAffine X := by
  obtain ⟨A, ⟨e⟩⟩ := hy
  have sq : IsPullback (𝟙 X) (f ≫ e.inv) f e.hom :=
    .of_horiz_isIso ⟨by simp⟩
  exact h sq

lemma IsAffine.affine (hx : IsAffine X) (hy : IsAffine Y) (f : X ⟶ Y) : Affine f :=
  fun _ _ _ _ _ sq => IsAffine.of_pullback sq hx (.spec _) hy

lemma affine_spec (φ : A ⟶ B) : Affine (Spec.map φ) :=
  (.spec _ : IsAffine _).affine (.spec _) _

lemma Affine.comp {f : X ⟶ Y} {g : Y ⟶ Z} (h : Affine f) (h' : Affine g) :
    Affine (f ≫ g) := by
  intro A T i b j sq
  exact (h.base (sq.of_bot' (pb.isPullback g j))).isAffine (h'.test j)

lemma Affine.of_isIso (f : X ⟶ Y) [IsIso f] : Affine f := by
  intro A T i b j sq
  have := sq.isIso_snd_of_isIso
  exact ⟨A, ⟨(asIso b).symm⟩⟩

instance : CompStable (k := k) Affine where
  id _ := Affine.of_isIso _
  comp := Affine.comp

lemma Affine.exists_sq {f : X ⟶ Y} (h : Affine f) (j : Spec A ⟶ Y) :
    ∃ (B : _) (φ : A ⟶ B) (i : Spec B ⟶ X), IsPullback i (Spec.map φ) f j := by
  obtain ⟨B, ⟨e⟩⟩ := h.test j
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.hom ≫ pb.snd f j)
  refine ⟨_, φ, e.hom ≫ pb.fst f j, ?_⟩
  rw [hφ]
  apply (pb.isPullback ..).of_iso e.symm (.refl _) (.refl _) (.refl _) <;> simp

variable {P : RingProperty}

instance : BaseStable (k := k) (AffineWith P) where
  base h sq := ⟨h.affine.base sq, fun _ _ _ _ _ sq' => h.ring (sq'.paste_horiz sq)⟩

lemma AffineWith.base {f : X ⟶ Z} (h : AffineWith P f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) : AffineWith P b :=
  BaseStable.base (P := AffineWith P) h sq

lemma AffineWith.pb_snd {f : X ⟶ Z} (h : AffineWith P f) (g : Y ⟶ Z) :
    AffineWith P (pb.snd f g) :=
  h.base (pb.isPullback f g)

lemma AffineWith.pb_fst {f : X ⟶ Z} (h : AffineWith P f) (g : Y ⟶ Z) :
    AffineWith P (pb.fst g f) :=
  h.base (pb.isPullback g f).flip


lemma AffineWith.representable {f : X ⟶ Y} (h : AffineWith P f) : Representable f :=
  h.affine.representable

lemma AffineWith.spec {φ : A ⟶ B} (h : AffineWith P (Spec.map φ)) :
    P.holds φ :=
  h.ring (.of_horiz_isIso (show CommSq (𝟙 _) _ _ (𝟙 _) from ⟨by simp⟩))

lemma AffineWith.of_test {f : X ⟶ Y}
    (h : ∀ {A} (j : Spec A ⟶ Y), AffineWith P (pb.snd f j)) : AffineWith P f := by
  refine ⟨Relative.of_pb fun j => (h j).affine, ?_⟩
  intro A B φ i j sq
  exact (BaseStable.factor (AffineWith P) (pb.isPullback _ _) (h j) sq
    (𝟙 _) (Category.id_comp _)).spec

variable [StableRingProperty P]

lemma affineWith_spec (φ : A ⟶ B) : AffineWith P (Spec.map φ) ↔ P.holds φ := by
  refine ⟨AffineWith.spec, fun h => ⟨affine_spec _, ?_⟩⟩
  intro C D ψ i j sq
  obtain ⟨a, rfl⟩ := Spec.map_surjective i
  obtain ⟨b, rfl⟩ := Spec.map_surjective j
  exact P.base sq.of_spec h

lemma AffineWith.of_sq {f : X ⟶ Y}
    (h : ∀ {A} (j : Spec A ⟶ Y),
      ∃ (B : _) (φ : A ⟶ B) (i : Spec B ⟶ X), IsPullback i (Spec.map φ) f j ∧ P.holds φ) :
    AffineWith P f := by
  apply of_test
  intro A j
  obtain ⟨B, φ, i, sq, hφ⟩ := h j
  exact BaseStable.factor (AffineWith P) sq ((affineWith_spec φ).mpr hφ)
    (pb.isPullback _ _) (𝟙 _) (Category.id_comp _)

lemma AffineWith.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : AffineWith P f) (hg : AffineWith P g) :
    AffineWith P (f ≫ g) := by
  apply of_sq
  intro A j
  obtain ⟨B, a, k, s⟩ := hg.affine.exists_sq j
  obtain ⟨C, b, i, t⟩ := hf.affine.exists_sq k
  exact ⟨_, a ≫ b, i, t.paste_vert s, P.comp (hg.ring s) (hf.ring t)⟩

instance : CompStable (k := k) (AffineWith P) where
  id X := by
    apply AffineWith.of_sq
    intro A j
    exact ⟨_, 𝟙 _, j, show IsPullback _ (𝟙 _) _ _ from .of_vert_isIso ⟨by simp⟩, P.id A⟩
  comp := AffineWith.comp

lemma AffineWith.of_isIso (f : X ⟶ Y) [IsIso f] : AffineWith P f :=
  BaseStable.of_iso (AffineWith P) _

instance : StableRingProperty RingHom.Finite :=
  ⟨RingHom.finite_containsIdentities,
    RingHom.finite_stableUnderComposition, RingHom.finite_isStableUnderBaseChange⟩

instance : StableRingProperty (fun f => Function.Surjective f) where
  containsIdentities := by intro R _ x; exact ⟨x, rfl⟩
  stableUnderComposition := RingHom.surjective_stableUnderComposition
  isStableUnderBaseChange := RingHom.surjective_isStableUnderBaseChange

instance : StableRingProperty RingHom.IsIntegral where
  containsIdentities := by intro R _; exact .of_finite (RingHom.Finite.id _)
  stableUnderComposition := RingHom.isIntegral_stableUnderComposition
  isStableUnderBaseChange := RingHom.isIntegral_isStableUnderBaseChange

lemma AffineWith.finiteMap {f : X ⟶ Y} (h : ClosedImm f) : FiniteMap f :=
  ⟨h.affine, fun _ _ _ _ _ sq => .of_surjective _ (h.ring sq)⟩

lemma AffineWith.integralMap {f : X ⟶ Y} (h : FiniteMap f) : IntegralMap f :=
  ⟨h.affine, fun _ _ _ _ _ sq => .of_finite (h.ring sq)⟩

lemma finiteMap_spec (φ : A ⟶ B) : FiniteMap (Spec.map φ) ↔ φ.hom.toRingHom.Finite :=
  affineWith_spec φ

lemma integralMap_spec (φ : A ⟶ B) : IntegralMap (Spec.map φ) ↔ φ.hom.toRingHom.IsIntegral :=
  affineWith_spec φ

lemma closedImm_spec (φ : A ⟶ B) : ClosedImm (Spec.map φ) ↔ Function.Surjective φ :=
  affineWith_spec φ

/-! Specialized wrappers to keep dot notation working. -/

lemma ClosedImm.base {f : X ⟶ Z} (h : ClosedImm f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) : ClosedImm b :=
  BaseStable.base (P := ClosedImm) h sq

lemma ClosedImm.pb_snd {f : X ⟶ Z} (h : ClosedImm f) (g : Y ⟶ Z) :
    ClosedImm (pb.snd f g) :=
  h.base (pb.isPullback f g)

lemma ClosedImm.pb_fst {f : X ⟶ Z} (h : ClosedImm f) (g : Y ⟶ Z) :
    ClosedImm (pb.fst g f) :=
  h.base (pb.isPullback g f).flip

lemma ClosedImm.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : ClosedImm f) (hg : ClosedImm g) : ClosedImm (f ≫ g) :=
  AffineWith.comp hf hg

lemma ClosedImm.of_isIso (f : X ⟶ Y) [IsIso f] : ClosedImm f :=
  AffineWith.of_isIso _

lemma FiniteMap.base {f : X ⟶ Z} (h : FiniteMap f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) : FiniteMap b :=
  BaseStable.base (P := FiniteMap) h sq

lemma FiniteMap.pb_snd {f : X ⟶ Z} (h : FiniteMap f) (g : Y ⟶ Z) :
    FiniteMap (pb.snd f g) :=
  h.base (pb.isPullback f g)

lemma FiniteMap.pb_fst {f : X ⟶ Z} (h : FiniteMap f) (g : Y ⟶ Z) :
    FiniteMap (pb.fst g f) :=
  h.base (pb.isPullback g f).flip

lemma FiniteMap.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : FiniteMap f) (hg : FiniteMap g) : FiniteMap (f ≫ g) :=
  AffineWith.comp hf hg

lemma FiniteMap.of_isIso (f : X ⟶ Y) [IsIso f] : FiniteMap f :=
  AffineWith.of_isIso _

lemma IntegralMap.base {f : X ⟶ Z} (h : IntegralMap f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) : IntegralMap b :=
  BaseStable.base (P := IntegralMap) h sq

lemma IntegralMap.pb_snd {f : X ⟶ Z} (h : IntegralMap f) (g : Y ⟶ Z) :
    IntegralMap (pb.snd f g) :=
  h.base (pb.isPullback f g)

lemma IntegralMap.pb_fst {f : X ⟶ Z} (h : IntegralMap f) (g : Y ⟶ Z) :
    IntegralMap (pb.fst g f) :=
  h.base (pb.isPullback g f).flip

lemma IntegralMap.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IntegralMap f) (hg : IntegralMap g) : IntegralMap (f ≫ g) :=
  AffineWith.comp hf hg

lemma IntegralMap.of_isIso (f : X ⟶ Y) [IsIso f] : IntegralMap f :=
  AffineWith.of_isIso _

end OAI.NumberTheory.Langlands.AG
