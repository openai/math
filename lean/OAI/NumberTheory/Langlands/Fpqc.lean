module

public import OAI.NumberTheory.Langlands.AG.SpaceZariski
public import OAI.NumberTheory.Langlands.AG.SpaceOpen
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-! # Zariski and fpqc covers -/

@[expose] public section
open CategoryTheory
noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

open Limits
variable {D : CommAlgCat.{0} k} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

lemma _root_.OAI.NumberTheory.Langlands.CategoryTheory.IsPushout.spec (h : IsPushout f g i j) :
    IsPullback (Spec.map i) (Spec.map j) (Spec.map f) (Spec.map g) :=
  Space.isPullback_of_app (congrArg Spec.map h.w)
    (fun _ _ _ => h.hom_ext)
    (fun _ _ _ w => h.exists_desc _ _ w)

lemma _root_.OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.of_spec
    (h : IsPullback (Spec.map i) (Spec.map j) (Spec.map f) (Spec.map g)) :
    IsPushout f g i j :=
  IsPushout.mk' (h.w_app (𝟙 D)) (fun _ _ _ => h.app_ext) (fun _ => h.exists_app)

abbrev toCR {A B : CommAlgCat.{0} k} (f : A ⟶ B) :
    CommRingCat.of A ⟶ CommRingCat.of B :=
  CommRingCat.ofHom f.hom.toRingHom

lemma isPushout_cr :
    IsPushout f g i j ↔ IsPushout (toCR f) (toCR g) (toCR i) (toCR j) := by
  let F : CommAlgCat.{0} k ⥤ CommRingCat.{0} :=
    (commAlgCatEquivUnder (.of k)).functor ⋙ Under.forget _
  constructor
  · exact fun h => h.map F
  · intro h
    exact .of_map F (F.map_injective h.w) h

lemma _root_.OAI.NumberTheory.Langlands.CategoryTheory.IsPushout.cr (h : IsPushout f g i j) :
    IsPushout (toCR f) (toCR g) (toCR i) (toCR j) :=
  isPushout_cr.mp h

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

open Space

/-- Family jointly surjective for the Zariski topology. -/
def ZarJoint {ι : Type*} {Y : ι → Space k} {X : Space k}
    (f : ∀ i, Y i ⟶ X) : Prop :=
  ∀ ⦃A⦄ (x : X A), ZLocal A fun φ => ∃ i y, (f i).app y = X.map φ x

section
variable {W X Y : Space k} {ι : Type*} {Z : ι → Space k}
variable {f : ∀ i, Z i ⟶ X}

lemma ZarJoint.pt (h : ZarJoint f) (t : X.Pt) :
    ∃ i z, ptMap (f i) z = t := by
  induction t with | point _ x p =>
  obtain ⟨_, φ, q, rfl, i, z, hz⟩ := (h x p).exists_prime
  exact ⟨i, point z q, by rw [ptMap_point, hz, point_map]⟩

lemma ZarJoint.base (h : ZarJoint f) {g : Y ⟶ X} {P : ι → Space k}
    {a : ∀ i, P i ⟶ Z i} {b : ∀ i, P i ⟶ Y}
    (sq : ∀ i, IsPullback (a i) (b i) (f i) g) :
    ZarJoint b := by
  intro A y
  refine (h (g.app y)).mono ?_
  rintro B φ ⟨i, z, e⟩
  rw [← g.naturality] at e
  obtain ⟨t, _, ht⟩ := (sq i).exists_app _ _ e
  exact ⟨i, t, ht⟩

lemma ZarJoint.refine {J : Type*} {U : J → Space k} {g : ∀ j, U j ⟶ X}
    (h : ZarJoint f)
    (H : ∀ i ⦃A⦄ (z : Z i A),
      ZLocal A (fun φ => ∃ j u, (g j).app u = X.map φ ((f i).app z))) :
    ZarJoint g := by
  intro A x
  apply (h x).bind
  rintro B φ ⟨i, z, e⟩
  simpa only [e, X.map_comp] using H i z

lemma ZarJoint.comp (h : ZarJoint f)
    {J : ι → Type*} {U : ∀ i, J i → Space k}
    {g : ∀ i j, U i j ⟶ Z i}
    (k : ∀ i, ZarJoint (g i)) :
    ZarJoint (fun ij : Σ i, J i => g ij.1 ij.2 ≫ f ij.1) := by
  refine h.refine fun i A z => (k i z).mono ?_
  rintro B φ ⟨j, u, hu⟩
  exact ⟨⟨i, j⟩, u, by simp [hu]⟩

lemma ZarSurj.joint {f : Y ⟶ X} (h : ZarSurj f) :
    ZarJoint (fun _ : Unit => f) :=
  fun _ x => (h x).mono fun _ hx => ⟨(), hx⟩

end

variable {X Y : Space k} {ι : Type*} {Z : ι → Space k}
variable {f : ∀ i, Z i ⟶ X}

lemma ZarJoint.of_open (open_ : ∀ i, OpenImm (f i))
    (cover : ∀ x : X.Pt, ∃ i, x ∈ Set.range (ptMap (f i))) :
    ZarJoint f := by
  intro A x p
  obtain ⟨i, h⟩ := cover (point x p)
  exact ((open_ i).near h).mono fun φ h => ⟨i, h⟩

lemma ZarJoint.hom_ext (h : ZarJoint f) [ZariskiSep Y]
    {g g' : X ⟶ Y} (e : ∀ i, f i ≫ g = f i ≫ g') :
    g = g' := by
  refine Space.hom_ext fun A x => LocEq.eq ((h x).mono ?_)
  rintro B φ ⟨i, z, hz⟩
  rw [← g.naturality, ← g'.naturality, ← hz]
  exact congrArg (·.app z) (e i)

lemma ZarJoint.exists_desc (h : ZarJoint f) [Zariski Y]
    (g : ∀ i, Z i ⟶ Y)
    (agree : ∀ i j ⦃A⦄ (z : Z i A) (z' : Z j A), (f i).app z = (f j).app z' →
      (g i).app z = (g j).app z') :
    ∃ t : X ⟶ Y, ∀ i, f i ≫ t = g i := by
  refine Exists.imp ?_ (Zariski.exists_hom (X := X) (Y := Y)
    (fun x y => ∃ i z, (f i).app z = x ∧ (g i).app z = y) ?_ ?_ ?_)
  · exact fun t ht i => Space.hom_ext fun _ z => ht _ _ ⟨i, z, rfl, rfl⟩
  · rintro A B φ _ _ ⟨i, z, rfl, rfl⟩
    exact ⟨i, _, (f i).naturality φ z, (g i).naturality φ z⟩
  · rintro _ _ _ _ ⟨i, z, rfl, rfl⟩ ⟨j, w, e, rfl⟩
    exact agree i j z w e.symm
  · intro _ x
    refine (h x).mono ?_
    rintro _ _ ⟨i, z, e⟩
    exact ⟨_, i, z, e, rfl⟩

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

/-- A finite flat covering family of morphisms of affines. -/
structure FlatCover (A : CommAlgCat.{0} k) where
  I : Type
  [finite : Finite I]
  B : I → CommAlgCat.{0} k
  f : ∀ i, A ⟶ B i
  flat : ∀ i, (f i).hom.toRingHom.Flat
  cover (p : PrimeSpectrum A) : ∃ i q, primeMap (f i) q = p

attribute [instance] FlatCover.finite

/-- Like `ZLocal`, for the fpqc topology. The predicate needn't be functorial. -/
def FLocal (A : CommAlgCat.{0} k) (P : ∀ {B}, (A ⟶ B) → Prop) : Prop :=
  ∃ c : FlatCover A, ∀ i ⦃D⦄ (φ : c.B i ⟶ D), P (c.f i ≫ φ)

/-- A family is jointly surjective for the fpqc topology; not necessarily flat! -/
def FpqcJoint {ι : Type*} {Y : ι → Space k} {X : Space k}
    (f : ∀ i, Y i ⟶ X) : Prop :=
  ∀ ⦃A⦄ (x : X A), FLocal A fun φ => ∃ i y, (f i).app y = X.map φ x

/-- Surjective for the fpqc topology; not necessarily flat! -/
def FpqcSurj {X Y : Space k} (f : Y ⟶ X) : Prop :=
  ∀ ⦃A⦄ (x : X A), FLocal A fun φ => ∃ y, f.app y = X.map φ x

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

open Limits Space
variable {D : CommAlgCat.{0} k} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

lemma _root_.OAI.NumberTheory.Langlands.CategoryTheory.IsPushout.exists_prime (sq : IsPushout f g i j)
    {p q} (h : primeMap f p = primeMap g q) :
    ∃ r, primeMap i r = p ∧ primeMap j r = q := by
  obtain ⟨t, e, e'⟩ := sq.spec.exists_pt ((ptSpec B).symm p) ((ptSpec C).symm q)
    (by rw [ptMap_ptSpec_symm, ptMap_ptSpec_symm, h])
  exact ⟨ptSpec D t, by rw [← ptSpec_ptMap, e, Homeomorph.apply_symm_apply],
    by rw [← ptSpec_ptMap, e', Homeomorph.apply_symm_apply]⟩

lemma _root_.OAI.NumberTheory.Langlands.CategoryTheory.IsPushout.ring_flat (sq : IsPushout f g i j)
    (hf : f.hom.toRingHom.Flat) : j.hom.toRingHom.Flat :=
  MorphismProperty.of_isPushout (P := CommRingCat.flat) sq.cr.flip hf

def FlatCover.base (c : FlatCover A) (g : A ⟶ C) : FlatCover C where
  I := c.I
  B i := pushout (c.f i) g
  f i := pushout.inr _ _
  flat i := (IsPushout.of_hasPushout _ _).ring_flat (c.flat i)
  cover p := by
    obtain ⟨i, q, h⟩ := c.cover (primeMap g p)
    obtain ⟨r, _, e⟩ := (IsPushout.of_hasPushout _ _).exists_prime h
    exact ⟨i, r, e⟩

def FlatCover.bind (c : FlatCover A) (d : ∀ i, FlatCover (c.B i)) : FlatCover A where
  I := Σ i, (d i).I
  B i := (d i.1).B i.2
  f i := c.f i.1 ≫ (d i.1).f i.2
  flat i := (c.flat i.1).comp ((d i.1).flat i.2)
  cover p := by
    obtain ⟨i, q, rfl⟩ := c.cover p
    obtain ⟨j, r, rfl⟩ := (d i).cover q
    exact ⟨⟨i, j⟩, r, rfl⟩

namespace FLocal

variable {P Q : ∀ {B}, (A ⟶ B) → Prop}

lemma of_forall (h : ∀ {B} (φ : A ⟶ B), P φ) : FLocal A P :=
  ⟨{ I := Unit
     B := fun _ => A
     f := fun _ => 𝟙 _
     flat := fun _ => RingHom.Flat.id _
     cover := fun p => ⟨(), p, rfl⟩ },
    fun _ _ _ => h _⟩

lemma mono (h : FLocal A P) (f : ∀ {B} (φ : A ⟶ B), P φ → Q φ) : FLocal A Q :=
  h.imp fun _ hc i _ φ => f _ (hc i φ)

lemma base (h : FLocal A P) (g : A ⟶ C) :
    FLocal C (fun ψ => P (g ≫ ψ)) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.base g, fun i _ ψ => ?_⟩
  change P (g ≫ pushout.inr (c.f i) g ≫ ψ)
  erw [← pushout.condition_assoc]
  exact hc i _

lemma exists_cover (h : FLocal A P) : ∃ c : FlatCover A, ∀ i, P (c.f i) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun i => hc i (𝟙 _)⟩

lemma exists_flat (h : FLocal A P) (p : PrimeSpectrum A) :
    ∃ (B : _) (φ : A ⟶ B) (q : _), primeMap φ q = p ∧ φ.hom.toRingHom.Flat ∧ P φ := by
  obtain ⟨c, hc⟩ := h.exists_cover
  obtain ⟨i, q, rfl⟩ := c.cover p
  exact ⟨_, c.f i, q, rfl, c.flat i, hc i⟩

lemma bind (h : FLocal A P)
    (f : ∀ {B} (φ : A ⟶ B), P φ → FLocal B (fun ψ => Q (φ ≫ ψ))) :
    FLocal A Q := by
  obtain ⟨c, hc⟩ := h.exists_cover
  choose d hd using fun i => f (c.f i) (hc i)
  exact ⟨c.bind d, fun i _ ψ => hd i.1 i.2 ψ⟩

lemma and (h : FLocal A P) (k : FLocal A Q) :
    FLocal A (fun φ => P φ ∧ Q φ) := by
  obtain ⟨c, h⟩ := h
  choose d hd using fun i => k.base (c.f i)
  exact ⟨c.bind d, fun i _ ψ => ⟨h i.1 ((d i.1).f i.2 ≫ ψ), hd i.1 i.2 ψ⟩⟩

lemma all {ι : Type*} [Finite ι] {R : ι → ∀ {B}, (A ⟶ B) → Prop}
    (h : ∀ i, FLocal A (R i)) : FLocal A (fun φ => ∀ i, R i φ) := by
  have H (s : Set ι) (hs : s.Finite) : FLocal A (fun φ => ∀ i ∈ s, R i φ) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact .of_forall fun _ _ hi => hi.elim
    | @insert i s _ _ ih =>
      exact ((h i).and ih).mono fun φ hh => Set.forall_mem_insert.2 hh
  exact (H _ Set.finite_univ).mono fun _ h i => h i trivial

end FLocal

section
variable {W X Y : Space k} {ι : Type*} {Z : ι → Space k}
variable {f : ∀ i, Z i ⟶ X}

lemma FpqcJoint.pt (h : FpqcJoint f) (t : X.Pt) :
    ∃ i z, ptMap (f i) z = t := by
  induction t with | point _ x p =>
  obtain ⟨_, φ, q, rfl, _, i, z, hz⟩ := (h x).exists_flat p
  exact ⟨i, point z q, by rw [ptMap_point, hz, point_map]⟩

lemma FpqcJoint.base (h : FpqcJoint f) {g : Y ⟶ X} {P : ι → Space k}
    {a : ∀ i, P i ⟶ Z i} {b : ∀ i, P i ⟶ Y}
    (sq : ∀ i, IsPullback (a i) (b i) (f i) g) :
    FpqcJoint b := by
  intro A y
  refine (h (g.app y)).mono ?_
  rintro B φ ⟨i, z, e⟩
  rw [← g.naturality] at e
  obtain ⟨t, _, ht⟩ := (sq i).exists_app _ _ e
  exact ⟨i, t, ht⟩

lemma FpqcJoint.refine {J : Type*} {U : J → Space k} {g : ∀ j, U j ⟶ X}
    (h : FpqcJoint f)
    (H : ∀ i ⦃A⦄ (z : Z i A),
      FLocal A (fun φ => ∃ j u, (g j).app u = X.map φ ((f i).app z))) :
    FpqcJoint g := by
  intro A x
  apply (h x).bind
  rintro B φ ⟨i, z, e⟩
  simpa only [e, X.map_comp] using H i z

lemma FpqcJoint.comp (h : FpqcJoint f)
    {J : ι → Type*} {U : ∀ i, J i → Space k}
    {g : ∀ i j, U i j ⟶ Z i}
    (k : ∀ i, FpqcJoint (g i)) :
    FpqcJoint (fun ij : Σ i, J i => g ij.1 ij.2 ≫ f ij.1) := by
  refine h.refine fun i A z => (k i z).mono ?_
  rintro B φ ⟨j, u, hu⟩
  exact ⟨⟨i, j⟩, u, by simp [hu]⟩

lemma FpqcSurj.joint {f : Y ⟶ X} (h : FpqcSurj f) :
    FpqcJoint (fun _ : Unit => f) :=
  fun _ x => (h x).mono fun _ hx => ⟨(), hx⟩

end

section
variable {W X Y Z : Space k}

lemma FpqcSurj.pt {f : X ⟶ Y} (h : FpqcSurj f) :
    Function.Surjective (ptMap f) := fun y => (h.joint.pt y).choose_spec

lemma FpqcSurj.base {f : X ⟶ Z} (h : FpqcSurj f) {g : Y ⟶ Z}
    {a : W ⟶ X} {b : W ⟶ Y} (sq : IsPullback a b f g) :
    FpqcSurj b :=
  fun _ y => (h.joint.base (fun _ => sq) y).mono fun _ h => h.choose_spec

lemma FpqcSurj.comp {f : X ⟶ Y} {g : Y ⟶ Z} (h : FpqcSurj f) (k : FpqcSurj g) :
    FpqcSurj (f ≫ g) :=
  fun _ z => (k.joint.comp (fun _ => h.joint) z).mono fun _ h => h.choose_spec

lemma FlatCover.joint (c : FlatCover A) :
    FpqcJoint (fun i => Spec.map (c.f i)) := by
  have H : FLocal A (fun φ => ∃ i x, (Spec.map (c.f i)).app x = φ) :=
    ⟨c, fun i _ φ => ⟨i, φ, rfl⟩⟩
  exact fun _ g => H.base g

end

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

open PrimeSpectrum

lemma span_top_iff {R : Type*} [CommRing R] {S : Set R} :
    Ideal.span S = ⊤ ↔ ∀ p : PrimeSpectrum R, ∃ s ∈ S, s ∉ p.asIdeal := by
  constructor
  · intro h p
    by_contra! c
    exact p.isPrime.ne_top (top_unique (by rw [← h]; exact Ideal.span_le.mpr c))
  · intro h
    by_contra c
    obtain ⟨p, hp, e⟩ := Ideal.exists_le_maximal _ c
    obtain ⟨s, hs, hs'⟩ := h ⟨p, hp.isPrime⟩
    exact hs' (e (Ideal.subset_span hs))

variable {P : ∀ {B}, (A ⟶ B) → Prop}

lemma ZLocal.exists_finset (h : ZLocal A P) :
    ∃ S : Finset A, Ideal.span (S : Set A) = ⊤ ∧
      ∀ s ∈ S, ∀ ⦃B⦄ (φ : A ⟶ B), IsUnit (φ s) → P φ := by
  let S := {s : A | ∀ ⦃B⦄ (φ : A ⟶ B), IsUnit (φ s) → P φ}
  have : Ideal.span S = ⊤ := span_top_iff.mpr fun p => by
    obtain ⟨s, hs, hs'⟩ := h p
    exact ⟨s, hs', hs⟩
  obtain ⟨T, hT, e⟩ := (Ideal.span_eq_top_iff_finite _).mp this
  exact ⟨T, e, fun _ hs => hT hs⟩

lemma ZLocal.exists_away (h : ZLocal A P) :
    ∃ S : Finset A, Ideal.span (S : Set A) = ⊤ ∧ ∀ s ∈ S, P (toAway s) := by
  obtain ⟨S, hS, H⟩ := h.exists_finset
  exact ⟨S, hS, fun s hs => H s hs _ (isUnit_toAway s)⟩

lemma flat_toLoc (S : Submonoid A) : (toLoc S).hom.toRingHom.Flat :=
  RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (LocAlg S) S)

lemma flat_toAway (s : A) : (toAway s).hom.toRingHom.Flat := flat_toLoc _

lemma ZLocal.fpqc (h : ZLocal A P) : FLocal A P := by
  obtain ⟨S, hS, H⟩ := h.exists_finset
  let c : FlatCover A := {
    I := S
    B := fun s => AwayAlg s.val
    f := fun s => toAway s.val
    flat := fun s => flat_toAway s.val
    cover := fun p => by
      obtain ⟨s, hs, hp⟩ := span_top_iff.mp hS p
      exact ⟨⟨s, hs⟩, exists_primeMap_toAway hp⟩
  }
  exact ⟨c, fun s _ φ => H s.val s.property _ (isUnit_comp_toAway _ φ)⟩

variable {X Y : Space k} {ι : Type*} {Z : ι → Space k}

lemma ZarJoint.fpqc {f : ∀ i, Z i ⟶ X} (h : ZarJoint f) :
    FpqcJoint f := fun _ x => (h x).fpqc

lemma ZarSurj.fpqc {f : X ⟶ Y} (h : ZarSurj f) :
    FpqcSurj f := fun _ x => (h x).fpqc

end OAI.NumberTheory.Langlands.AG
