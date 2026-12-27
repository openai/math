module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NilPullback
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineDescent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# The finite étale condition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

/-- Finite étale, not required to have constant degree. -/
structure RingHom.IsEtCover (f : R →+* S) : Prop where
  finite : f.Finite
  etale : f.Etale

namespace BSD.Common.Sch.NatHom

variable {X Y Z P : Sch R}

/-- Finite étale, not required to have constant degree. -/
structure IsEtCover (u : X ⟶ Y) : Prop where
  finite : IsFinite u.scheme.left
  etale : Etale u.scheme.left

namespace IsEtCover

lemma of_isIso (u : X ⟶ Y) [IsIso u] : u.IsEtCover := by
  have := (isIso_scheme_iff u).mpr inferInstance
  exact ⟨inferInstance, inferInstance⟩

lemma comp {u : X ⟶ Y} {v : Y ⟶ Z} (hu : u.IsEtCover) (hv : v.IsEtCover) :
    (u ≫ v).IsEtCover := by
  obtain ⟨_,_⟩ := hu; obtain ⟨_,_⟩ := hv
  constructor <;> rw [scheme_comp, Over.comp_left] <;> infer_instance

lemma of_comp {u : X ⟶ Y} {v : Y ⟶ Z} (hu : (u ≫ v).IsEtCover) (hv : v.IsEtCover) :
    u.IsEtCover := by
  obtain ⟨h1,h2⟩ := hu; obtain ⟨_,_⟩ := hv
  rw [scheme_comp, Over.comp_left] at h1 h2
  exact ⟨IsFinite.of_comp _ v.scheme.left, Etale.of_comp _ v.scheme.left⟩

lemma bc {u : X ⟶ Y} (hu : u.IsEtCover) (a : R →+* S) :
    (u.bc a).IsEtCover :=
  ⟨prop_bc (@IsFinite) u hu.finite a, prop_bc (@Etale) u hu.etale a⟩

lemma of_ptPullback {u : X ⟶ Z} {v : Y ⟶ Z} {p : P ⟶ X} {q : P ⟶ Y}
    (hu : u.IsEtCover) (sq : PtPullback p q u v) : q.IsEtCover :=
  ⟨MorphismProperty.of_isPullback sq.scheme hu.finite,
    MorphismProperty.of_isPullback sq.scheme hu.etale⟩

end IsEtCover

lemma isEtCover_iff (u : X ⟶ Y) :
    u.IsEtCover ↔ IsFinite u.scheme.left ∧ Etale u.scheme.left :=
  ⟨fun h => ⟨h.finite, h.etale⟩, fun h => ⟨h.1, h.2⟩⟩

end BSD.Common.Sch.NatHom

namespace RingHom
open _root_.RingHom

lemma isEtCover_iff (f : R →+* S) : f.IsEtCover ↔ f.Finite ∧ f.Etale :=
  ⟨fun h => ⟨h.finite, h.etale⟩, fun h => ⟨h.1, h.2⟩⟩

lemma isEtCover_iff_spMap (f : R →+* S) :
    f.IsEtCover ↔ IsFinite (spMap f) ∧ AlgebraicGeometry.Etale (spMap f) := by
  rw [isEtCover_iff]
  exact and_congr (IsFinite.SpecMap_iff (CommRingCat.ofHom f)).symm
    (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale) (φ := CommRingCat.ofHom f)).symm

namespace IsEtCover

lemma comp {f : R →+* S} {g : S →+* T} (hg : g.IsEtCover) (hf : f.IsEtCover) :
    (g.comp f).IsEtCover := by
  rw [isEtCover_iff_spMap] at hf hg
  obtain ⟨_,_⟩ := hg; obtain ⟨_,_⟩ := hf
  rw [isEtCover_iff_spMap, spMap_comp]
  exact ⟨inferInstance, inferInstance⟩

lemma of_comp {f : R →+* S} {g : S →+* T} (hg : (g.comp f).IsEtCover) (hf : f.IsEtCover) :
    g.IsEtCover := by
  rw [isEtCover_iff_spMap, spMap_comp] at hg
  rw [isEtCover_iff_spMap] at hf ⊢
  obtain ⟨_,_⟩ := hg; obtain ⟨_,_⟩ := hf
  exact ⟨IsFinite.of_comp _ (spMap f), AlgebraicGeometry.Etale.of_comp _ (spMap f)⟩

lemma of_pushout {f : R →+* S} {a : R →+* T} {b : S →+* U} {g : T →+* U}
    (hf : f.IsEtCover)
    (sq : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom a)
      (CommRingCat.ofHom b) (CommRingCat.ofHom g)) : g.IsEtCover := by
  rw [isEtCover_iff_spMap] at hf ⊢
  have h : IsPullback (spMap b) (spMap g) (spMap f) (spMap a) := (sq.op.map Scheme.Spec).flip
  exact ⟨MorphismProperty.of_isPullback h hf.1, MorphismProperty.of_isPullback h hf.2⟩

end IsEtCover
end RingHom

open Sch

lemma BSD.Common.Sch.isEtCover_specMap {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g) :
    (specMap i h).IsEtCover ↔ i.IsEtCover := by
  rw [Sch.NatHom.isEtCover_iff, RingHom.isEtCover_iff_spMap]
  exact and_congr (Sch.prop_specMap (@IsFinite) h) (Sch.prop_specMap (@Etale) h)

lemma RingHom.IsEtCover.descend {f : R →+* S} {a : R →+* T} {b : S →+* U} {g : T →+* U}
    (hg : g.IsEtCover) (ha : a.FaithfullyFlat)
    (sq : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom a)
      (CommRingCat.ofHom b) (CommRingCat.ofHom g)) : f.IsEtCover := by
  rw [RingHom.isEtCover_iff_spMap] at hg ⊢
  have h : IsPullback (spMap g) (spMap b) (spMap a) (spMap f) := sq.op.map Scheme.Spec
  have hq := (fpqc_spMap_iff _).mpr ha
  exact ⟨MorphismProperty.DescendsAlong.of_isPullback h hq hg.1,
    MorphismProperty.DescendsAlong.of_isPullback h hq hg.2⟩

/-- Lift a geometric point over an algebraically closed field through a field
extension. The lift is unique by injectivity of σ. -/
lemma RingHom.IsEtCover.point_lift {K L : Type} [Field K] [Field L] [IsAlgClosed K]
    {f : R →+* S} (hf : f.IsEtCover) (b : R →+* K) (σ : K →+* L)
    {x : S →+* L} (hx : x.comp f = σ.comp b) :
    ∃ y : S →+* K, y.comp f = b ∧ σ.comp y = x := by
  algebraize [f, b, σ, σ.comp b]
  let z : S →ₐ[R] L := ⟨x, DFunLike.congr_fun hx⟩
  have (s : S) : ∃ k, σ k = x s := by
    have h : _root_.IsIntegral R s := hf.finite.to_isIntegral s
    have h' : _root_.IsIntegral K (z s) := (h.map z).tower_top
    exact IntermediateField.mem_bot.mp (h'.mem_intermediateField_of_minpoly_splits
      ((IsAlgClosed.splits _).map _))
  choose y hy using this
  let y' : S →+* K := {
    toFun := y
    map_one' := σ.injective (by simp [hy])
    map_mul' := fun _ _ => σ.injective (by simp [hy])
    map_zero' := σ.injective (by simp [hy])
    map_add' := fun _ _ => σ.injective (by simp [hy])
  }
  exact ⟨y', DFunLike.ext _ _ fun r => σ.injective ((hy _).trans (DFunLike.congr_fun hx r)),
    DFunLike.ext _ _ hy⟩

namespace RingHom
open _root_.RingHom

lemma IsEtCover.algebra_map [Algebra R S] [Module.Finite R S] [Algebra.Etale R S] :
    (algebraMap R S).IsEtCover :=
  ⟨finite_algebraMap.mpr inferInstance, etale_algebraMap.mpr inferInstance⟩

lemma IsEtCover.id (R : Type) [CommRing R] : (RingHom.id R).IsEtCover :=
  IsEtCover.algebra_map (S := R)

lemma IsEtCover.of_loc [Algebra R S] {e : R} (he : IsIdempotentElem e)
    [IsLocalization.Away e S] : (algebraMap R S).IsEtCover :=
  ⟨.of_surjective _ (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e he),
    etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway e)⟩

variable {I : Type} [_root_.Finite I] {A : I → Type} [∀ i, CommRing (A i)] {f : ∀ i, R →+* A i}

lemma etale_pi_cover (h : ∀ i, (f i).Etale) : (RingHom.pi f).Etale := by
  let (i : I) : Algebra R (A i) := (f i).toAlgebra
  have (i : I) : Algebra.Etale R (A i) := h i
  exact etale_algebraMap.mpr (inferInstance : Algebra.Etale R (∀ i, A i))

lemma IsEtCover.pi (h : ∀ i, (f i).IsEtCover) : (RingHom.pi f).IsEtCover := by
  refine ⟨?_, etale_pi_cover fun i => (h i).etale⟩
  let (i : I) : Algebra R (A i) := (f i).toAlgebra
  have (i : I) : Module.Finite R (A i) := (h i).finite
  exact finite_algebraMap.mpr (inferInstance : Module.Finite R (∀ i, A i))

end RingHom

namespace BSD.Common.Sch.NatHom

variable {k K : Type} [Field k] [Field K] [IsAlgClosed K]
  {X Y : Sch k} [LocallyOfFiniteType Y.scheme.hom]

private lemma surj_aux [IsAlgClosed k] (u : X ⟶ Y) [Smooth u.scheme.left]
    (h : Function.Surjective (u.app (.id k))) : FpqcEpi u := by
  have := LocallyOfFiniteType.jacobsonSpace Y.scheme.hom
  have he := closure_inter_closedPoints (u.scheme.left.isOpenMap.isOpen_range.isClosed_compl)
  rw [← range_support] at he
  have : (Set.range u.scheme.left)ᶜ = ∅ := by
    rw [← he, ← closure_empty (X := Y.scheme.left)]
    congr 1
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨hn,y,rfl⟩
    obtain ⟨x,rfl⟩ := h y
    exact hn ⟨_,(support_app u x).symm⟩
  have : Surjective u.scheme.left :=
    ⟨Set.range_eq_univ.mp (Set.compl_empty_iff.mp this)⟩
  apply fpqcEpi_smooth

private lemma mono_aux [IsAlgClosed k] (u : X ⟶ Y) [Etale u.scheme.left]
    (h : Function.Injective (u.app (.id k))) : Mono u := by
  let d := fiberLift (𝟙 X) (𝟙 X) (u := u) (v := u) rfl
  have : LocallyOfFiniteType X.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  have : Etale (fiberSnd u u).scheme.left :=
    MorphismProperty.of_isPullback (fiberSquare u u).scheme inferInstance
  have : LocallyOfFiniteType (fiberProd u u).scheme.hom := by
    rw [← Over.w (fiberSnd u u).scheme]; infer_instance
  have : Etale (d.scheme.left ≫ (fiberSnd u u).scheme.left) := by
    rw [← Over.comp_left, ← scheme_comp, show d ≫ fiberSnd u u = 𝟙 _ from rfl,
      scheme_id, Over.id_left]
    infer_instance
  have : Etale d.scheme.left := Etale.of_comp _ (fiberSnd u u).scheme.left
  have : Epi d := by
    apply FpqcEpi.epi; apply surj_aux
    rintro ⟨⟨x,y⟩, e⟩
    obtain rfl := show x = y from h e
    exact ⟨x,rfl⟩
  have e : fiberFst u u = fiberSnd u u := (cancel_epi d).mp rfl
  exact ⟨fun _ _ h => congrArg ((fiberLift _ _ h) ≫ ·) e⟩

lemma isIso_of_etale_bijective (u : X ⟶ Y) [Etale u.scheme.left] {σ : k →+* K}
    (h : Function.Bijective (u.app σ)) : IsIso u := by
  have : LocallyOfFiniteType (Y.bc σ).scheme.hom :=
    MorphismProperty.of_isPullback (Y.isPullback_bc σ) inferInstance
  have : Etale (u.bc σ).scheme.left := prop_bc (@Etale) u inferInstance _
  have : Mono (u.bc σ) := mono_aux _ h.1
  have : IsIso (u.bc σ) := by
    apply FpqcEpi.isIso_of_mono
    apply surj_aux
    exact h.2
  exact isIso_of_bc u σ

end BSD.Common.Sch.NatHom

end OAI.NumberTheory.BirchSwinnertonDyer
