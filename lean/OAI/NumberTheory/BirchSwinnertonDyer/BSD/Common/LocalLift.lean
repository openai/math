module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Local lifting for flat morphisms
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace LocalLift

variable {X Y : Scheme.{0}}

lemma finite_cover (v : X ⟶ Y) [Surjective v] [CompactSpace Y]
    (hv : QuasiCompact v ∨ IsOpenMap v) (C : Scheme.OpenCover.{0} X) :
    ∃ t : Finset C.I₀, ∀ y : Y, ∃ i : t, y ∈ Set.range (C.f i ≫ v) := by
  rcases hv with hv | hv
  · have := QuasiCompact.compactSpace_of_compactSpace v
    obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
      (fun i => Set.range (C.f i)) (fun i => (C.f i).isOpenEmbedding.isOpen_range)
      (le_of_eq C.iUnion_range.symm)
    refine ⟨t, fun y => ?_⟩
    obtain ⟨x,rfl⟩ := v.surjective y
    obtain ⟨i,hi,z,rfl⟩ : ∃ i ∈ t, x ∈ Set.range (C.f i) := by
      simpa using ht (Set.mem_univ x)
    exact ⟨⟨i,hi⟩,z,rfl⟩
  · have hopen (i : C.I₀) : IsOpen (Set.range (C.f i ≫ v)) :=
      (hv.comp (C.f i).isOpenEmbedding.isOpenMap).isOpen_range
    obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ hopen (by
      intro y _
      obtain ⟨x,rfl⟩ := v.surjective y
      obtain ⟨z,e⟩ := C.covers x
      exact Set.mem_iUnion.mpr ⟨_,z,congrArg v e⟩)
    refine ⟨t, fun y => ?_⟩
    obtain ⟨i,hi,h⟩ : ∃ i ∈ t, y ∈ Set.range (C.f i ≫ v) := by
      simpa using ht (Set.mem_univ y)
    exact ⟨⟨i,hi⟩,h⟩

lemma refine_affine (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
    (v : X ⟶ Y) [Surjective v] [CompactSpace Y] (h : P v)
    (hv : QuasiCompact v ∨ IsOpenMap v) :
    ∃ (A : CommRingCat) (p : Spec A ⟶ X), P (p ≫ v) ∧ Surjective (p ≫ v) := by
  let C := X.affineCover
  obtain ⟨t,ht⟩ := finite_cover v hv C
  let q := Sigma.desc (fun i : t => C.f i)
  let Z := ∐ (fun i : t => C.X i)
  have : IsAffine Z := by unfold Z C; infer_instance
  have hp : P (q ≫ v) := by
    rw [show q ≫ v = Sigma.desc (fun i : t => C.f i ≫ v) by
      unfold q; ext1; rw [← Category.assoc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc]]
    exact IsZariskiLocalAtSource.sigmaDesc (fun _ => IsZariskiLocalAtSource.comp h _)
  have : Surjective (q ≫ v) := by
    constructor
    intro y
    obtain ⟨i,z,rfl⟩ := ht y
    exact ⟨Sigma.ι (fun i : t => C.X i) i z, by
      unfold q; rw [← Scheme.Hom.comp_apply, ← Category.assoc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc]⟩
  refine ⟨_, Z.isoSpec.inv ≫ q, ?_⟩
  rw [Category.assoc]
  exact ⟨IsZariskiLocalAtSource.comp hp _, inferInstance⟩

end LocalLift

namespace Sch

variable {X Y : Sch R} {f : R →+* S} {g : R →+* T} (u : X ⟶ Y)

set_option backward.isDefEq.respectTransparency false

lemma lift_probe (y : Y.pt f)
    (p : Spec (.of T) ⟶ pullback u.scheme.left (Y.probe y))
    (i : S →+* T) (h : p ≫ pullback.snd _ _ = spMap i) (hi : i.comp f = g) :
    ∃ x, u.app g x = Y.map i hi y := by
  have e : (p ≫ pullback.fst _ _) ≫ u.scheme.left = Y.probe (Y.map i hi y) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, h, probe_map]
  obtain ⟨x,hx⟩ := exists_probe_of_over (f := g) (p ≫ pullback.fst _ _) (by
    rw [← Over.w u.scheme, ← Category.assoc, e, probe_over])
  exact ⟨x,Y.probe_injective (by rw [probe_app, hx, e])⟩

lemma lift_local (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
    [P.IsStableUnderBaseChange] [Surjective u.scheme.left] (h : P u.scheme.left)
    (hv : QuasiCompact u.scheme.left ∨ UniversallyOpen u.scheme.left) (y : Y.pt f) :
    ∃ (T : Type) (_ : CommRing T) (i : S →+* T),
      P (spMap i) ∧ Surjective (spMap i) ∧
      ∃ x, u.app (i.comp f) x = Y.map i rfl y := by
  obtain ⟨T,p,h₁,h₂⟩ := LocalLift.refine_affine P
    (pullback.snd u.scheme.left (Y.probe y)) (P.pullback_snd _ _ h) (by
      rcases hv with k|k
      · exact .inl (MorphismProperty.pullback_snd _ _ k)
      · exact .inr (Scheme.Hom.isOpenMap _))
  obtain ⟨i,e⟩ : ∃ i, p ≫ pullback.snd _ _ = spMap i :=
    ⟨_, (spMap_spPreimage _).symm⟩
  rw [e] at h₁ h₂
  exact ⟨_,_,i,h₁,h₂,lift_probe u y p i e rfl⟩

lemma fpqcEpi_flat [Surjective u.scheme.left] [Flat u.scheme.left]
    (hv : QuasiCompact u.scheme.left ∨ UniversallyOpen u.scheme.left) :
    FpqcEpi u := by
  intro S _ f y
  obtain ⟨_,_,i,h₁,h₂,h⟩ := lift_local u (@Flat) inferInstance hv y
  exact ⟨_,_,i,(fpqc_spMap_iff i).mp ⟨⟨h₂,h₁⟩,inferInstance⟩,h⟩

lemma fpqcEpi_smooth [Surjective u.scheme.left] [Smooth u.scheme.left] :
    FpqcEpi u :=
  fpqcEpi_flat u (.inr inferInstance)

variable {K : Type} [Field K] [IsAlgClosed K]

lemma exists_section_ac {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    [Nonempty X] : ∃ s, s ≫ p = 𝟙 _ := by
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x,hx⟩ : (closedPoints X).Nonempty :=
    (dense_iff_closure_eq.mpr closure_closedPoints).nonempty
  exact ⟨_, pointOfClosedPoint_comp p x hx⟩

lemma range_app_ac [LocallyOfFiniteType u.scheme.left] {f : R →+* K} (y : Y.pt f) :
    y ∈ Set.range (u.app f) ↔ Y.support y ∈ Set.range u.scheme.left := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨X.support x,(support_app u x).symm⟩
  · rintro ⟨x,hx⟩
    obtain ⟨z,-⟩ := Scheme.Pullback.exists_preimage_pullback (g := Y.probe y)
      x (IsLocalRing.closedPoint K) hx
    have := Nonempty.intro z
    obtain ⟨s,hs⟩ := exists_section_ac (pullback.snd u.scheme.left (Y.probe y))
    obtain ⟨w,hw⟩ := lift_probe (g := f) u y s (.id K) (hs.trans spMap_id.symm) rfl
    exact ⟨w,hw.trans (Y.map_id y)⟩

lemma surjective_app_ac [LocallyOfFiniteType u.scheme.left] [Surjective u.scheme.left]
    (f : R →+* K) : Function.Surjective (u.app f) :=
  fun y => (range_app_ac u y).mpr (u.scheme.left.surjective _)

lemma exists_support_ac (p : X.scheme.left) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (f : R →+* K) (x : X.pt f), X.support x = p := by
  obtain ⟨K,_,f,x,rfl⟩ := exists_support_field p
  exact ⟨AlgebraicClosure K, inferInstance, inferInstance, _, _,
    support_map (algebraMap K (AlgebraicClosure K)) rfl x⟩

lemma surjective_of_ac (h : ∀ {K} [Field K] [IsAlgClosed K] (f : R →+* K),
    Function.Surjective (u.app f)) : Surjective u.scheme.left where
  surj := by
    intro p
    obtain ⟨K,_,_,f,y,rfl⟩ := exists_support_ac p
    obtain ⟨x,rfl⟩ := h f y
    exact ⟨_, (support_app u x).symm⟩

section

variable {X Y : Sch K} [LocallyOfFiniteType X.scheme.hom] [LocallyOfFiniteType Y.scheme.hom]

lemma range_support :
    Set.range (X.support (f := .id K)) = closedPoints X.scheme.left := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact ((pointEquivClosedPoint X.scheme.hom)
      ⟨X.probe x,(probe_over x).trans spMap_id⟩).property
  · intro hp
    obtain ⟨⟨q,_⟩,h⟩ := (pointEquivClosedPoint X.scheme.hom).surjective ⟨p,hp⟩
    obtain ⟨x,rfl⟩ := exists_probe_of_over q (by rwa [spMap_id])
    exact ⟨x,congrArg Subtype.val h⟩

lemma support_injective : Function.Injective (X.support (f := .id K)) :=
  fun x y h => X.probe_injective (ext_of_apply_closedPoint_eq X.scheme.hom
    ((probe_over x).trans spMap_id) ((probe_over y).trans spMap_id) h)

lemma dense_support : Dense (Set.range (X.support (f := .id K))) := by
  have := LocallyOfFiniteType.jacobsonSpace X.scheme.hom
  rw [range_support, dense_iff_closure_eq, closure_closedPoints]

lemma hom_ext_ac [AlgebraicGeometry.IsReduced X.scheme.left] [IsSeparated Y.scheme.hom]
    {u v : X ⟶ Y} (h : ∀ x, u.app (.id K) x = v.app (.id K) x) : u = v := by
  apply (toOver K).map_injective
  ext1
  have : LocallyOfFiniteType (u.scheme.left ≫ Y.scheme.hom) := by rw [Over.w]; infer_instance
  refine ext_of_apply_eq (f := u.scheme.left) (g := v.scheme.left) Y.scheme.hom Set.univ
    isOpen_univ.isLocallyClosed dense_univ ?_ (by rw [Over.w, Over.w])
  intro p _ hp
  obtain ⟨x,rfl⟩ := (range_support (X := X)).symm ▸ (show p ∈ closedPoints _ from hp)
  rw [← support_app, ← support_app, h]

end


variable {Z : Sch R}

/-- Descend a property from base change by an fpqc epimorphism. -/
lemma FpqcEpi.descend (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    [IsZariskiLocalAtTarget P] [P.DescendsAlong fpqcMap] {v : Z ⟶ Y} (h : FpqcEpi v)
    {X W : Scheme.{0}} {p : W ⟶ X} {q : W ⟶ Z.scheme.left} {u : X ⟶ Y.scheme.left}
    (sq : IsPullback p q u v.scheme.left) (hq : P q) : P u := by
  have aux (S : CommRingCat) (m : Spec S ⟶ Y.scheme.left) :
      P (pullback.snd u m) := by
    obtain ⟨f,y,rfl⟩ := exists_probe m
    obtain ⟨T,_,i,hi,z,e⟩ := h y
    have hpb := IsPullback.of_hasPullback (pullback.snd u (Y.probe y)) (spMap i)
    apply MorphismProperty.of_isPullback_of_descendsAlong hpb.flip ((fpqc_spMap_iff i).mpr hi)
    have hbig := hpb.paste_horiz (.of_hasPullback u (Y.probe y))
    rw [← probe_map i (g := i.comp f) rfl, ← e, probe_app] at hbig
    obtain ⟨r,hr,hr'⟩ := sq.exists_lift _ (_ ≫ Z.probe z)
      (hbig.w.trans (Category.assoc _ _ _).symm)
    rw [← hr] at hbig
    exact P.of_isPullback (IsPullback.of_right hbig hr' sq) hq
  exact IsZariskiLocalAtTarget.of_openCover Y.scheme.left.affineCover (fun i => aux _ _)

lemma FpqcEpi.surjective {u : X ⟶ Y} (h : FpqcEpi u) : Surjective u.scheme.left where
  surj := by
    intro p
    obtain ⟨_,_,f,y,rfl⟩ := exists_support_field p
    obtain ⟨T,_,i,hi,x,e⟩ := h y
    have := ((fpqc_spMap_iff i).mpr hi).1.1
    obtain ⟨t,ht⟩ := (spMap i).surjective (IsLocalRing.closedPoint _)
    exact ⟨X.probe x t, by
      rw [← Scheme.Hom.comp_apply, ← probe_app, e, probe_map, Scheme.Hom.comp_apply, ht]; rfl⟩

end Sch

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
