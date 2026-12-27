module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight.Multiplication
public import Mathlib.RingTheory.AdicCompletion.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight.FinitePart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SchematicImage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub

/-!
# Finite layers for finite-height models

The finite part of the torsion scheme is a subgroup: any map from a finite scheme
lands in that part. We package it as a `Shelf`. It captures all points over
local extensions, and over test rings supported on the special point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight
open CategoryTheory Limits AlgebraicGeometry IsLocalRing

variable {R : Type} [CommRing R] [IsLocalRing R] {G H : GS R}

/-- A finite free open subgroup containing the special fiber. -/
structure Shelf (G : GS R) where
  obj : GS R
  [free : obj.FiniteFree]
  incl : obj ⟶ G
  [imm : IsOpenImmersion incl.scheme.left]
  contains : ∀ x, G.scheme.hom x = closedPoint R → x ∈ Set.range incl.scheme.left

namespace Shelf
attribute [instance] free imm

variable {S : Type} [CommRing S]

private lemma localLift {X Y : Sch R} (i : X ⟶ Y) [IsOpenImmersion i.scheme.left]
    (hi : ∀ x, Y.scheme.hom x = closedPoint R → x ∈ Set.range i.scheme.left)
    [IsLocalRing S] (a : R →+* S) [IsLocalHom a] : Function.Surjective (i.app a) := by
  intro y
  refine (i.range_app_local y).mpr (hi _ ?_)
  rw [Sch.support, ← Scheme.Hom.comp_apply, Sch.probe_over]
  exact comap_closedPoint a

private lemma finiteLift {X Y Z : Sch R} (i : X ⟶ Y) [IsOpenImmersion i.scheme.left]
    (hi : ∀ x, Y.scheme.hom x = closedPoint R → x ∈ Set.range i.scheme.left)
    [Z.FiniteFree] (u : Z ⟶ Y) : ∃ v, v ≫ i = u := by
  have : IsFinite (u.scheme.left ≫ Y.scheme.hom) := by
    rw [Over.w]
    exact Sch.FiniteFree.isFinite Z
  have h : Set.range u.scheme.left ⊆ Set.range i.scheme.left := by
    rintro _ ⟨x,rfl⟩
    exact into_open Y.scheme.hom (U := i.scheme.left.opensRange) hi u.scheme.left x
  obtain ⟨v,hv⟩ := Sch.exists_natHom (IsOpenImmersion.lift _ _ h) (by
    rw [← Over.w i.scheme, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w])
  refine ⟨v,(Sch.toOver R).map_injective ?_⟩
  rw [Functor.map_comp]
  ext1
  change v.scheme.left ≫ i.scheme.left = _
  rw [hv, IsOpenImmersion.lift_fac]
  rfl

private lemma of_sub {X : Sch R} [X.FiniteFree]
    (i : X ⟶ G.space) [IsOpenImmersion i.scheme.left]
    (hi : ∀ x, G.scheme.hom x = closedPoint R → x ∈ Set.range i.scheme.left) :
    Nonempty (Shelf G) := by
  have : Mono i := (Sch.mono_scheme_iff _).mp inferInstance
  obtain ⟨z,_⟩ := localLift i hi (RingHom.id R) (0 : G.pt _)
  obtain ⟨d,hd⟩ := finiteLift i hi (Sch.cross i i ≫ G.diffHom)
  obtain ⟨A,j,e⟩ := GS.of_subgroup_diff i ⟨z⟩ d hd
  cases e
  exact ⟨⟨A,j,hi⟩⟩

lemma nonempty [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (G : GS R) [Finite G.scheme.left] [Flat G.scheme.hom]
    [IsSeparated G.scheme.hom] [LocallyOfFiniteType G.scheme.hom] :
    Nonempty (Shelf G) := by
  obtain ⟨U,hf,hu⟩ := finite_part G.scheme.hom
  obtain ⟨X,i,_,e⟩ := Sch.exists_open_range (X := G.space) U
  obtain rfl : i.scheme.left.opensRange = U := SetLike.coe_injective e
  have : X.FiniteFree := by
    apply Sch.of_finite_flat
    · rw [← Over.w i.scheme, ← i.scheme.left.isoOpensRange_hom_ι, Category.assoc]
      exact (MorphismProperty.cancel_left_of_respectsIso @IsFinite _ _).mpr hf
    · rw [← Over.w i.scheme]
      infer_instance
  exact of_sub i hu

variable (s : Shelf G)

instance : Mono s.incl := (GS.mono_scheme_iff _).mp inferInstance

lemma injective (a : R →+* S) : Function.Injective (s.incl.app a) :=
  (GS.mono_iff_app _).mp inferInstance a

lemma local_bijective [IsLocalRing S] (a : R →+* S) [IsLocalHom a] :
    Function.Bijective (s.incl.app a) := by
  have : IsOpenImmersion s.incl.space.scheme.left := s.imm
  exact ⟨s.injective a,localLift s.incl.space s.contains a⟩

lemma finite_lift [H.FiniteFree] (u : H ⟶ G) : ∃ v, v ≫ s.incl = u := by
  have : IsOpenImmersion s.incl.space.scheme.left := s.imm
  obtain ⟨v,e⟩ := finiteLift s.incl.space s.contains u.space
  obtain ⟨w,_,ew⟩ := GS.lift_space_mono u s.incl v e
  exact ⟨w,ew⟩

lemma supported_bijective (a : R →+* S)
    (h : ∀ x, spMap a x = closedPoint R) :
    Function.Bijective (s.incl.app a) := by
  have : IsOpenImmersion s.incl.space.scheme.left := s.imm
  refine ⟨s.injective a, fun y => (s.incl.space.range_app_of_open y).mpr ?_⟩
  rintro _ ⟨x,rfl⟩
  apply s.contains
  rw [← Scheme.Hom.comp_apply, Sch.probe_over]
  exact h _

instance : IsIso (s.incl.bc (residue R)) := by
  refine (GS.isIso_iff_app _).mpr fun b => s.supported_bijective (b.comp (residue R)) ?_
  intro x
  rw [spMap_comp, Scheme.Hom.comp_apply,
    show spMap b x = closedPoint _ from Subsingleton.elim _ _]
  exact comap_closedPoint (residue R)

lemma finOrder : (G.bc (residue R)).finOrder = s.obj.finOrder :=
  (GS.finOrder_eq (asIso (s.incl.bc (residue R)))).symm.trans (GS.finOrder_bc _ _)

end Shelf

section dvr

variable {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {S : Type} [CommRing S] {G : GS A}

lemma Shelf.nil_bijective (s : Shelf G) (a : A →+* S)
    (r : A) (hr : r ≠ 0) (h : IsNilpotent (a r)) :
    Function.Bijective (s.incl.app a) := by
  refine s.supported_bijective a fun x => ?_
  let y := spMap a x
  have hy : r ∈ y.asIdeal := by
    change a r ∈ x.asIdeal
    rw [← x.isPrime.radical]
    obtain ⟨n,hn⟩ := h
    exact ⟨n,hn.symm ▸ x.asIdeal.zero_mem⟩
  exact PrimeSpectrum.ext (eq_maximalIdeal (y.isPrime.isMaximal
    (fun e => hr (show r ∈ (⊥ : Ideal A) from e ▸ hy))))

variable [IsAdicComplete (maximalIdeal A) A]
    (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    (G : GS A) [G.IsSmooth] [G.Separated]

theorem shelf_tors
    (hg : (G.bc (algebraMap A K)).FiniteHeight) (hs : (G.bc (residue A)).FiniteHeight)
    {n : ℕ} (hn : 0 < n) : Nonempty (Shelf (G.tors n)) := by
  have := finite_tors_space K G hg hs hn
  have := flat_tors K G hg hs hn
  have : IsSeparated ((n • 𝟙 G).scheme.left ≫ G.scheme.hom) := by rw [Over.w]; infer_instance
  have : LocallyOfFiniteType ((n • 𝟙 G).scheme.left ≫ G.scheme.hom) := by
    rw [Over.w]; infer_instance
  have : IsSeparated (G.tors n).scheme.hom :=
    tors_prop G n _ (.of_comp _ G.scheme.hom)
  have : LocallyOfFiniteType (G.tors n).scheme.hom :=
    tors_prop G n _ (locallyOfFiniteType_of_comp _ G.scheme.hom)
  exact Shelf.nonempty _

end dvr
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight
