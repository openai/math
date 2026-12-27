module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh.Reciprocity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1GalRam
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.UnramCohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Efface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AmplitudeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalDegrees
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp

/-!
# Completing low and high degrees

The remaining ingredients for `Effacements` (given `Both`) are:

* In degree zero, absolute classes all inflate and local classes are
  all unramified at outer places.
* In degree one, good classes inflate (vanishing on inertia).
* Above degree two, absolute classes can be killed after restriction to
  an allowed totally imaginary extension (when S is nonempty), and
  local cohomology at finite places is zero.

Given comparison, we prove high-degree inflation and localization are
isomorphisms. Also reduce global finiteness to roots of unity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh
open _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex Function CRep

section Quotient
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    (X : CRep ℤ G) (φ : H →ₜ* G)

lemma rest_zero (h : Surjective φ) : Surjective (X.restH φ 0) := by
  intro x
  obtain ⟨y,hy⟩ := (X.restInv_bijective φ h).2 ((X.res φ).h0Equiv x)
  refine ⟨X.h0Equiv.symm y, (X.res φ).h0Equiv.injective ?_⟩
  rw [h0Equiv_rest, LinearEquiv.apply_symm_apply, hy]

lemma rest_one (h : Topology.IsQuotientMap φ) (x) :
    x ∈ Set.range (X.restH φ 1) ↔ φ.ker ≤ ((X.res φ).h1Equiv x).ker := by
  rw [← mem_range_restH1_ker X φ h]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_, (h1Equiv_rest ..).symm⟩
  · rintro ⟨y,hy⟩
    refine ⟨X.h1Equiv.symm y, (X.res φ).h1Equiv.injective ?_⟩
    rw [h1Equiv_rest, LinearEquiv.apply_symm_apply, hy]

variable {X} {Y : CRep ℤ H} (e : X.res φ ≅ Y)

lemma map_one_range (h : Topology.IsQuotientMap φ) (x) :
    x ∈ Set.range (mapH φ e.hom 1) ↔ φ.ker ≤ (Y.h1Equiv x).ker := by
  have hb := bij_H_iso e.hom 1
  obtain ⟨z,rfl⟩ := hb.2 x
  rw [h1Equiv_natural, ← h1Congr_apply, ker_h1Congr, ← rest_one _ _ h, ← restH_map]
  exact exists_congr fun _ => hb.1.eq_iff

lemma map_zero_surj (h : Surjective φ) : Surjective (mapH φ e.hom 0) := by
  rw [← restH_map]
  exact (bij_H_iso e.hom 0).2.comp (rest_zero X _ h)

end Quotient

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes}
    (r : Ref K) (M : CRep ℤ (GalS K S))

section
variable (v : Out K S)

lemma isUnram_zero (j : ℤ) : M.IsUnram r v.prop (j := j) 0 :=
  ⟨0,map_zero _⟩

lemma unram_zero_all (x : (M.loc r v.place).H 0) : M.IsUnram r v.prop x := by
  rw [IsUnram, unramH_mapH]
  exact map_zero_surj _ (M.unramIso r _ v.prop) (localDegreeMap_surjective _) x

lemma unram_one (x : (M.loc r v.place).H 1) :
    M.IsUnram r v.prop x ↔
      localInertia v.val.Completion ≤ ((M.loc r v.place).h1Equiv x).ker := by
  rw [IsUnram, unramH_mapH, unramHom,
    map_one_range _ _ (localDegreeMap_isOpenQuotientMap _).isQuotientMap,
    ker_localDegreeMap]

lemma unram_high [DiscreteTopology M] [Finite M] (j : ℤ) (hj : 1 < j)
    (x : (M.loc r v.place).H j) : M.IsUnram r v.prop x ↔ x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [((M.unram r v.val).subsingleton_H_zhat j hj).elim y 0, map_zero]
  · rintro rfl
    exact isUnram_zero ..

end

lemma infH_zero : Surjective (infH M 0) :=
  rest_zero _ _ (GalRam.proj_surjective K _)

lemma ker_loc (v : FPlace K) (x) :
    v.inertia ≤ (M.absGal.h1Equiv x).ker ↔
      localInertia v.Completion ≤ ((M.loc r (.finite v)).h1Equiv
        (locAbs r M (.finite v) 1 x)).ker := by
  rw [inertia_le_ker_iff r, ← h1Equiv_rest]
  rfl

lemma infH_one [DiscreteTopology M] (x) (hx : Good r M 1 x) :
    x ∈ Set.range (infH M 1) := by
  refine (rest_one M _ (GalRam.isQuotientMap_proj K _) x).mpr ?_
  rw [GalRam.proj_ker]
  refine GalRam.subgroup_le (M.absGal.h1Equiv x).isClosed_ker (fun v hv => ?_)
  exact (ker_loc r M v x).mpr ((unram_one r M ⟨v,hv⟩ (locAbs r M (.finite v) 1 x)).mp (hx ⟨v,hv⟩))

lemma finite_place [DiscreteTopology M] [Finite M] (v : Place K) (j : ℤ) :
    Finite ((M.loc r v).H j) := by
  cases v with
  | finite v => exact finite_local v.Completion _ _
  | infinite v => exact finite_H_arch v _ _

lemma subsingleton_empty {A : Type*} (h : Admissible S A) (hs : ¬S.Nonempty) :
    Subsingleton A := by
  have : Nat.card A = 1 := by
    by_contra hn
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd hn
    exact hs ⟨_, h ⟨p,hp⟩ d⟩
  exact (Nat.card_eq_one_iff_unique.mp this).1

lemma subsingleton_H {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : CRep ℤ G) [DiscreteTopology X] (h : Subsingleton X) (j : ℤ) :
    Subsingleton (X.H j) :=
  (strict_cochains.half j).zero h

section Complex
open NumberField
variable [IsTotallyComplex K]

lemma arch_complex (v : IPlace K) (X : CRep ℤ (GalAbs v.Completion))
    [DiscreteTopology X] (j : ℤ) (hj : 0 < j) : Subsingleton (X.H j) :=
  have := v.subsingleton_gal (InfinitePlace.not_isReal_iff_isComplex.mpr
    (IsTotallyComplex.isComplex v.toInfinite))
  X.subsingleton_H_of_subsingleton hj

lemma abs_complex (X : CRep ℤ (GalAbs K)) [DiscreteTopology X] [Finite X]
    (j : ℤ) (hj : 2 < j) : Subsingleton (X.H j) := by
  refine ⟨fun _ _ => (arch_bijective (Ref.canon K) X j hj).1 (funext fun v => ?_)⟩
  exact (arch_complex v (X.res _) j (by omega)).elim ..

end Complex

variable [DiscreteTopology M]

lemma kill_empty (hm : Admissible S M) (hs : ¬S.Nonempty) (j : ℤ) (x) :
    CanEmbed S M (fun _ f => f.absGal.H j x = 0) :=
  .self hm ((subsingleton_H M.absGal (subsingleton_empty hm hs) j).elim ..)

lemma kill_high (hm : Admissible S M) (j : ℤ) (hj : 2 < j) (x) :
    CanEmbed S M (fun _ f => f.absGal.H j x = 0) := by
  by_cases hs : ¬S.Nonempty
  · exact kill_empty M hm hs j x
  obtain ⟨L,_,_,_,_,h,_, -⟩ := exists_fieldUnram_relDegree K (not_not.mp hs) hm.supported
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let X := M.res (GalS.restrict S i)
  have := hm.finite
  exact kill_via i h (𝟙 X) hm injective_id j x ((abs_complex X.absGal j hj).elim ..)

lemma finite_vanish [Finite M] (v : FPlace K) (j : ℤ) (hj : 2 < j) :
    Subsingleton ((M.loc r (.finite v)).H j) :=
  vanish_local v.Completion _ _ hj

lemma unram_high_all [Finite M] (v : Out K S) (j : ℤ) (hj : 2 < j)
    (x : (M.loc r v.place).H j) : M.IsUnram r v.prop x :=
  (finite_vanish r M v.val j hj).elim 0 x ▸ isUnram_zero r M v j

lemma realized_high [Finite M] (hb : Onto r M) (j : ℤ) (hj : 2 ≤ j)
    (y : Outer r M j) (hy : FS y) : Realized r M j y := by
  rcases hj.eq_or_lt with rfl|hj
  · exact hb _ hy
  · exact ⟨0, fun v => unram_high_all r M v j hj _⟩

lemma effacements (hb : ∀ N : CRep ℤ (GalS K S), ∀ [DiscreteTopology N],
    Admissible S N → Both r N) : Effacements S r where
  globalClass j hj M _ hm x hx := by
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl|rfl|hj'
    · exact .self hm (infH_zero M _)
    · exact .self hm ((abs_id M 1 x).symm ▸ infH_one r M x hx)
    have : CanEmbed S M (fun _ f => f.absGal.H j x = 0) := by
      rcases hj'.eq_or_lt with rfl|h
      · exact (hb M hm).kill x hx
      · exact kill_high M hm j h x
    obtain ⟨N,_,f,hn,hf,e⟩ := this
    exact ⟨_,inferInstance,f,hn,hf,0,(map_zero _).trans e.symm⟩
  outer j hj M _ hm y hy := by
    have := hm.finite
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl|rfl|h
    · exact .self hm ⟨0,fun v => unram_zero_all r M v _⟩
    · exact (hb M hm).tuple _ hy
    · exact .self hm (realized_high r M (hb M hm).onto j h _ (hy.mapOuter _))

variable [Finite M]

lemma finite_localH (j : ℤ) : Finite (M.localH r j) := by
  have (v : SPlace K S) := finite_place r M v.val j
  exact Finite.of_injective _ (M.localHEquiv r j).injective

omit [DiscreteTopology M] [Finite M] in
lemma proj_locH (v : SPlace K S) (j : ℤ) (x) :
    M.localProj r v j (M.locH r j x) = locAbs r M v.val j (infH M j x) := by
  rw [locAbs_infH]
  exact ConcreteCategory.congr_hom (M.locH_proj r v j) x

lemma arch_abs (j : ℤ) (hj : 2 < j) :
    Bijective (fun x (v : IPlace K) => locAbs r M (.infinite v) j x) :=
  arch_bijective r M.absGal _ hj

variable {r M}

namespace ExcisionIso
variable (e : ExcisionIso r M) (hb : Onto r M)
include e hb

lemma inf_high (j : ℤ) (hj : 2 < j) : Bijective (infH M j) := by
  constructor
  · obtain ⟨n,rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
    exact e.infH_inj n (realized_high r M hb n (by omega))
  · exact fun x => (e.infH_range ..).mpr (fun v => unram_high_all r M v j hj _)

lemma loc_high (j : ℤ) (hj : 2 < j) : Bijective (M.locH r j) := by
  have h := (arch_abs r M j hj).comp (e.inf_high hb j hj)
  constructor
  · intro x y eq
    refine h.1 (funext fun v => ?_)
    exact (proj_locH r M (.infinite v) j x).symm.trans
      ((congrArg _ eq).trans (proj_locH r M (.infinite v) j y))
  · intro y
    obtain ⟨x,hx⟩ := h.2 (fun v => M.localProj r (.infinite v) j y)
    refine ⟨x, localH_ext _ _ (fun v => ?_)⟩
    cases v using SPlace.cases with
    | finite v _ => exact (finite_vanish r M v j hj).elim ..
    | infinite v =>
      rw [proj_locH]
      exact congrFun hx v

lemma finite_high (j : ℤ) (hj : 2 < j) : Finite (M.H j) := by
  have := finite_localH r M j
  exact Finite.of_injective _ (e.loc_high hb j hj).1

end ExcisionIso

variable (M)
omit [Finite M]

lemma finite_global (hm : Admissible S M) (j : ℤ)
    (hmu : ∀ (L : Type) [Field L] [NumberField L] [Places L]
      (n : ℕ) (hn : SupportedOn S n), Finite ((muS L n hn).H j)) :
    Finite (M.H j) := by
  refine (strict_cochains.half j).finite_adm hm fun p hp => ?_
  have hn := SupportedOn.prime hp
  refine ⟨_,inferInstance,muS.isCyclicOf hn K,?_⟩
  intro U ho _
  obtain ⟨L,_,_,_,_,i,h,e,-⟩ := GalRam.exists_extension U ho
  have o := GalRam.restrict_isOpenEmbedding i h
  exact ⟨_,_,_,inferInstance,_,o,e,
    finite_H_coind _ o (muS.restrictIso i hn) j (hmu L _ hn)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh
