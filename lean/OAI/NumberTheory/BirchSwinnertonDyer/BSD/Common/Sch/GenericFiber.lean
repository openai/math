module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
# The generic fiber of a locally quasi-finite morphism
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace Sch

set_option backward.isDefEq.respectTransparency false

variable {X Y : Sch R} {f : R →+* S} {g : R →+* T}

lemma specMap_pb (i : S →+* T) (h : i.comp f = g) :
    IsPullback ((spec g).probe (specId g)) (spMap i) (specMap i h).scheme.left
      ((spec f).probe (specId f)) :=
  .of_horiz_isIso ⟨(probe_ofPt _).trans (probe_map i h (specId f))⟩

lemma PtPullback.probe {u : X ⟶ Y} {y : Y.pt f} {x : X.pt g}
    {i : S →+* T} {h : i.comp f = g}
    (pb : PtPullback (X.ofPt x) (specMap i h) u (Y.ofPt y)) :
    IsPullback (X.probe x) (spMap i) u.scheme.left (Y.probe y) := by
  rw [← probe_ofPt, ← probe_ofPt y]
  exact (specMap_pb i h).paste_horiz pb.scheme

lemma lqf_incomparable {A B : Scheme} (w : A ⟶ B) [LocallyQuasiFinite w] {p q : A}
    (sp : p ⤳ q) (h : w p = w q) : p = q := by
  let s := w ⁻¹' {w q}
  have : DiscreteTopology s := isDiscrete_iff_discreteTopology.mp
    (w.isDiscrete_preimage_singleton _)
  have : (⟨p,h⟩ : s) ⤳ ⟨q,rfl⟩ := Topology.IsInducing.subtypeVal.specializes_iff.mp sp
  exact congrArg Subtype.val this.eq

variable [AlgebraicGeometry.IsIntegral X.scheme.left]
  [AlgebraicGeometry.IsIntegral Y.scheme.left]

namespace NatHom

variable (u : X ⟶ Y) [hd : IsDominant u.scheme.left] [LocallyQuasiFinite u.scheme.left]

lemma generic_of_app {x : X.pt f} (hx : Y.Generic (u.app f x)) : X.Generic x := by
  intro p
  apply Eq.symm
  apply lqf_incomparable u.scheme.left (genericPoint_specializes _)
  rw [(dominant_iff_generic _).mp hd, ← hx p, probe_app]
  rfl

lemma pb_eta :
    PtPullback (X.ofPt X.eta) (specMap _ u.ffMap.comp_algebraMap) u (Y.ofPt Y.eta) where
  w := by
    rw [ofPt_comp, specMap_ofPt]
    exact congrArg _ u.map_ffMap.symm
  ext h _ := Subtype.ext (X.eta_inj h)
  lift {S} _ {f} x i e := by
    have : X.Generic x := u.generic_of_app (e.symm ▸ Y.generic_eta.map _ i.property)
    obtain ⟨j,h,rfl⟩ := this.exists_map_eta
    rw [u.naturality] at e
    have eq : u.app _ X.eta = Y.map _ u.ffMap.comp_algebraMap Y.eta := u.map_ffMap.symm
    rw [eq, map_map] at e
    exact ⟨⟨j,h⟩, rfl, Subtype.ext (Y.eta_inj e)⟩

lemma genericFiber :
    IsPullback (X.probe X.eta) (spMap u.ffMap.toRingHom) u.scheme.left (Y.probe Y.eta) :=
  u.pb_eta.probe

lemma ffMap_prop (P : MorphismProperty Scheme.{0})
    {Q : ∀ {S T : Type}, [CommRing S] → [CommRing T] → (S →+* T) → Prop}
    [P.IsStableUnderBaseChange] [HasRingHomProperty P Q] (hu : P u.scheme.left) :
    Q u.ffMap.toRingHom :=
  (HasRingHomProperty.Spec_iff (P := P)).mp
    (MorphismProperty.of_isPullback u.genericFiber hu)

lemma ffMap_finite :
    letI := u.ffMap.toRingHom.toAlgebra
    Module.Finite Y.ff X.ff := by
  let := u.ffMap.toRingHom.toAlgebra
  have : Algebra.QuasiFinite Y.ff X.ff :=
    u.ffMap_prop (@LocallyQuasiFinite) inferInstance
  exact .of_quasiFinite

lemma genericDegree_pos : 0 < u.genericDegree := by
  let := u.ffMap.toRingHom.toAlgebra
  have := u.ffMap_finite
  exact Module.finrank_pos

lemma ffMap_separable [FormallyUnramified u.scheme.left] :
    letI := u.ffMap.toRingHom.toAlgebra
    Algebra.IsSeparable Y.ff X.ff := by
  let := u.ffMap.toRingHom.toAlgebra
  have : Algebra.FormallyUnramified Y.ff X.ff :=
    u.ffMap_prop (@FormallyUnramified) inferInstance
  have := u.ffMap_finite
  exact Algebra.FormallyUnramified.isSeparable _ _

lemma genericDegree_one_iff_lift :
    u.genericDegree = 1 ↔ Y.eta ∈ Set.range (u.onPts Y.ff) := by
  rw [genericDegree_one_iff]
  constructor
  · intro h
    let e := AlgEquiv.ofBijective u.ffMap h
    refine ⟨X.mapPts e.symm.toAlgHom X.eta, ?_⟩
    have : e.symm.toAlgHom.comp u.ffMap = AlgHom.id _ _ :=
      AlgHom.ext (fun x => e.symm_apply_apply x)
    rw [onPts_mapPts, ← u.map_ffMap, mapPts_mapPts, this, mapPts_id]
  · rintro ⟨x,h⟩
    have ha : Y.Generic (u.onPts Y.ff x) := h.symm ▸ Y.generic_eta
    have hx := u.generic_of_app ha
    obtain ⟨i,rfl⟩ := hx.exists_mapPts_eta
    rw [onPts_mapPts, ← u.map_ffMap, mapPts_mapPts] at h
    have e := Y.eta_inj' (h.trans (Y.mapPts_id _).symm)
    exact ⟨u.ffMap.injective, fun z => ⟨i z, i.injective (DFunLike.congr_fun e (i z))⟩⟩

omit [LocallyQuasiFinite u.scheme.left] in
lemma genericDegree_open [IsOpenImmersion u.scheme.left] : u.genericDegree = 1 := by
  apply u.genericDegree_one_iff_lift.mpr
  apply (u.range_app_local _).mpr
  rw [support_eta]
  exact ⟨_, (dominant_iff_generic _).mp hd⟩

lemma fiber_generic_equiv (i : Y.ff →+* S) (h : i.comp (algebraMap R Y.ff) = f) :
    letI := u.ffMap.toRingHom.toAlgebra
    letI := i.toAlgebra
    Nonempty ((X.ff →ₐ[Y.ff] S) ≃ {x // u.app f x = Y.map i h Y.eta}) := by
  let := u.ffMap.toRingHom.toAlgebra
  let := i.toAlgebra
  have w (j : X.ff →ₐ[Y.ff] S) : j.toRingHom.comp u.ffMap.toRingHom = i := j.comp_algebraMap
  have k (j : X.ff →ₐ[Y.ff] S) : j.toRingHom.comp (algebraMap R X.ff) = f := by
    rw [← u.ffMap.comp_algebraMap, ← RingHom.comp_assoc]
    exact (congrArg (·.comp (algebraMap R Y.ff)) (w j)).trans h
  have mem (j : X.ff →ₐ[Y.ff] S) :
      u.app f (X.map _ (k j) X.eta) = Y.map i h Y.eta := by
    have eq : u.app _ X.eta = Y.map _ u.ffMap.comp_algebraMap Y.eta := u.map_ffMap.symm
    rw [u.naturality, eq]
    exact Y.map_map_eq (w j) _
  refine ⟨Equiv.ofBijective (fun j => ⟨_,mem j⟩) ⟨?_,?_⟩⟩
  · intro j j' e
    exact AlgHom.coe_ringHom_injective (X.eta_inj (congrArg Subtype.val e))
  · rintro ⟨x,hx⟩
    obtain ⟨⟨j,kj⟩,e₁,e₂⟩ := u.pb_eta.lift x ⟨i,h⟩ hx
    have e : j.comp u.ffMap.toRingHom = i := congrArg Subtype.val e₂
    exact ⟨⟨j, DFunLike.congr_fun e⟩, Subtype.ext e₁⟩

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {a : R →+* Ω} {y : Y.pt a}

lemma card_fiber_generic (hy : Y.Generic y) :
    letI := u.ffMap.toRingHom.toAlgebra
    Nat.card {x // u.app a x = y} = Field.finSepDegree Y.ff X.ff := by
  obtain ⟨i,h,rfl⟩ := hy.exists_map_eta
  let := i.toAlgebra
  let := u.ffMap.toRingHom.toAlgebra
  have := u.ffMap_finite
  exact ((Field.finSepDegree_eq_of_isAlgClosed Y.ff X.ff Ω).trans
    (Nat.card_congr (u.fiber_generic_equiv i h).some)).symm

lemma card_fiber_generic_dvd (hy : Y.Generic y) :
    Nat.card {x // u.app a x = y} ∣ u.genericDegree := by
  let := u.ffMap.toRingHom.toAlgebra
  rw [u.card_fiber_generic hy]
  exact Field.finSepDegree_dvd_finrank _ _

lemma card_fiber_generic_eq (hy : Y.Generic y) [FormallyUnramified u.scheme.left] :
    Nat.card {x // u.app a x = y} = u.genericDegree := by
  let := u.ffMap.toRingHom.toAlgebra
  have := u.ffMap_separable
  exact (u.card_fiber_generic hy).trans (Field.finSepDegree_eq_finrank_of_isSeparable _ _)

lemma card_fiber_generic_mul (hy : Y.Generic y) (q : ℕ) [ExpChar Ω q] :
    ∃ n : ℕ, Nat.card {x // u.app a x = y} * q ^ n = u.genericDegree := by
  obtain ⟨i,-⟩ := hy.exists_map_eta
  let := u.ffMap.toRingHom.toAlgebra
  have := u.ffMap_finite
  have := i.expChar i.injective q
  obtain ⟨n,e⟩ := finInsepDegree_eq_pow Y.ff X.ff q
  refine ⟨n, ?_⟩
  rw [u.card_fiber_generic hy, ← e]
  exact Field.finSepDegree_mul_finInsepDegree _ _

lemma card_fiber_generic_pos (hy : Y.Generic y) :
    0 < Nat.card {x // u.app a x = y} :=
  Nat.pos_of_dvd_of_pos (u.card_fiber_generic_dvd hy) u.genericDegree_pos

end NatHom

lemma finrank_spMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S] (x : PrimeSpectrum R) :
    (spMap (algebraMap R S)).finrank x = Module.finrank R S := by
  refine (Scheme.Hom.finrank_SpecMap_algebraMap R S x).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  simp

namespace NatHom

variable (u : X ⟶ Y) [IsDominant u.scheme.left]

section

variable [LocallyQuasiFinite u.scheme.left]

lemma finrank_genericFiber (p : PrimeSpectrum Y.ff) :
    (spMap u.ffMap.toRingHom).finrank p = u.genericDegree := by
  let := u.ffMap.toRingHom.toAlgebra
  have := u.ffMap_finite
  exact finrank_spMap _ _ _

lemma finrank_pullback_generic {y : Y.pt f} (hy : Y.Generic y) {P : Scheme}
    {i : P ⟶ X.scheme.left} {w : P ⟶ Spec (.of S)}
    (sq : IsPullback i w u.scheme.left (Y.probe y)) (p : PrimeSpectrum S) :
    w.finrank p = u.genericDegree := by
  obtain ⟨j,h,rfl⟩ := hy.exists_map_eta
  rw [probe_map] at sq
  have : IsFinite (spMap u.ffMap.toRingHom) := (IsFinite.SpecMap_iff _).mpr u.ffMap_finite
  have : Flat (spMap u.ffMap.toRingHom) := by infer_instance
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ (sq.of_right' u.genericFiber) p).trans
    (u.finrank_genericFiber _)

lemma genericDegree_pullback {W Z : Sch S} [AlgebraicGeometry.IsIntegral W.scheme.left]
    [AlgebraicGeometry.IsIntegral Z.scheme.left]
    (v : W ⟶ Z) [IsDominant v.scheme.left]
    {i : W.scheme.left ⟶ X.scheme.left} {j : Z.scheme.left ⟶ Y.scheme.left} [IsDominant j]
    (sq : IsPullback i v.scheme.left u.scheme.left j) :
    v.genericDegree = u.genericDegree := by
  have : LocallyQuasiFinite v.scheme.left :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) sq inferInstance
  obtain ⟨a,y,hy⟩ := exists_probe (Z.probe Z.eta ≫ j)
  have gen : Y.Generic y := by
    intro p
    rw [hy, Scheme.Hom.comp_apply, Z.generic_eta]
    exact (dominant_iff_generic _).mp inferInstance
  have pb := v.genericFiber.paste_horiz sq
  rw [← hy] at pb
  rw [← v.finrank_genericFiber ⊥]
  exact u.finrank_pullback_generic gen pb _

lemma genericDegree_bc (a : R →+* S) [IsDominant (Y.bcProj a)]
    [AlgebraicGeometry.IsIntegral (X.bc a).scheme.left]
    [AlgebraicGeometry.IsIntegral (Y.bc a).scheme.left]
    [IsDominant (u.bc a).scheme.left] :
    (u.bc a).genericDegree = u.genericDegree :=
  u.genericDegree_pullback _ (isPullback_bcProj u a).flip

end

variable [IsFinite u.scheme.left] [Flat u.scheme.left]

lemma finrank_generic :
    u.scheme.left.finrank (genericPoint Y.scheme.left) = u.genericDegree := by
  rw [← Y.generic_eta (⊥ : PrimeSpectrum Y.ff), ← Scheme.Hom.finrank_of_isPullback _ _ _ _ u.genericFiber]
  exact u.finrank_genericFiber _

variable [LocallyOfFinitePresentation u.scheme.left]

lemma finrank_eq (p : Y.scheme.left) : u.scheme.left.finrank p = u.genericDegree :=
  (u.scheme.left.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace p _).trans
    u.finrank_generic

lemma isIso_iff_genericDegree : IsIso u ↔ u.genericDegree = 1 := by
  rw [← isIso_scheme_iff, Scheme.Hom.isIso_iff_finrank_eq]
  constructor
  · intro h
    rw [← u.finrank_generic, h, Pi.one_apply]
  · intro h
    funext p
    exact (u.finrank_eq p).trans h

end NatHom

end Sch

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
