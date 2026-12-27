module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Keel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reciprocity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerCoeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Dual


@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Function
namespace BSD.Common.EC

open Hodge P4
open scoped TensorProduct

variable (E : EC ℚ) {p : Nat.Primes} (K : Base p)

abbrev Hull := (E.cof.over p K.orientation).V

open CRep

abbrev via :=
  E.vpCofIsoOver p K.orientation.toRatAlgHom

/-- Lie chart via Kummer. -/
def moor : Tangent K (E.Hull K) ≃ₗ[K] E.LieOver K :=
  (Tangent.mapIso K (E.via K)).trans ((E.bc (algebraMap ℚ K)).lieChart K)

lemma hullDR : IsDR K (E.Hull K) :=
  (GS.lieComparison K _).isDR.iso (E.via K).symm

lemma via_inv_tensor (v : E.cofShape → ℤ_[p]) :
    (E.via K).inv
      ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (E.tpCofIsoOver p K.orientation.toRatAlgHom).hom v)
      = (fun i => (v i : ℚ_[p])) := by
  rw [← GS.vpCofIsoOver_coe, via, ← LinearMap.comp_apply, ← CRep.hom_comp, Iso.hom_inv_id]; rfl

lemma exp_moor (x : E.boundedOver K) :
    bkExp K _ ((E.moor K).symm (E.padicLogOver K x)) =
      E.kummerCofQ p K.orientation x.val := by
  obtain ⟨z,hz⟩ := H1.mk_surjective (E.kummerCofZ p K.orientation x.val)
  rw [GS.kummerCofQ_apply, ← hz, SHom.H1_mk, bkExp_eq_iff]
  have hk := (E.kummerCofZ_eq_mk_iff ..).mp hz.symm
  have h := ((E.bc (algebraMap ℚ K)).hasLog K x (fun σ =>
    (E.tpCofIsoOver p K.orientation.toRatAlgHom).hom (z σ)) hk).map (E.via K).inv
  have e := funext fun g => E.via_inv_tensor K (z g)
  erw [e] at h
  exact h

def level : DR K (E.Hull K) →ₗ[K] K :=
  (E.readingOver K).comp ((E.moor K).toLinearMap.comp (Tangent.mk K _))

lemma level_eq_iff (x y) : E.level K x = E.level K y ↔
    Tangent.mk K _ x = Tangent.mk K _ y := by
  change E.readingOver K (E.moor K (Tangent.mk K _ x)) =
      E.readingOver K (E.moor K (Tangent.mk K _ y)) ↔ _
  rw [← sub_eq_zero, ← map_sub, readingOver_zero_iff, sub_eq_zero,
    (E.moor K).injective.eq_iff]

lemma exists_level : ∃ x, E.level K x = 1 := by
  let b := E.lieBasisOver K E.readingBasis
  obtain ⟨x,hx⟩ := Tangent.mk_surjective K _ ((E.moor K).symm (b 0))
  refine ⟨x, ?_⟩
  change b.coord 0 (E.moor K (Tangent.mk K _ x)) = _
  rw [hx, LinearEquiv.apply_symm_apply, b.coord_apply, b.repr_self, Finsupp.single_eq_same]

abbrev hullPair := (E.luff_crossZ p).pairQAt K.orientation

/-- Bloch–Kato dual exponential read in the de Rham line via negative pairing. -/
def bkScalar (z : (E.Hull K).H1) : K :=
  -(E.hullPair K).dr K (E.exists_level K).choose (bkDual K _ z).val

lemma bkScalar_eq (u) (hu : E.level K u = 1) (z) :
    E.bkScalar K z = -(E.hullPair K).dr K u (bkDual K _ z).val := by
  rw [bkScalar, neg_inj, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  apply Pair.dr_zero _ _ _ (bkDual K _ z).property
  rw [← Tangent.mk_eq_zero, map_sub, sub_eq_zero, ← level_eq_iff, hu]
  exact (E.exists_level K).choose_spec

/-- This coordinate reads local duality against Kummer of points. -/
lemma keelQ_eq (x : E.boundedOver K) (z) :
    E.keelQ p K.orientation z x.val =
      Algebra.trace ℚ_[p] K (E.readingOver K (E.padicLogOver K x) * E.bkScalar K z) := by
  let a := E.readingOver K (E.padicLogOver K x)
  obtain ⟨u,hu⟩ := E.exists_level K
  have level : E.level K (a • u) = a := by rw [map_smul, hu, smul_eq_mul, mul_one]
  have t : (E.moor K).symm (E.padicLogOver K x) = Tangent.mk K _ (a • u) := by
    apply (E.moor K).injective
    rw [LinearEquiv.apply_symm_apply, ← sub_eq_zero, ← readingOver_zero_iff, map_sub, sub_eq_zero]
    exact level.symm
  rw [keelQ_apply, ← exp_moor, t, Pair.reciprocity K _ (E.hullDR K),
    bkScalar_eq _ _ _ hu, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_neg, map_neg]

def measureD : DR.fil K (E.Hull K) 0 →ₗ[K] K :=
  -(((E.hullPair K).dr K (E.exists_level K).choose).comp
    (Submodule.subtype _))

lemma bkScalar_def (z) :
    E.bkScalar K z = E.measureD K (bkDual K _ z) := rfl

open _root_.Matrix Matrix
private lemma hasVec {R I : Type} [CommRing R] [Fintype I] [DecidableEq I]
    (J : Matrix I I R) (h : J * J = -1) (f : (I → R) →ₗ[R] R) :
    ∃ x, ∀ y, x ⬝ᵥ J *ᵥ y = f y := by
  let l := f.comp (-J).mulVecLin
  refine ⟨fun i => l ((Pi.basisFun R I) i), fun y => ?_⟩
  have a : ∀ z, (fun i => l ((Pi.basisFun R I) i)) ⬝ᵥ z = l z := by
    intro z
    rw [dotProduct_comm]
    simp only [dotProduct, ← smul_eq_mul, ← map_smul, ← map_sum]
    exact congrArg l ((Pi.basisFun R I).sum_repr z)
  rw [a]
  change f (-J *ᵥ J *ᵥ y) = _
  rw [mulVec_mulVec, neg_mul, h, neg_neg, one_mulVec]

lemma hullPair_surj : Surjective (E.hullPair K).map := by
  intro f
  let e := algebraMap ℤ_[p] ℚ_[p]
  let J := (E.luff.map (Int.castRingHom ℤ_[p])).map e
  have h : J * J = -1 := by
    change ((E.luff.map (Int.castRingHom _)).map e) * _ = _
    rw [← Matrix.map_mul, ← Matrix.map_mul, luff_mul_self]
    ext i j
    simp [Matrix.one_apply]
  obtain ⟨x,hx⟩ := hasVec J h f
  exact ⟨x, LinearMap.ext hx⟩

lemma measureD_injective : Injective (E.measureD K) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  apply Subtype.ext
  refine (E.hullPair K).eq_zero_of_dr K (E.hullDR K) (E.hullPair_surj K) y (fun x => ?_)
  let v := (E.exists_level K).choose
  have hv : (E.hullPair K).dr K v y = 0 := neg_eq_zero.mp hy
  have h : x - E.level K x • v ∈ DR.fil K (E.Hull K) 0 := by
    rw [← Tangent.mk_eq_zero, map_sub, sub_eq_zero, ← level_eq_iff, map_smul]
    rw [(E.exists_level K).choose_spec, smul_eq_mul, mul_one]
  have e := (E.hullPair K).dr_zero K h y.property
  rwa [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hv, smul_zero, sub_zero] at e

variable (L : Base p) (h : K ≤ L)

abbrev gate : GalAbs K →ₜ* GalAbs ℚ :=
  GalAbs.ratRest K.orientation

lemma gate_res (g) : gate K (K.res L h g) = gate L g :=
  (K.restrict_ratProlong_apply _).trans
    ((congrArg (ratPlace p).loc (K.iota_res L h g)).trans
      (L.restrict_ratProlong_apply _).symm)

lemma hullρ (g) : (E.Hull K).ρ (K.res L h g) = (E.Hull L).ρ g :=
  congrArg (E.cof.matRep p).V.ρ (gate_res K L h g)

lemma galHull (g) (x) :
    Periods.gal K (E.Hull K) (K.res L h g) x =
    Periods.gal L (E.Hull L) g x := by
  rw [Periods.gal_def, Periods.gal_def, hullρ, K.iota_res]

/-- Extending the base field doesn't change periods. -/
def carry (x : DR K (E.Hull K)) : DR L (E.Hull L) :=
  ⟨x.val, fun g => (E.galHull K L h g _).symm.trans (x.property.1 _), x.property.2⟩

lemma level_carry_base (x : DR (base p) (E.Hull (base p))) :
    E.level K (E.carry (base p) K K.base_le x) =
      algebraMap _ _ (E.level (base p) x) := by
  have e := E.cofLieChartOver_resBase K (Tangent.mk (base p) _ x)
  rw [Tangent.resBase_mk] at e
  change
    ((E.bc (algebraMap ℚ K)).lieChart K) (Tangent.map K (E.vpCofIsoBase K).hom _) =
      E.lieExtendOver ℚ_[p] K (E.moor (base p) (Tangent.mk (base p) _ x)) at e
  rw [GS.vpCofIsoBase, Iso.trans_hom, Tangent.map_comp, LinearMap.comp_apply,
    Tangent.map_mk] at e
  change E.readingOver K (((E.bc (algebraMap ℚ K)).lieChart K)
    (Tangent.map K (E.via K).hom (Tangent.mk K _ _))) = _
  exact (congrArg (E.readingOver K) e).trans
    (E.lieBasisOver_repr_lieExtendOver E.readingBasis _ 0)

def tip : DR K (E.Hull K) :=
  E.carry (base p) K K.base_le (E.exists_level (base p)).choose

lemma tip_level : E.level K (E.tip K) = 1 := by
  rw [tip, level_carry_base, (E.exists_level (base p)).choose_spec, map_one]

/-- Restricting a local cocycle. -/
def haul (z : (E.Hull K).Z1) : (E.Hull L).Z1 :=
  Z1.mk (fun g => z (K.res L h g)) (z.continuous.comp (K.res L h).continuous)
    (by intro g g'; rw [map_mul, z.mul, hullρ])

lemma logChi_res (g) :
    logChi K (K.res L h g) = logChi L g := by
  rw [logChi, logChi, tateChar_apply, tateChar_apply, ← K.cyc_iota, K.iota_res, L.cyc_iota]

lemma haul_dual (z) :
    (bkDual L _ (H1.mk (E.haul K L h z))).val =
      E.carry K L h (bkDual K _ (H1.mk z)).val := by
  apply (bkDual_eq_iff (E.hullDR L) ..).mpr
  intro n
  obtain ⟨u,hu,e⟩ := bkDual_reads (E.hullDR K) z n
  refine ⟨u,hu,fun g => ?_⟩
  have a := e (K.res L h g)
  rw [logChi_res, galHull] at a
  exact a

lemma bkScalar_haul (z) :
    algebraMap _ (BDR p) (E.bkScalar L (H1.mk (E.haul K L h z))) =
      algebraMap _ _ (E.bkScalar K (H1.mk z)) := by
  rw [bkScalar_eq _ _ _ (tip_level ..), bkScalar_eq _ _ _ (tip_level ..), haul_dual,
    map_neg, map_neg, Pair.algebraMap_dr, Pair.algebraMap_dr, Pair.per_def, Pair.per_def]
  rfl
end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
