module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.Weave.Shore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PassBK
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Dual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.DropsRigid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Reach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Hammer

/-!
# Dual exponential coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Twill
namespace Weave

open _root_.CategoryTheory CategoryTheory Patch Common _root_.Matrix Matrix
open Module hiding Finite
open Nat (Primes)
open Hodge P4 CRep

variable (A : AV ℚ) {p : Primes} (K : Base p)

/-! Extend the picture in Moor (`EC.Hull`, `bkScalar`, `haul_dual` etc)
from elliptic curves to abelian varieties. We need some field and
projection compatibility. Parts adapted from Moor and
[the naturality calculation](../../../Common/KummerGeo.lean),
in particular restriction of the dual exponential. -/

namespace Dress

abbrev V := (A.cof.over p K.orientation).V

lemma is_dr : IsDR K (V A K) :=
  (GS.lieComparison K _).isDR.iso
    (A.vpCofIsoOver p K.orientation.toRatAlgHom).symm

local notation "b" => base p
def chart : Tangent K (V A K) ≃ₗ[K] A.LieOver K :=
  (Tangent.mapIso K
    (A.vpCofIsoOver p K.orientation.toRatAlgHom)).trans
    ((A.bc (algebraMap ℚ K)).lieChart K)

def tangent (x : DR K (V A K)) : A.LieOver K :=
  chart A K (Tangent.mk K _ x)

lemma tangent_surj : Function.Surjective (tangent A K) :=
  (chart A K).surjective.comp (Tangent.mk_surjective K _)

/-! Restrict. -/

def carry (x : DR b (V A b)) : DR K (V A K) :=
  DR.map K (resAlign K A.cof).hom (D.resBase .dr K _ x)

lemma carry_val (x : DR b (V A b)) : (carry A K x).val = x.val := by
  exact Periods.map_id p x.val

lemma tangent_carry (x : DR b (V A b)) :
    tangent A K (carry A K x) =
      A.lieExtendOver ℚ_[p] K (tangent A b x) := by
  have e := A.cofLieChartOver_resBase K (Tangent.mk b _ x)
  rw [Tangent.resBase_mk] at e
  refine Eq.trans ?_ e
  change _ = (A.bc (algebraMap ℚ K)).lieChart K
    (Tangent.map K (A.vpCofIsoBase K).hom _)
  rw [GS.vpCofIsoBase,Iso.trans_hom,Tangent.map_comp,
    LinearMap.comp_apply,Tangent.map_mk]
  rfl

def gateway : AlgebraicClosure ℚ_[p] →ₐ[ℚ_[p]] AlgebraicClosure K :=
  K.clos.symm.toAlgHom.restrictScalars ℚ_[p]

lemma gateway_res (g) : GalAbs.restrict (gateway K) g = K.iota g := by
  ext x
  apply (gateway K).injective
  refine (GalAbs.restrict_apply (gateway K) g x).trans ?_
  apply K.clos.injective
  rw [← K.iota_apply]
  exact (congrArg (K.iota g) (K.clos.apply_symm_apply x)).trans
    (K.clos.apply_symm_apply _).symm

lemma gateway_comm (x) :
    gateway K ((base p).orientation x) = K.orientation x := rfl

def reach := A.cof.overResQ p (gateway K) (gateway_comm K)

lemma log_iota (g) : logChi b (K.iota g) = logChi K g := by
  rw [logChi, logChi, tateChar_apply, tateChar_apply]
  rw [K.cyc_iota]

lemma reach_dual (z : (V A b).H1) :
    (bkDual K _ (reach A K z)).val = carry A K (bkDual b _ z).val := by
  obtain ⟨z,rfl⟩ := H1.mk_surjective z
  rw [reach, Coeff.overResQ_mk]
  apply (bkDual_eq_iff (is_dr A K) ..).mpr
  intro n
  have eq : (fun g => (A.cof.overResQZ1 p (gateway K) (gateway_comm K) z) g) =
      fun g => z (K.iota g) := funext fun g => by
    rw [Coeff.overResQZ1_apply,gateway_res]
  have r : ReadsDual K ((A.cof.localRep p).V.res K.iota) (fun g => z (K.iota g))
      (D.resBase .dr K _ (bkDual b _ (H1.mk z)).val) n := by
    obtain ⟨u,hu,e⟩ := bkDual_reads (is_dr A b) z n
    refine ⟨u,hu,fun g => ?_⟩
    have t := e (K.iota g)
    rw [log_iota] at t
    exact t
  refine Eq.mpr (congrArg (fun z => ReadsDual K (V A K) z _ n) eq) ?_
  exact r.map (resAlign K A.cof).hom

/-! The score on Lie vectors, via negative pairing. -/

variable {A} {D : Matrix A.cofShape A.cofShape ℤ_[p]}
variable (P : Coeff.CrossZ p A.cof A.cof D)

def plinth : DR.fil K (V A K) 0 →ₗ[K] A.LieOver K →ₗ[K] K := by
  let f := (-((P.pairQAt K.orientation).dr K).flip).comp
    (DR.fil K (V A K) 0).subtype
  have h : DR.fil K (V A K) 0 ≤ f.flip.ker := by
    intro x hx
    exact LinearMap.ext fun y => neg_eq_zero.mpr
      ((P.pairQAt K.orientation).dr_zero K hx y.property)
  exact ((Tangent.lift K _ h).comp (chart A K).symm.toLinearMap).flip

def ink : (V A K).H1 →ₗ[ℚ_[p]] A.LieOver K →ₗ[K] K :=
  ((plinth K P).restrictScalars ℚ_[p]).comp (bkDual K _)

lemma ink_tangent (z u) :
    ink K P z (tangent A K u) =
      -(P.pairQAt K.orientation).dr K u (bkDual K _ z).val := by
  change plinth K P (bkDual K _ z) (chart A K _) = _
  dsimp only [plinth]
  rw [LinearMap.flip_apply,LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,Tangent.lift_mk]
  rfl

lemma ink_exp (t) : ink K P (bkExp K _ t) = 0 := by
  rw [ink,LinearMap.comp_apply,bkDual_exp (is_dr A K),map_zero]

lemma reach_ink (z t) :
    algebraMap ℚ_[p] K (ink b P z t) =
      ink K P (reach A K z) (A.lieExtendOver ℚ_[p] K t) := by
  obtain ⟨u,rfl⟩ := tangent_surj A b t
  rw [← tangent_carry,ink_tangent,ink_tangent,reach_dual,map_neg,neg_inj]
  apply (algebraMap K (BDR p)).injective
  rw [← IsScalarTower.algebraMap_apply,Pair.algebraMap_dr]
  refine ((P.pairQAt (base p).orientation).algebraMap_dr b _ _).trans ?_
  rw [carry_val, carry_val, Pair.per_def, Pair.per_def]
  rfl

lemma ink_ec (E : EC ℚ) (z t) :
    ink K (A := E.toAV) (E.luff_crossZ p) z t =
      E.readingOver K t * E.bkScalar K z := by
  obtain ⟨u,hu⟩ := E.exists_level K
  have e : E.readingOver K (tangent E.toAV K u) = 1 := hu
  have s : E.readingOver K t • tangent E.toAV K u = t := by
    rw [← sub_eq_zero,← E.readingOver_zero_iff,map_sub,map_smul,e,smul_eq_mul,mul_one,sub_self]
  nth_rw 1 [← s]
  rw [map_smul,ink_tangent,E.bkScalar_eq K _ hu]
  rfl

end Dress

/-! Block compatibility of pairings on periods. -/

section

variable {I : Type} [Fintype I]
variable {V W : CRep ℚ_[p] (GalAbs K)} [Module.Finite ℚ_[p] V] [Module.Finite ℚ_[p] W]
variable {K}
variable (P : Pair V V (tateQ K p 1)) (Q : Pair W W (tateQ K p 1))
variable (f : I → (V ⟶ W)) (d : I → I → ℤ)
variable (e : ∀ x y, P.map x y = ∑ i, ∑ k, d i k • Q.map (f i x) (f k y))
include e

lemma decompose_per (x y) :
    P.per K x y =
      ∑ i, ∑ k, d i k • Q.per K (Periods.map p (f i).hom x) (Periods.map p (f k).hom y) := by
  induction x using Periods.induction with
  | add x z hx hz =>
    simp only [map_add, LinearMap.add_apply,smul_add, Finset.sum_add_distrib,hx,hz]
  | term c x =>
    simp only [map_smul, LinearMap.smul_apply, Periods.map_pure, Pair.per_pure_left,
      Periods.map_apply]
    have r : P.map x = ∑ i, ∑ k, d i k • (Q.map (f i x)).comp (f k).hom := by
      ext
      simp only [LinearMap.sum_apply]
      exact e ..
    rw [r]
    simp only [map_sum,map_zsmul,Finset.smul_sum,smul_comm c]

lemma decompose_dr (x y) :
    P.dr K x y =
      ∑ i, ∑ k, d i k • Q.dr K (DR.map K (f i) x) (DR.map K (f k) y) := by
  apply (algebraMap K (BDR p)).injective
  rw [Pair.algebraMap_dr,decompose_per P Q f d e]
  simp only [map_sum,map_zsmul,Pair.algebraMap_dr,Finset.sum_mul, smul_mul_assoc]
  rfl

end

open Dress

namespace Shore

variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : EC ℚ} {A} {ρ : RepMat Γ I ℤ} {w : Weave E A ρ}
variable {K}
variable (t : w.Shore K.orientation)

def thread (i : I) : V A K ⟶ V E.toAV K :=
  ((w.proj i).geoMat_equivariant p K.orientation.toRatAlgHom
    (t.u i) (t.projects i)).Vhom

lemma thread_square (i) :
    t.thread i ≫ (E.vpCofIsoOver p K.orientation.toRatAlgHom).hom =
     (A.vpCofIsoOver p K.orientation.toRatAlgHom).hom ≫ (t.u i).onVpRep p :=
  (w.proj i).vpCofIsoOver_sq p K.orientation.toRatAlgHom
    (t.u i) (t.projects i)

lemma thread_tangent (i x) :
    tangent E.toAV K (DR.map K (t.thread i) x) = (t.u i).lie (tangent A K x) := by
  change GS.lieChart K _
    (Tangent.map K (E.vpCofIsoOver p K.orientation.toRatAlgHom).hom
      (Tangent.mk K _ (DR.map K (t.thread i) x))) = _
  rw [← Tangent.map_mk, ← LinearMap.comp_apply, ← Tangent.map_comp,t.thread_square,
    Tangent.map_comp,LinearMap.comp_apply,GS.lieChart_map]
  rfl

lemma thread_apply (i x a) :
    t.thread i x a = w.frame ℚ_[p] x (i,a) := by
  rw [frame_apply, ← cast_map (algebraMap ℤ_[p] ℚ_[p])]
  rfl

lemma thread_inc (i z) :
    (t.thread i).H1 ((A.cof.over p K.orientation).inc.H1 z) =
      (E.cof.over p K.orientation).inc.H1 ((t.project p i).H1 z) := by
  cases z
  rw [SHom.H1_mk,Hom.H1_mk,Hom.H1_mk,SHom.H1_mk]
  congr 1
  ext σ a
  rw [SHom.Z1_apply,Hom.Z1_apply,Hom.Z1_apply,SHom.Z1_apply]
  rw [t.thread_apply,MatRep.inc_apply,MatRep.inc_apply]
  dsimp only
  rw [t.project_apply]
  exact congrFun (w.frame_map (algebraMap ℤ_[p] ℚ_[p]) _) (i,a)

lemma thread_kummer (i) (x : Bay A.toGS K) :
    (t.thread i).H1 (A.kummerCofQ p K.orientation x.val) =
      E.kummerCofQ p K.orientation (t.pt i x).val := by
  rw [A.kummerCofQ_apply,t.thread_inc,t.project_kummer,E.kummerCofQ_apply]

variable {d : Matrix I I ℤ} (hd : Pattern ρ d)

lemma thread_pairs (x y) :
    ((w.cross_inv p hd).pairQAt K.orientation).map x y =
      ∑ i, ∑ k, d i k • (E.hullPair K).map (t.thread i x) (t.thread k y) := by
  let a := algebraMap ℤ_[p] ℚ_[p]
  change x ⬝ᵥ (((w.cross d p).map a) *ᵥ y) = _
  rw [cross,Matrix.map_mul,Matrix.map_mul,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec]
  have r : (kronecker (d.castInt ℤ_[p]) (E.luff.castInt _)).map a =
      kronecker (d.castInt ℚ_[p]) ((E.luff.castInt _).map a) := by
    ext
    simp only [Matrix.map_apply, kronecker,kroneckerMap_apply,map_mul]
    rw [show d.castInt ℚ_[p] = _ from (cast_map a d).symm]
    rfl
  rw [r,transpose_map,vecMul_transpose,kron_dot]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    (zsmul_eq_mul ((E.hullPair K).map (t.thread i x) (t.thread k y) : ℚ_[p]) (d i k)).symm

/-- Descent formula. -/
lemma score_over (z x) :
    ink K (w.cross_inv p hd) z x =
      ∑ i, ∑ k, d i k • (E.readingOver K ((t.u i).lie x) *
        E.bkScalar K ((t.thread k).H1 z)) := by
  obtain ⟨u,rfl⟩ := tangent_surj A K x
  rw [ink_tangent,decompose_dr _ _ _ _ (t.thread_pairs hd)]
  simp_rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← ink_ec, ← t.thread_tangent,ink_tangent,
    bkDual_map (is_dr A K) (is_dr E.toAV K),smul_neg]

lemma score_split (z x) :
    algebraMap ℚ_[p] K (ink (base p) (w.cross_inv p hd) z x) =
      ∑ i, ∑ k, d i k • (E.readingOver K
        ((t.u i).lie (A.lieExtendOver ℚ_[p] K x)) *
        E.bkScalar K ((t.thread k).H1 (reach A K z))) := by
  rw [reach_ink,t.score_over hd]

include t

lemma cup_split (z) (x : Bay A.toGS K) :
    tateQ.inv p K.orientation (((w.cross_inv p hd).pairQAt K.orientation).cup
        (A.kummerCofQ p K.orientation x.val) z) =
      Algebra.trace ℚ_[p] K (ink K (w.cross_inv p hd) z (A.padicLogOver K x)) := by
  rw [decompose _ (E.hullPair K) t.thread (fun i k => d i k)
      (by simp only [Int.cast_smul_eq_zsmul]; exact t.thread_pairs hd), t.score_over hd]
  simp only [Int.cast_smul_eq_zsmul,map_sum,map_zsmul,t.thread_kummer]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have e : E.padicLogOver K (t.pt i x) = (t.u i).lie (A.padicLogOver K x) :=
    (t.u i).padicLog_bounded x
  rw [← e, ← E.keelQ_eq,E.keelQ_apply]

lemma cup (z) (x : A.boundedOver ℚ_[p]) :
    tateQ.inv p (base p).orientation (((w.cross_inv p hd).pairQAt _).cup
        (A.kummerCofQ p _ x.val) z) =
      ink (base p) (w.cross_inv p hd) z (A.padicLogOver ℚ_[p] x) := by
  obtain ⟨y,hy⟩ := extends_log K x
  apply nsmul_right_injective (show finrank ℚ_[p] K ≠ 0 from finrank_pos.ne')
  dsimp only
  rw [← Coeff.CrossZ.inv_cup_pairQAt_res _ (gateway K) (gateway_comm K),
    GS.overResQ_kummerCofQ, ← hy.point,t.cup_split hd,hy.lie,← Algebra.trace_algebraMap,
    reach_ink]
  rfl

end Shore
end Weave
end BSD.P6.Twill

/-! ## Common score lemmas -/

namespace BSD.P6.Twill

namespace Weave

open _root_.CategoryTheory CategoryTheory Patch Common _root_.Matrix Matrix
open Module hiding Finite
open Nat (Primes)
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : EC ℚ} {A : AV ℚ} {p : Primes} {S : Finset Primes}
variable {ρ : RepMat Γ I ℤ} {e : ℤ} {y : E.cofShape → ℤ}
variable {v : Basis I ℂ (I → ℂ)} {ν : I → Γ →* ℂ} {j : Warp p}
local notation "Ω" => AlgebraicClosure ℚ
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "H" => I × E.cofShape
variable (w : Weave E A ρ)

open Hodge P4 CRep Dress
local notation "W" => MatRep.V (A.cof.matRep p)

/-! Undoing multiplication of the cocycle columns by `u`. -/

section
variable (Y : Basis I ℤ A.cof.plus) (Z : I → (A.cof.matRep p).V.Z1)
variable (arch : ∀ i, Z i qbarConj = 0) {u : ℤ_[p]} (hu : u ≠ 0)
omit [DecidableEq I] [Fintype I]

def wash (u : R) : I → (W).Z1 := fun i => (u : K)⁻¹ • Z i

lemma wash_arch (u : R) (i) (hz : Z i qbarConj = 0) :
    wash Z u i qbarConj = 0 := by
  change (u : K)⁻¹ • Z i qbarConj = _
  rw [hz,smul_zero]

def drops (hu : u ≠ 0) : I ⊕ I → Kˣ :=
  Sum.elim (fun _ => 1) (fun _ => Units.mk0 (u : K) (by simpa))

lemma wash_keys :
    A.keys p Y Z = drops (I := I) hu • A.keys p Y (wash Z u) := by
  have un : (u : K) ≠ 0 := by simpa
  funext i
  cases i with
  | inl _ => exact (one_smul K _).symm
  | inr i =>
    change _ = (u : K) • (u : K)⁻¹ • A.keys p Y Z (.inr i)
    rw [smul_smul,mul_inv_cancel₀ un,one_smul]

include hu in
lemma wash_li :
    LinearIndependent K (A.keys p Y Z) ↔
      LinearIndependent K (A.keys p Y (wash Z u)) := by
  rw [wash_keys Y Z hu]
  refine ⟨fun h => ?_, fun h => h.units_smul _⟩
  simpa using h.units_smul (drops (I := I) hu)⁻¹

end

omit [DecidableEq I] in
lemma wash_mag (Y : Basis I ℤ A.cof.plus) (Z : I → (W).Z1)
    (arch : ∀ i, Z i qbarConj = 0) {u : R} (hu : u ≠ 0)
    (mem : p ∈ S) (small : A.cof.Small S p) (rig : A.cof.Rigid p) (full : A.cof.Full p)
    (card : Nat.card (I ⊕ I) = Nat.card A.cof.ι)
    (li : LinearIndependent K (A.keys p Y (wash Z u))) :
    A.cof.Mag S p (A.keys p Y Z) =
      A.cof.Mag S p (A.keys p Y (wash Z u)) + (u.valuation : ℤ) * Fintype.card I := by
  have b := rig.based mem small full card
    (A.keys_strict p Y _ (fun i => wash_arch Z u i (arch i))) li
  rw [wash_keys Y Z hu]
  refine (Coeff.Mag_scale small b
    (fun i => drops hu i) (fun i => (drops hu i).ne_zero)).trans ?_
  simp [Fintype.prod_sum_type,drops,Padic.valuation_pow,mul_comm]

/-! Putting the scores to work. -/

variable {D : Matrix A.cofShape A.cofShape ℤ_[p]}

def score (P : Coeff.CrossZ p A.cof A.cof D) : A.Score p :=
  ink (base p) P

lemma score_kill (P : Coeff.CrossZ p A.cof A.cof D) (x : A.boundedOver K) :
    score P (A.kummerCofQ p (ratPlace p).prolong.toRingHom x.val) = 0 := by
  rw [A.kummer_bkExp]
  exact ink_exp _ P _

lemma reaches_ec (E : EC ℚ) (p : Primes) : E.Reaches p (score (E.luff_crossZ p)) := by
  apply E.reaches p (E.luff_crossZ p) (E.luff_cast_transpose _) _ _
  · refine ⟨fun z x => ?_,score_kill _⟩
    have eq := E.keelQ_eq (base p) x z
    rw [EC.keelQ_apply, ← ink_ec] at eq
    exact ((eq).trans (Algebra.trace_self_apply _)).symm
  · exact ((Int.castRingHom ℤ_[p]).map_det E.luff) ▸
      (show IsUnit E.luff.det from E.det_luff ▸ isUnit_one).map _

lemma reaches_shore {w : Weave E A ρ} {d} (hd : Pattern ρ d)
    {L : Base p} (t : w.Shore L.orientation) :
    A.Reaches p (score (w.cross_inv p hd)) :=
  A.reaches p _ (w.cross_alt p hd) (w.cross_unit p hd) _
    ⟨fun z x => (t.cup hd z x).symm,score_kill _⟩

def restrictZ (N : Base p) (c : (W).Z1) : (Dress.V A N).Z1 :=
  (W).restZ1 (GalAbs.ratRest N.orientation) c

lemma reach_restrict (N : Base p) (c : (W).Z1) :
    reach A N (H1.mk (restrictZ (base p) c)) = H1.mk (restrictZ N c) := by
  rw [reach,Coeff.overResQ_mk]
  congr 1
  ext σ a
  rw [Coeff.overResQZ1_apply]
  change c (GalAbs.ratRest _ _) _ = c (GalAbs.ratRest _ _) _
  rw [GalAbs.ratRest_restrict _ (gateway_comm N)]

omit [Fintype I] [DecidableEq I] in
lemma grid_apply (P : Coeff.CrossZ p A.cof A.cof D) (b : Basis I ℚ A.Lie)
    (Z : I → (W).Z1) (i k : I) :
    A.grid p (score P) b Z i k =
      ink (base p) P (H1.mk (restrictZ (base p) (Z k))) (A.lieBasisOver K b i) := by
  rfl

omit [Fintype I] [DecidableEq I] in
lemma grid_wash (o : A.Score p) (b : Basis I ℚ A.Lie)
    (Z : I → (W).Z1) {u : R} (hu : u ≠ 0) :
    (u : K) • A.grid p o b (wash Z u) = A.grid p o b Z := by
  ext i k
  have un : (u : K) ≠ 0 := by simpa
  rw [Matrix.smul_apply, AV.grid, AV.grid, of_apply, of_apply, wash, map_smul,
    map_smul, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ un, one_smul]

end Weave
end BSD.P6.Twill

end OAI.NumberTheory.BirchSwinnertonDyer
