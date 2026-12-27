module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PassBK
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Dual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.LieHomOver

/-!
# De Rham and archimedean comparison along a tilt

On embedding the transport scalar on Lie through an absolute Galois element
at p we pick up the local sign. This cancels the change of test character in
the dual-exponential prescription, in every embedding.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P6 Patch Brand _root_.CategoryTheory CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology
open Hodge _root_.Matrix Matrix CRep
variable {p : Primes} {A E : EC ℚ} {τ σ : Branch p}
variable (T : Tilt A E τ σ) {y : A.cofShape → ℤ} {y' : E.cofShape → ℤ}


section Lie
variable {F F' : Type} [CommRing F] [CommRing F'] [Algebra ℚ F] [Algebra ℚ F']
variable (v : A.HomOver E.toGS F)
private def pitch : F := LinearMap.toMatrix (A.lieBasisOver F A.readingBasis)
  (E.lieBasisOver F E.readingBasis) v.lie 0 0

private lemma plays (x) : E.readingOver F (v.lie x) = pitch v * A.readingOver F x := by
  have h := congrFun (LinearMap.toMatrix_mulVec_repr
    (A.lieBasisOver F A.readingBasis)
    (E.lieBasisOver F E.readingBasis) v.lie x) 0
  rw [mulVec,dotProduct, Fin.sum_univ_one] at h
  exact h.symm

private lemma base_map (i : F →ₐ[ℚ] F') :
    pitch (v.mapOver i) = i (pitch v) := by
  rw [pitch,v.mapOver_lie_matrix]; rfl

end Lie

private lemma char (g : Γ) :
    g (pitch T.u) = T.α g * pitch T.u := by
  change g.toAlgHom _ = _
  rw [← base_map,show T.u.mapOver g.toAlgHom = _ from T.law g]
  rw [pitch, GS.zsmul_lie,map_zsmul,Matrix.smul_apply,zsmul_eq_mul]
  rfl

private lemma period (L : T.Link y y') :
    L.d * E.readingPeriod y' = qbarComplex (pitch T.u) * A.readingPeriod y := by
  rw [readingPeriod,← zsmul_eq_mul,← map_zsmul,← map_zsmul,← L.mul]
  change E.readingOver ℂ (E.perZ ((T.u.mapOver qbarComplex).bettiMat *ᵥ y)) = _
  rw [GS.NatHom.bettiMat_perZ,plays,base_map]
  rfl

section Over
variable {K : Base p}

private def descended (v : A.HomOver E.toGS K) : Prop :=
  T.u.mapOver K.ratProlong = v.extendOver (AlgebraicClosure K)

private lemma desc (hs : ∀ g, T.α (gate K g) = 1) :
    ∃ v : A.HomOver E.toGS K, descended T v := by
  have h (σ : GalAbs K) : (T.u.mapOver K.ratProlong).gal (σ.restrictScalars ℚ) =
      T.u.mapOver K.ratProlong := by
    have hs' : T.u.mapOver (gate K σ).toAlgHom = T.u :=
      (T.law _).trans (by rw [hs,one_smul])
    unfold GS.NatHom.gal
    conv_rhs => rw [← hs']
    rw [GS.NatHom.mapOver_mapOver,GS.NatHom.mapOver_mapOver]
    congr 1
    ext x
    exact (GalAbs.restrict_apply K.ratProlong σ x).symm
  obtain ⟨v,hv⟩ := GS.hom_descent_extendOver K _ h
  exact ⟨v,hv.symm⟩

variable (v : A.HomOver E.toGS K)

private lemma warp (hv : descended T v)
    (j : Warp p) (g : GalAbs ℚ_[p]) :
    j.iso (g (algebraMap K _ (pitch v))) =
      T.α ((ratPlace p).loc g) * qbarComplex (pitch T.u) := by
  have h : K.ratProlong (pitch T.u) = algebraMap K _ (pitch v) := by
    rw [← base_map,hv,GS.NatHom.extendOver,base_map]
    rfl
  erw [← K.clos.commutes,← h,K.clos_ratProlong,← GalAbs.restrict_apply,
    j.compat,T.char,map_mul,map_intCast]
  rfl

private def send : A.Hull K ⟶ E.Hull K :=
  (A.via K).hom ≫ v.onVpRep p ≫ (E.via K).inv

private lemma sends (hv : descended T v) (x) :
    send v x = T.mat.castInt ℚ_[p] *ᵥ x := by
  have h : (E.via K).hom (T.mat.castInt ℚ_[p] *ᵥ x) =
      v.onVp p ((A.via K).hom x) :=
    T.u.vpCofIsoOver_geo p K.ratProlong v hv x
  change (E.via K).inv (v.onVp p ((A.via K).hom x)) = _
  rw [← h,← LinearMap.comp_apply,← CRep.hom_comp,Iso.hom_inv_id]; rfl

private lemma level (x) :
    E.level K (DR.map K (send v) x) = pitch v * A.level K x := by
  change E.readingOver K ((GS.lieChart K _) (Tangent.map K (E.via K).hom
      (Tangent.mk K _ (DR.map K (send v) x)))) = _
  rw [← Tangent.map_mk,← LinearMap.comp_apply,← Tangent.map_comp,
    send,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    Tangent.map_comp,LinearMap.comp_apply,GS.lieChart_map,plays]
  rfl

private lemma pair_eq (A : EC ℚ) (K : Base p) (a b) :
    (A.hullPair K).map a b = A.brace (R := ℚ_[p]) a b := by
  let e := algebraMap ℤ_[p] ℚ_[p]
  change a ⬝ᵥ ((A.luff.map (Int.castRingHom ℤ_[p])).map e) *ᵥ b = _
  rw [show (A.luff.map (Int.castRingHom ℤ_[p])).map e =
    A.luff.castInt ℚ_[p] by ext; simp]
  rfl

private lemma per (hv : descended T v) (L : T.Link y y') (a b) :
    (E.hullPair K).per K (Periods.map p (send v).hom a) (Periods.map p (send v).hom b) =
      (L.d * L.k) • (A.hullPair K).per K a b := by
  induction a using Periods.induction with
  | add a t ha ht =>
      rw [map_add,map_add,LinearMap.add_apply,ha,ht,map_add,LinearMap.add_apply,smul_add]
  | term c w =>
      have h : ((E.hullPair K).map (send v w)).comp (send v).hom =
          (L.d * L.k) • (A.hullPair K).map w := by
        refine LinearMap.ext (fun z => ?_)
        rw [LinearMap.comp_apply,LinearMap.smul_apply,pair_eq,pair_eq,T.sends v hv,T.sends v hv]
        rw [L.both ℚ_[p],zsmul_eq_mul,Int.cast_mul]
      rw [map_smul,Periods.map_pure,map_smul,LinearMap.smul_apply,
        Pair.per_pure_left,Periods.map_apply,h,map_zsmul,
        map_smul,LinearMap.smul_apply,Pair.per_pure_left,smul_comm]

private lemma dr (hv : descended T v) (L : T.Link y y') (a b) :
    (E.hullPair K).dr K (DR.map K (send v) a) (DR.map K (send v) b) =
      L.d * L.k * (A.hullPair K).dr K a b := by
  apply (algebraMap K (BDR p)).injective
  rw [Pair.algebraMap_dr,D.val_map,D.val_map,T.per v hv L,map_mul,
    Pair.algebraMap_dr,map_mul,map_intCast,map_intCast,zsmul_eq_mul,
    Int.cast_mul,mul_assoc]

private lemma sense (A : EC ℚ) (K : Base p) (x z) :
    A.level K x * A.bkScalar K z = -(A.hullPair K).dr K x (bkDual K _ z).val := by
  obtain ⟨u,hu⟩ := A.exists_level K
  rw [A.bkScalar_eq K u hu,mul_neg,neg_inj,← smul_eq_mul,← LinearMap.smul_apply,
      ← map_smul,← sub_eq_zero,← LinearMap.sub_apply,← map_sub]
  apply Pair.dr_zero _ _ _ (bkDual K _ z).property
  rw [← Tangent.mk_eq_zero,map_sub,sub_eq_zero,← level_eq_iff,map_smul,hu,
    smul_eq_mul,mul_one]

private lemma dual (hv : descended T v) (L : T.Link y y') (z) :
    pitch v * E.bkScalar K ((send v).H1 z) = L.d * L.k * A.bkScalar K z := by
  obtain ⟨u,hu⟩ := A.exists_level K
  rw [← show E.level K (DR.map K (send v) u) = pitch v from
    (level v u).trans (by rw [hu,mul_one]),sense,
    bkDual_map (A.hullDR K) (E.hullDR K), T.dr v hv L,A.bkScalar_eq K u hu,mul_neg]

private lemma read (hv : descended T v) (L : T.Link y y')
    (j : Warp p) (g : GalAbs ℚ_[p]) (z) :
    T.α ((ratPlace p).loc g) *
        (E.readingPeriod y' *
          j.iso (g (algebraMap K _ (E.bkScalar K ((send v).H1 z))))) =
      L.k * (A.readingPeriod y *
        j.iso (g (algebraMap K _ (A.bkScalar K z)))) := by
  have h := congrArg (fun t => j.iso (g (algebraMap K _ t))) (T.dual v hv L z)
  simp only [map_mul,map_intCast,T.warp v hv] at h
  apply mul_left_cancel₀ (Int.cast_ne_zero.mpr L.ne.1)
  rw [mul_left_comm,← mul_assoc (L.d:ℂ),T.period L]
  rw [mul_assoc,← mul_assoc,mul_left_comm _ (A.readingPeriod y),h]
  simp only [mul_assoc]
  rw [mul_left_comm,mul_left_comm (A.readingPeriod y)]

end Over

open scoped LocalNorm

public lemma wire_transport (L : T.Link y y') (K : Port p)
    (hs : ∀ g, T.α (K.res g) = 1) :
    ∃ r : A.wire K → E.wire K,
      (∀ t g, r t g = T.mat.castInt ℚ_[p] *ᵥ t g) ∧
      ∀ t (j : Warp p) (g : GalAbs ℚ_[p]),
        T.α ((ratPlace p).loc g) *
            (E.readingPeriod y' * j.iso (g (E.bdReading K (r t)))) =
          L.k * (A.readingPeriod y * j.iso (g (A.bdReading K t))) := by
  obtain ⟨v,hv⟩ := T.desc (K := K.cove) hs
  refine ⟨(send v).Z1,fun _ _ => T.sends v hv _,fun t j g => ?_⟩
  have h := T.read v hv L j g (H1.mk t)
  rw [Hom.H1_mk] at h
  exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt
