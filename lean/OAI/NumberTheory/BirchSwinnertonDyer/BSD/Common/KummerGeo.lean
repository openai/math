module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Naturality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerLoc

/-!
# Naturality over finite extensions

We calculate the tangent realization of a geometric map. The Lie interpretation
commutes with base extension: restrict the period primitive at a bounded point,
and use uniqueness over the extension. Thus geometrically induced maps may be
read on absolute tangent coordinates too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix
open scoped TensorProduct

namespace BSD.Common

open Hodge P4

variable {p : Nat.Primes} (K : Base p)

namespace Hodge

variable (V : CRep ℚ_[p] (Gp p))

namespace Tangent

def resBase : Tangent (base p) V →ₗ[ℚ_[p]] Tangent K (V.res K.iota) :=
  lift (base p) (((mk K _).restrictScalars ℚ_[p]).comp (D.resBase .dr K V))
    (fun _ hx => (mk_eq_zero K _).mpr hx)

lemma resBase_mk (d : DR (base p) V) :
    resBase K V (mk (base p) _ d) = mk K _ (D.resBase .dr K V d) :=
  lift_mk ..

lemma resBase_map {W : CRep ℚ_[p] (Gp p)} (u : V ⟶ W) (t : Tangent (base p) V) :
    resBase K W (map (base p) u t) =
      map K (u.res K.iota) (resBase K V t) := by
  obtain ⟨d,rfl⟩ := mk_surjective _ _ t
  rw [map_mk, resBase_mk, resBase_mk, map_mk]
  rfl

end Tangent

variable {V} in
lemma HasLog.resBase {c t} (h : HasLog (base p) V c t) :
    HasLog K (V.res K.iota) (fun g => c (K.iota g)) (Tangent.resBase K V t) := by
  obtain ⟨b,hb,hφ,d,rfl,hd⟩ := h
  rw [Tangent.resBase_mk]
  exact ⟨b, ⟨hb.coeff, fun g => hb.coboundary _⟩, hφ, _, rfl, hd⟩

namespace Base

/-- The embedding of the global algebraic closure into the algebraic closure of K,
using the fixed place above p. -/
def ratProlong : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K :=
  ((K.clos.symm.restrictScalars ℚ).toAlgHom).comp (ratPlace p).prolong

lemma clos_ratProlong (x : AlgebraicClosure ℚ) :
    K.clos (K.ratProlong x) = (ratPlace p).prolong x :=
  K.clos.apply_symm_apply _

lemma restrict_ratProlong_apply (g : GalAbs K) :
    GalAbs.restrict K.ratProlong g = (ratPlace p).loc (K.iota g) := by
  ext x
  apply (ratPlace p).prolong.injective
  calc
    _ = K.clos _ := (clos_ratProlong K _).symm
    _ = K.clos _ := congrArg K.clos (GalAbs.restrict_apply _ _ _)
    _ = K.iota g ((ratPlace p).prolong x) := by erw [← iota_apply, clos_ratProlong]
    _ = _ := (GalAbs.restrict_apply (ratPlace p).prolong _ _).symm

lemma restrict_ratProlong :
    GalAbs.restrict K.ratProlong = (ratPlace p).loc.comp K.iota :=
  DFunLike.ext _ _ K.restrict_ratProlong_apply

end Base
end Hodge

def resAlign (X : Coeff) :
    ((X.localRep p).V.res K.iota) ≅
      ((X.matRep p).res (GalAbs.restrict K.ratProlong)).V where
  hom := ⟨LinearMap.id, by rw [K.restrict_ratProlong]; exact fun _ _ => rfl, continuous_id⟩
  inv := ⟨LinearMap.id, by rw [K.restrict_ratProlong]; exact fun _ _ => rfl, continuous_id⟩
  hom_inv_id := CRep.hom_ext fun _ => rfl
  inv_hom_id := CRep.hom_ext fun _ => rfl

namespace GS

variable (Y : GS ℚ) [Y.IsSemiAV]

lemma IsKummerLoc.goUp {R L U : Type} [Field R] [Field L] [Field U]
    [Algebra R L] [Algebra R U] [Algebra L U] [IsScalarTower R L U]
    {G : GS R} {x : G.pts L}
    {i : AlgebraicClosure R →ₐ[R] AlgebraicClosure L} {c}
    (h : G.IsKummerLoc p i x c)
    (j : AlgebraicClosure L →ₐ[L] AlgebraicClosure U)
    (r : GalAbs U → GalAbs L) (hr : ∀ σ y, j (r σ y) = σ (j y)) :
    G.IsKummerLoc p ((j.restrictScalars R).comp i) (G.extend L U x) (fun σ => c (r σ)) := by
  obtain ⟨t,h0,hstep,hc⟩ := h
  refine ⟨fun n => G.mapPts (j.restrictScalars R) (t n), ?_, ?_, ?_⟩
  · dsimp only
    rw [h0, extend_extend]
    unfold extend
    rw [mapPts_mapPts]
    apply congrArg (fun i => G.mapPts i x)
    ext y
    exact j.commutes y
  · intro n; rw [← map_nsmul, hstep]
  · intro σ n
    rw [← mapPts_mapPts, hc, map_sub, smul_pts, smul_pts, mapPts_mapPts, mapPts_mapPts]
    congr 1
    apply congrArg (fun i => G.mapPts i (t n))
    ext y
    exact hr σ y

omit [Y.IsSemiAV] in
private lemma goRat {x : Y.pts ℚ_[p]} {c : Gp p → Y.Tp p}
    (h : Y.IsKummerLoc p (L := ℚ_[p]) (ratPlace p).prolong x c) :
    Y.IsKummerLoc p K.ratProlong (Y.extend ℚ_[p] K x) (fun σ => c (K.iota σ)) := by
  apply h.goUp (K.clos.symm.toAlgHom.restrictScalars ℚ_[p]) K.iota
  intro σ y
  apply K.clos.injective
  change K.clos (K.clos.symm _) = K.clos (σ (K.clos.symm y))
  rw [← K.iota_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

private lemma goBound {f : ℚ →+* ℚ_[p]} {g : ℚ →+* K}
    (h : (algebraMap ℚ_[p] K).comp f = g)
    (x : (Y.bc f).bounded) :
    ∃ y : (Y.bc g).bounded, y.val = Y.map _ h x.val ∧
      (Y.bc g).padicLog y = Y.lieMap _ h ((Y.bc f).padicLog x) := by
  subst g
  exact ⟨_, rfl, (Y.bc f).padicLog_boundedBaseChange _
    (continuous_algebraMap ℚ_[p] K) x⟩

private lemma exists_extended (x : Y.boundedOver ℚ_[p]) :
    ∃ y : Y.boundedOver K, y.val = Y.extend ℚ_[p] K x.val ∧
      Y.padicLogOver K y = Y.lieExtendOver ℚ_[p] K (Y.padicLogOver ℚ_[p] x) :=
  goBound K Y (IsScalarTower.algebraMap_eq ℚ ℚ_[p] K).symm x

section
variable (p : Nat.Primes) (X : Coeff) (e : (X.matRep p).toCRep ≅ Y.TpRep p) (K : Base p)

def atVpBase :
    ((X.localRep p).V.res K.iota) ≅ (Y.bc (algebraMap ℚ K)).VpRep p :=
  resAlign K X ≪≫ Y.atVpOver p X e (L := K) K.ratProlong

def atChartOver :
    Tangent K ((X.localRep p).V.res K.iota) ≃ₗ[K] Y.LieOver K :=
  (Tangent.mapIso K (Y.atVpBase p X e K)).trans
    ((Y.bc (algebraMap ℚ K)).lieChart K)

private lemma over_log (x : Y.boundedOver ℚ_[p]) :
    Y.atChartOver p X e K (Tangent.resBase K _
      ((Y.atChart p X e).symm (Y.padicLogOver ℚ_[p] x))) =
      Y.lieExtendOver ℚ_[p] K (Y.padicLogOver ℚ_[p] x) := by
  obtain ⟨c,hc⟩ := Y.exists_isKummerLoc p (L := ℚ_[p]) (ratPlace p).prolong x.val
  let z : Gp p → (X.localRep p).toCRep := fun g => e.inv (c g)
  have hz : Y.IsKummerLoc p (L := ℚ_[p]) (ratPlace p).prolong x.val
      (fun g => e.hom (z g)) := by
    convert hc using 1
    funext g
    exact LinearMap.congr_fun (congrArg CRep.Hom.hom e.inv_hom_id) (c g)
  have h := ((Y.at_hasLog p X e x z hz).resBase K).map (Y.atVpBase p X e K).hom
  have he (v : (X.localRep p).toCRep) :
      (Y.atVpBase p X e K).hom (fun i => v i) =
      (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (Y.atTpOver p X e K.ratProlong).hom v :=
    Y.atVpOver_coe p X e K.ratProlong v
  simp -index only [he] at h
  obtain ⟨y,hy,hlog⟩ := exists_extended K Y x
  rw [← hlog]
  have hyc := goRat K Y hz
  rw [← hy] at hyc
  have h' := h.unique ((Y.bc (algebraMap ℚ K)).hasLog K y _ hyc)
    (lieComparison K _).noCrisFixed
  exact (congrArg (lieChart K _) h').trans (LinearEquiv.apply_symm_apply ..)

lemma atChartOver_resBase (t : Tangent (base p) (X.localRep p).V) :
    Y.atChartOver p X e K (Tangent.resBase K _ t) =
      Y.lieExtendOver ℚ_[p] K (Y.atChart p X e t) := by
  obtain ⟨n,x,hn,hx⟩ := exists_nsmul_padicLog (base p) (Y.atChart p X e t)
  change Y.padicLogOver ℚ_[p] x = _ at hx
  apply smul_right_injective _ (show (n : K) ≠ 0 by exact_mod_cast hn)
  simpa only [hx, map_nsmul, LinearEquiv.symm_apply_apply,
    Nat.cast_smul_eq_nsmul] using over_log Y p X e K x

end

def vpCofIsoBase :
    ((Y.cof.localRep p).V.res K.iota) ≅ (Y.bc (algebraMap ℚ K)).VpRep p :=
  resAlign K Y.cof ≪≫ Y.vpCofIsoOver p (L := K) K.ratProlong

def cofLieChartOver :
    Tangent K ((Y.cof.localRep p).V.res K.iota) ≃ₗ[K] Y.LieOver K :=
  (Tangent.mapIso K (Y.vpCofIsoBase K)).trans
    ((Y.bc (algebraMap ℚ K)).lieChart K)

lemma cofLieChartOver_resBase (t : Tangent (base p) (Y.cof.localRep p).V) :
    Y.cofLieChartOver K (Tangent.resBase K _ t) =
      Y.lieExtendOver ℚ_[p] K (Y.cofLieChart p t) :=
  Y.atChartOver_resBase p Y.cof (Y.tpCofIso p) K t

variable {Y} {Z : GS ℚ} [Z.IsSemiAV]
    (u : Y.HomOver Z (AlgebraicClosure ℚ)) (u' : Y.HomOver Z K)

def NatHom.geoBaseV :
    ((Y.cof.localRep p).V.res K.iota) ⟶ ((Z.cof.localRep p).V.res K.iota) :=
  (Y.vpCofIsoBase K).hom ≫ u'.onVpRep p ≫ (Z.vpCofIsoBase K).inv

lemma vpCofIsoBase_geo (h : u.mapOver K.ratProlong = u'.extendOver (AlgebraicClosure K))
    (v : Y.cofShape → ℚ_[p]) :
    (Z.vpCofIsoBase K).hom (u.geoMat.castInt ℚ_[p] *ᵥ v) =
      u'.onVp p ((Y.vpCofIsoBase K).hom v) :=
  u.vpCofIsoOver_geo p K.ratProlong u' h v

lemma geoBaseV_eq (h : u.mapOver K.ratProlong = u'.extendOver (AlgebraicClosure K)) :
    (u'.geoBaseV K).hom = (u.geoMat.castInt ℚ_[p]).toLin' := by
  refine LinearMap.ext fun v => ?_
  change (Z.vpCofIsoBase K).inv (u'.onVp p ((Y.vpCofIsoBase K).hom v)) = _
  rw [← vpCofIsoBase_geo K u u' h, ← LinearMap.comp_apply, ← CRep.hom_comp,
    Iso.hom_inv_id]
  rfl

lemma cofLieChartOver_map (t : Tangent K ((Y.cof.localRep p).V.res K.iota)) :
    Z.cofLieChartOver K (Tangent.map K (u'.geoBaseV K) t) =
      u'.lie (Y.cofLieChartOver K t) := by
  change lieChart K _ (Tangent.map _ (Z.vpCofIsoBase K).hom _) = _
  rw [← LinearMap.comp_apply, ← Tangent.map_comp, NatHom.geoBaseV,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Tangent.map_comp, LinearMap.comp_apply, lieChart_map]
  rfl

/-- The map defined over K acts on the ambient tangent with coordinate matrix
induced by the Betti map; on restricted vectors this reads absolutely. -/
lemma geo_chart (h : u.mapOver K.ratProlong = u'.extendOver (AlgebraicClosure K))
    (d : DR (base p) (Y.cof.localRep p).V) :
    ∃ d' : DR K ((Z.cof.localRep p).V.res K.iota),
      d'.val = Periods.map p (u.geoMat.castInt ℚ_[p]).toLin' d.val ∧
      Z.cofLieChartOver K (Tangent.mk K _ d') =
        u'.lie (Y.lieExtendOver ℚ_[p] K (Y.cofLieChart p (Tangent.mk (base p) _ d))) := by
  refine ⟨DR.map K (u'.geoBaseV K) (D.resBase .dr K _ d), ?_, ?_⟩
  · rw [D.val_map, geoBaseV_eq K u u' h]
    rfl
  · rw [← Tangent.map_mk, ← Tangent.resBase_mk,
      cofLieChartOver_map, cofLieChartOver_resBase]

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
