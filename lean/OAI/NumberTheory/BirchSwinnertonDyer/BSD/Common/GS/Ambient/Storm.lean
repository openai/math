module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Tune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Coda
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationWeilTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieElementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.DivisionGm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationGm


@[expose] public section
noncomputable section

/-! ## Weil pairing to Lie coordinate at a finite place -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient
open Hodge AV

variable {p : Nat.Primes} (L : Base p)

/-- de Rham realization of Weil pairing. -/
def roofMatch (A : AV L) :
    DR L (A.dual.toGS.VpRep p) →ₗ[L] DR L (A.toGS.VpRep p) →ₗ[L]
      DR L ((Gm L).VpRep p) :=
  D.map₂ .dr L (A.weilV p) (A.weilV_gal p)

lemma roof_adj {A B : AV L} (f : A.Hom B) (y x) :
    roofMatch L B y (f.onDR L x) = roofMatch L A ((dualHom f).onDR L y) x := by
  apply D.ext
  erw [roofMatch, roofMatch, D.val_map₂, D.val_map₂]
  change Periods.map₂ p (B.weilV p) y.val (Periods.map p (f.onVp p) x.val) =
    Periods.map₂ p (A.weilV p) (Periods.map p ((dualHom f).onVp p) y.val) x.val
  induction y.val using Periods.induction with
  | add z w hz hw => rw [map_add, LinearMap.add_apply, hz, hw, map_add, map_add, LinearMap.add_apply]
  | term t v =>
    rw [map_smul, LinearMap.smul_apply, Periods.map₂_pure_left, map_smul, Periods.map_pure,
      map_smul, LinearMap.smul_apply, Periods.map₂_pure_left, ← Periods.map_comp]
    rw [show (B.weilV p v).comp (f.onVp p) = _ from LinearMap.ext (weilV_adj p f v)]

/-- Tate value via the intrinsic Lie coordinate. -/
def roofCount : DR L ((Gm L).VpRep p) →ₗ[L] L :=
  (Gm.dlog L).toLinearMap.comp ((deRham L).period _)

def roofDR : Roof (deRham L) where
  pair A := ((roofCount L).compRight _).comp (roofMatch L A)
  adj f y x := congrArg (roofCount L) (roof_adj L f y x)

end Ambient
end BSD.Common.GS

/-! ## Weil matrix on Tate basis under base change -/

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient
open Hodge P5.Lie.Grade
open scoped TensorProduct

variable {p : Nat.Primes} (L : Base p) (A : AV ℚ)
abbrev here (Y : GS ℚ) [Y.IsSplitSemiAV] :=
  (Y.bc (algebraMap ℚ L)).Vp p

/-- From coefficient coordinates to the local rational Tate module. -/
abbrev fly (Y : GS ℚ) [Y.IsSplitSemiAV] :
    (Y.cof.ι → ℚ_[p]) →ₗ[ℚ_[p]] here L Y :=
  (Y.vpCofIsoBase L).hom.hom

lemma fly_int (Y : GS ℚ) [Y.IsSplitSemiAV] (x : Y.cof.ι → ℤ_[p]) :
    fly L Y (fun i => x i) =
      (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] Y.resTp p L.ratProlong (Y.tateCofEquiv p x) := by
  change (Y.vpCofIsoOver p L.ratProlong).hom _ = _
  rw [vpCofIsoOver_coe, tpCofIsoOver_apply]

lemma res_weil (y : A.dual.Tp p) (x : A.Tp p) :
    (A.bc (algebraMap ℚ L)).weilT p
        ((A.dualBC _).hom.onTp p (A.dual.resTp p L.ratProlong y))
        (A.resTp p L.ratProlong x) =
      (Gm ℚ).resTp p L.ratProlong (A.weilT p y x) := by
  apply Tate.ext
  intro n
  apply Gm.unit.injective
  rw [AV.unit_weilT]
  refine (A.weil_bc _ _ (Tate.proj n (A.resTp p L.ratProlong x)).property
    (Tate.proj n (A.dual.resTp p L.ratProlong y)).property).trans ?_
  refine (A.weil_map _ L.ratProlong.comp_algebraMap
    (Tate.proj n x).property (Tate.proj n y).property).trans ?_
  erw [← AV.unit_weilT]
  rfl

abbrev gen (R : Type) [CommRing R] : (Gm ℚ).cof.ι → R :=
  fun i => (Gm.cofGen i : R)

lemma fly_gen : fly L (Gm ℚ) (gen ℚ_[p]) =
    (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (Gm ℚ).resTp p L.ratProlong ((Gm ℚ).tateCofEquiv p (gen ℤ_[p])) := by
  exact fly_int L _ (gen _)

lemma fly_single (Y : GS ℚ) [Y.IsSplitSemiAV] (i : Y.cof.ι) :
    fly L Y (Pi.single i 1) =
      (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] Y.resTp p L.ratProlong (Y.tateCofEquiv p (Pi.single i 1)) := by
  rw [← fly_int]
  congr 1
  ext n; by_cases n=i <;> simp [*]

lemma fly_weil (i j) :
    (A.bc (algebraMap ℚ L)).weilV p
        ((A.dualBC _).hom.onVp p (fly L A.dual.toGS (Pi.single i 1)))
        (fly L A.toGS (Pi.single j 1)) =
      (cord A).matrix () (i, j) • fly L (Gm ℚ) (gen ℚ_[p]) := by
  rw [fly_single, fly_single, onVp_tmul, AV.weilV_tmul_tmul, res_weil, cord_weil,
    one_mul, map_zsmul, fly_gen]
  exact map_zsmul (TensorProduct.mk ℤ_[p] ℚ_[p] _ 1) _ _

end Ambient
end BSD.Common.GS

/-! ## Matching at finite places -/

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient
open Hodge P4 P5.Lie.Grade

variable {p : Nat.Primes} (L : Base p) (A : AV ℚ)

private lemma sum_pure {I : Type} [Fintype I] [DecidableEq I] (x : Periods p (I → ℚ_[p])) :
    x = ∑ i, Periods.col p x i • Periods.pure p _ (Pi.single i 1) := by
  apply Periods.col_injective
  ext j
  simp [Periods.col_pure, Pi.single_apply]

private def rest : (Gm ℚ).primary.dR p :=
  DR.map (base p) (Gm.cofIso.hom.localV p) (note p)

private abbrev strike (p : Nat.Primes) : BDR p :=
  Periods.col p (note p).val ()

private lemma rest_val :
    (rest (p := p)).val = strike p • Periods.pure p _ (gen ℚ_[p]) := by
  have h : (note p).val = strike p • Periods.pure p _ (fun _ => 1) := by
    apply Periods.col_injective
    ext ⟨⟩
    simp [strike, Periods.col_pure]
  erw [rest, D.val_map, h, map_smul, Periods.map_pure, Coeff.Hom.localV_apply,
    Gm.cofIso_hom_mulVec_cast, one_smul]; rfl

private lemma roof_rest :
    roofCount L (upD L (Gm ℚ) rest) = 1 := by
  have v : Periods.col p (-(rest (p := p))).val =
      fun i => (BDR.t p)⁻¹ * (Gm.cofGen i : BDR p) := by
    erw [D.val_neg, rest_val, map_neg, map_smul, Periods.col_pure, strike, col_note]
    ext; simp [gen]
  have h : roofCount L (upD L (Gm ℚ) (-rest)) = -1 := by
    change Gm.dlog L ((deRham L).period _ (upD L (Gm ℚ) (-rest))) = _
    erw [period_upD L (Gm ℚ), Gm.cofLieChart_tate p _ v,
      lieExtendOver_lieExtend, Gm.dlog_lieExtend, LinearEquiv.apply_symm_apply, map_neg, map_one]
  erw [map_neg, map_neg] at h
  exact neg_inj.mp h

lemma upD_val (Y : GS ℚ) [Y.IsSplitSemiAV] (x) :
    D.val (upD L Y x) = Periods.map p (fly L Y) x.val := rfl

private lemma wStrike (y x) :
    algebraMap ℚ_[p] (BDR p) (chord A p y x) * strike p =
      ∑ i, ∑ j, (Periods.col p y.val i * Periods.col p x.val j) *
        ((cord A).matrix () (i, j) : BDR p) := by
  have h := congrFun (chord_combines A p y x) ()
  rw [D.val_smul, ← algebraMap_smul (BDR p), map_smul] at h
  refine h.symm.trans ?_
  erw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private abbrev gust :
    Periods p (A.dual.cof.ι → ℚ_[p]) →ₗ[BDR p]
      Periods p (A.cof.ι → ℚ_[p]) →ₗ[BDR p] Periods p ((Gm L).Vp p) :=
  (Periods.map₂ p ((A.bc (algebraMap ℚ L)).weilV p)).compl₁₂
    ((Periods.map p ((A.dualBC _).hom.onVp p)).comp (Periods.map p (fly L A.dual.toGS)))
    (Periods.map p (fly L A.toGS))

private lemma pure_gust (i j) :
    gust L A (Periods.pure p _ (Pi.single i 1)) (Periods.pure p _ (Pi.single j 1)) =
      ((cord A).matrix () (i, j) : BDR p) •
        Periods.pure p _ (fly L (Gm ℚ) (gen ℚ_[p])) := by
  erw [gust, LinearMap.compl₁₂_apply, LinearMap.comp_apply, Periods.map_pure, Periods.map_pure,
    Periods.map_pure, Periods.map₂_pure, fly_weil, map_zsmul]
  rw [Int.cast_smul_eq_zsmul (BDR p)]
  rfl

private lemma storm (y : A.dual.primary.dR p) (x : A.primary.dR p) :
    gust L A y.val x.val =
      (algebraMap ℚ_[p] (BDR p) (chord A p y x) * strike p) •
        Periods.pure p _ (fly L (Gm ℚ) (gen ℚ_[p])) := by
  rw [wStrike]
  conv_lhs => rw [sum_pure y.val, sum_pure x.val]
  erw [map_sum (gust L A), LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_smul (gust L A), LinearMap.smul_apply, map_smul, pure_gust, mul_smul, mul_smul]

private lemma forecast (y x) :
    roofMatch L (A.bc (algebraMap ℚ L))
        ((deRham L).map (A.dualBC _).hom (upD L A.dual.toGS y)) (upD L A.toGS x) =
      algebraMap ℚ_[p] L (chord A p y x) • upD L (Gm ℚ) rest := by
  apply D.ext
  erw [D.val_smul, roofMatch, D.val_map₂]
  change Periods.map₂ p _ (Periods.map p ((A.dualBC (algebraMap ℚ L)).hom.onVp p)
    (D.val (upD L A.dual.toGS y))) _ = _
  erw [upD_val, upD_val, upD_val, rest_val, map_smul, Periods.map_pure]
  refine (storm L A y x).trans ?_
  rw [mul_smul, algebraMap_smul, algebraMap_smul]

lemma roof_chord (y x) :
    (roofDR L).over A (algebraMap ℚ L) (upD L A.dual.toGS y) (upD L A.toGS x) =
      algebraMap ℚ_[p] L (chord A p y x) :=
  (congrArg (roofCount L) (forecast L A y x)).trans (by
    erw [map_smul, roof_rest, smul_eq_mul, mul_one])

end Ambient
end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
