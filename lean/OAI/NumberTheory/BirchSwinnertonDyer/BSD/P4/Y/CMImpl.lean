module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.Plane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.DRFormula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GeoMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.LieHomOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.SignExpansion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerGeo

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common
open scoped _root_.Matrix
open CategoryTheory GS Hodge

private abbrev Endo (F : Type) [Field F] [Algebra ℚ F] :=
  curve.toGS.HomOver curve.toGS F

private abbrev Qb := AlgebraicClosure ℚ

private def Velocity {F : Type} [Field F] [Algebra ℚ F] (f : Endo F) (a : F) : Prop :=
  ∀ x, f.lie x = a • x

private lemma Velocity.mapOver {F K : Type} [Field F] [Field K] [Algebra ℚ F] [Algebra ℚ K]
    {f : Endo F} {a : F} (h : Velocity f a) (σ : F →ₐ[ℚ] K) :
    Velocity (f.mapOver σ) (σ a) := by
  suffices (f.mapOver σ).lie = σ a • LinearMap.id from LinearMap.congr_fun this
  refine curve.lie_ext fun x => ?_
  rw [← curve.lieMapOver_lieExtend σ, NatHom.mapOver_lie, h _, lieMapOver_smul]
  rfl

private lemma Velocity.period_geo {f : Endo Qb} {a : Qb} (h : Velocity f a) (v) :
    period (f.geoMat.castInt ℝ *ᵥ v) = qbarComplex a * period v := by
  rw [period_mulVec, period_apply, NatHom.geoMat, NatHom.bettiMat_per,
    h.mapOver qbarComplex _, map_smul, smul_eq_mul]

private lemma Velocity.period_conj {f : Endo Qb} (h : Velocity f iQbar) (g : GalAbs ℚ) (v) :
    period ((f.geoCof.conj g).castInt ℝ *ᵥ v) = qbarComplex (g iQbar) * period v :=
  (h.mapOver g.toAlgHom).period_geo v

private lemma Velocity.plus {f : Endo Qb} (h : Velocity f iQbar)
    (g : GalAbs ℚ) (hg : g iQbar = iQbar) :
    f.geoCof.conj g = f.geoCof.matrix := by
  apply Matrix.castInt_injective ℝ
  refine Matrix.ext_of_mulVec_single fun i => period.injective ?_
  rw [h.period_conj, hg, NatHom.geoCof_matrix, h.period_geo]

private lemma Velocity.minus {f : Endo Qb} (h : Velocity f iQbar)
    (g : GalAbs ℚ) (hg : g iQbar ≠ iQbar) :
    f.geoCof.conj g = -f.geoCof.matrix := by
  have e : g iQbar = -iQbar :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, iQbar_sq]; simp)).resolve_left hg
  apply Matrix.castInt_injective ℝ
  refine Matrix.ext_of_mulVec_single fun i => period.injective ?_
  rw [h.period_conj, e, map_neg, neg_mul, Matrix.castInt_neg, Matrix.neg_mulVec,
    map_neg, NatHom.geoCof_matrix, h.period_geo]

open IntermediateField

/-- The same geometric map locally, defined over a finite extension. -/
private lemma realize (p : Nat.Primes) :
    ∃ (f : Endo Qb) (K : Base p) (u : K) (f' : Endo K),
      Velocity f iQbar ∧ Velocity f' u ∧
      algebraMap K (PadicAlgCl p) u = (ratPlace p).prolong iQbar ∧
      f.mapOver K.ratProlong = f'.extendOver (AlgebraicClosure K) := by
  let t : PadicAlgCl p := (ratPlace p).prolong iQbar
  let L := ℚ_[p]⟮t⟯
  have : FiniteDimensional ℚ_[p] L :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  let K := Base.ofField L
  let i : Qb →ₐ[ℚ] PadicAlgCl p := (ratPlace p).prolong
  let F := (L.restrictScalars ℚ).comap i
  let σ : F →ₐ[ℚ] K :=
    (i.comp F.val).codRestrict (L.restrictScalars ℚ).toSubalgebra fun x => x.property
  let a : F := ⟨iQbar, mem_adjoin_simple_self _ t⟩
  obtain ⟨f,hf⟩ := exists_cm a (Subtype.ext iQbar_sq)
  refine ⟨f.mapOver F.val, K, σ a, f.mapOver σ,
    Velocity.mapOver hf F.val, Velocity.mapOver hf σ, rfl, ?_⟩
  rw [NatHom.extendOver, NatHom.mapOver_mapOver, NatHom.mapOver_mapOver]
  refine congrArg (f.mapOver ·) (AlgHom.ext fun x => K.clos.injective ?_)
  rw [AlgHom.comp_apply, K.clos_ratProlong, AlgHom.comp_apply,
    IsScalarTower.coe_toAlgHom', AlgEquiv.commutes]
  rfl

open Coeff.GeoMap

private lemma tangent {p : Nat.Primes} {K : Base p} {u : K} {f : Endo Qb}
    {f' : Endo K} (hf' : Velocity f' u)
    (hu : algebraMap K (PadicAlgCl p) u = (ratPlace p).prolong iQbar)
    (he : f.mapOver K.ratProlong = f'.extendOver (AlgebraicClosure K))
    (x y : letter.dR p)
    (h : f.geoCof.DRFormula x (fun _ : Unit => iQbar) (fun _ => y)) :
    letter.tan p y = letter.tan p x := by
  have hu0 : u ≠ 0 := by
    intro e
    rw [e, map_zero] at hu
    have : iQbar = 0 := (map_eq_zero _).mp hu.symm
    exact Complex.I_ne_zero (by rw [← qbarComplex_iQbar, this, map_zero])
  obtain ⟨d,hd,hd'⟩ := geo_chart K f f' he x
  have eq : d = u • D.resBase .dr K (curve.cof.localRep p).V y := by
    apply D.ext
    have vu : emb p iQbar = algebraMap K (BDR p) u := by
      change algebraMap (PadicAlgCl p) (BDR p) ((ratPlace p).prolong _) = _
      rw [← hu, ← IsScalarTower.algebraMap_apply]
    have e := (DRFormula_iff_periods ..).mp h 1
    rw [Fintype.sum_unique, AlgEquiv.one_apply, vu, algebraMap_smul, conjV, conj_one] at e
    rw [hd, D.val_smul]
    exact e
  rw [eq, map_smul, map_smul, ← Tangent.resBase_mk, cofLieChartOver_resBase,
    hf' _] at hd'
  exact (curve.cofLieChart p).injective (curve.lieExtendOver_injective ℚ_[p] K
    (smul_right_injective _ hu0 hd'))

public theorem cm_impl (p : Nat.Primes) :
    ∃ φ : letter.obj.GeoMap letter.obj,
      (∀ γ : ArchSector, φ.conj γ.gal = φ.matrix) ∧
      φ.matrix.castInt ℝ *ᵥ period.symm 1 = period.symm Complex.I ∧
      ∀ x : letter.dR p, ∃ y : letter.dR p, letter.tan p y = letter.tan p x ∧
        φ.DRFormula x (fun _ : Unit => iQbar) (fun _ => y) := by
  obtain ⟨f,K,u,f',hf,hf',hu,he⟩ := realize p
  refine ⟨f.geoCof, fun γ => hf.plus _ γ.gal_I, period.injective ?_, fun x => ?_⟩
  · rw [NatHom.geoCof_matrix, hf.period_geo, LinearEquiv.apply_symm_apply,
      mul_one, qbarComplex_iQbar, LinearEquiv.apply_symm_apply]
  · obtain ⟨y,h⟩ := f.geoCof.expansion_i hf.plus hf.minus x
    exact ⟨y, tangent hf' hu he x y h, h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y
