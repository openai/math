module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ExpElementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiRoot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.DivisionGm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Common.GS CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S]

open Rose

lemma two_unit (K : Type) [Field K] [CharZero K] : IsUnit (2 : K) :=
  Ne.isUnit (by norm_num)

lemma transfer (i : R) (hi : i ^ 2 = -1) (j : S) (hj : j ^ 2 = -1)
    (f : R →+* S) (hf : f i = j) (x : Loop R) :
    (coord j hj (turn f x)).toMul.val = f (coord i hi x).toMul.val := by
  rw [coord_val, coord_val, map_add, map_mul, hf]
  rfl

section Betti

local notation "π" => Real.pi
local notation "i" => Complex.I
local notation "hi" => Complex.I_sq

lemma coord_exp (r : ℂ) :
    (coord i hi ((C ℂ).exp (r • axis ℂ))).toMul.val = Complex.exp (r * i) := by
  change ((tune i hi).app (.id ℂ) ((C ℂ).exp _)).toMul.val = _
  rw [NatHom.app_exp, Gm.exp_complex, map_smul, map_smul, tune_axis, smul_eq_mul]

/-- Positive winding. -/
def wind (K : Type) [Field K] [Algebra ℝ K] : (C K).Lie :=
  algebraMap ℝ K (2 * π) • axis K

lemma exp_zero (r : ℂ) :
    (C ℂ).exp (r • axis ℂ) = 0 ↔ ∃ k : ℤ, r = k * (2 * π) := by
  rw [← (coord_bijective i hi (two_unit ℂ)).injective.eq_iff, map_zero,
    ← Additive.toMul.injective.eq_iff, ← Units.val_inj, coord_exp]
  rw [show (0 : Additive ℂˣ).toMul.val = 1 from rfl, Complex.exp_eq_one_iff]
  simp_rw [← mul_assoc, mul_left_inj' Complex.I_ne_zero]

lemma wind_complex : wind ℂ = (2 * (π : ℂ)) • axis ℂ := by
  simp [wind]

lemma wind_real :
    (C ℝ).lieBaseChange (algebraMap ℝ ℂ) (wind ℝ) = wind ℂ := by
  rw [wind, Algebra.algebraMap_self_apply, map_smulₛₗ, axis_baseChange, wind]

/-- Positive winding is a basis of the period lattice, real already. -/
lemma period (x : (C ℂ).Lie) :
    (C ℂ).exp x = 0 ↔ ∃! n : ℤ, n • wind ℂ = x := by
  obtain ⟨r,rfl⟩ := (axisLine (two_unit ℂ)).surjective x
  have e (k : ℤ) : k • wind ℂ = axisLine (two_unit ℂ) r ↔ r = k * (2 * π) := by
    rw [wind_complex, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, eq_comm]
    exact (axisLine (two_unit ℂ)).injective.eq_iff
  change (C ℂ).exp (r • axis ℂ) = _ ↔ _
  simp only [exp_zero, e]
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨k,rfl,?_⟩
    intro l hl
    have hπ : 2 * (π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * π ≠ 0)
    have h : (l : ℂ) = k := (mul_left_inj' hπ).mp hl.symm
    exact_mod_cast h
  · exact ExistsUnique.exists

end Betti

variable (p : Nat.Primes)
local notation "ac" => AlgebraicClosure ℚ
local notation "readQ" => coord iQbar iQbar_sq

/-- Read division towers in the split coordinate. -/
def solo : (C ℚ).Tp p ≃ₗ[ℤ_[p]] (Gm ℚ).Tp p :=
  let e := AddEquiv.ofBijective readQ (coord_bijective _ _ (two_unit ac))
  _root_.LinearEquiv.ofLinearMap (Tate.map e.toAddMonoidHom)
    (Tate.map e.symm.toAddMonoidHom)
    (LinearMap.ext fun _ => Tate.ext fun _ => e.apply_symm_apply _)
    (LinearMap.ext fun _ => Tate.ext fun _ => e.symm_apply_apply _)

lemma solo_gal (g : GalAbs ℚ) (x : (C ℚ).Tp p) :
    solo p ((C ℚ).ρT p g x) = χ g • ((Gm ℚ).ρT p g (solo p x)) := by
  refine Tate.ext fun n => ?_
  rw [Tate.zsmul_apply]
  let f := g.toAlgHom.toRingHom
  change readQ (turn f (x n)) = _
  have h : f iQbar = χ g • iQbar := gal_iQbar g
  rcases χ_cases g with e|e
  · rw [e, one_smul] at h ⊢
    exact Gm.ext_val (transfer _ _ _ _ f h _)
  · rw [e, neg_smul, one_smul] at h ⊢
    apply neg_injective
    rw [neg_neg, ← coord_neg]
    exact Gm.ext_val (transfer _ _ _ _ f h _)

def audition : (Unit → ℤ_[p]) ≃ₗ[ℤ_[p]] (C ℚ).Tp p :=
  (LinearEquiv.funUnique ..).trans ((Gm.bettiGenT p).trans (solo p).symm)

lemma audition_solo (x) :
    solo p (audition p x) = x () • Gm.bettiGen p :=
  (solo p).apply_symm_apply _

open scoped _root_.Matrix

lemma audition_act (x) (g : GalAbs ℚ) :
    audition p (Y.obj.act p g *ᵥ x) = (C ℚ).ρT p g (audition p x) := by
  apply (solo p).injective
  rw [solo_gal, audition_solo, audition_solo, Gm.ρT_cyc, Y_act,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    ← Int.cast_smul_eq_zsmul ℤ_[p], smul_smul, smul_smul]

/-- Rose's lattice realizes C. -/
def hear : (Y.obj.matRep p).toCRep ≅ (C ℚ).TpRep p :=
  CRep.isoOfRepEquiv (.ofLinearEquiv (audition p) (fun g x => audition_act p x g))

lemma hear_root (n) :
    (readQ ((hear p).hom (fun _ => 1) n)).toMul.val = bettiRoot (p.val ^ n) := by
  change (Gm.unit (solo p (audition p _) n)).val = _
  rw [audition_solo, one_smul, Gm.bettiGen_val]

/-- In the chosen embedding these towers are literally given
by dividing the period in Lie. -/
lemma hear_exp (n) :
    turn qbarComplex.toRingHom ((hear p).hom (fun _ => 1) n) =
      (C ℂ).exp ((↑(p.val ^ n) : ℂ)⁻¹ • wind ℂ) := by
  apply (coord_bijective _ Complex.I_sq (two_unit ℂ)).injective
  apply Additive.toMul.injective
  apply Units.ext
  rw [transfer _ iQbar_sq _ _ _ qbarComplex_iQbar, hear_root, wind_complex,
    smul_smul, coord_exp]
  exact (bettiRoot_complex _).trans (congrArg _ (by ring))

/-! ### Calibration of the Lie coordinate

Via the split coordinate, using calibration on the multiplicative group.
The minus in the period column goes with the positive winding.
-/

open Hodge
open scoped TensorProduct

variable {p} (K : Base p)
local notation "V" => MatRep.V (Y.obj.localRep p)

private abbrev g : (V).res K.iota ⟶ (C K).VpRep p :=
  ((C ℚ).atVpBase p Y.obj (hear p) K).hom

private def v : (C K).Tp p :=
  ((C ℚ).atTpOver p Y.obj (hear p) K.ratProlong).hom (fun _ => 1)

variable (i : K) (hi : i ^ 2 = -1) (hc : algebraMap K _ i = iota p)
local notation "s" => tune i hi

include hc hi in
private lemma hv (n) :
    (Gm.unit ((Gm K).tpCp K ((s).onTp p (v K)) n)).val = algebraMap _ (Cp p) (zeta p n) := by
  have h : K.ratProlong iQbar = algebraMap K _ i := by
    apply K.clos.injective
    rw [K.clos_ratProlong, K.clos.commutes, hc]
    rfl
  have w : (Gm.unit (((s).onTp p (v K)) n)).val =
      K.ratProlong (bettiRoot (p.val ^ n)) := by
    rw [← hear_root]
    exact transfer _ _ _ (im_sq _ hi _) K.ratProlong.toRingHom h _
  change algebraMap _ (Cp p) (K.clos (Gm.unit _).val) = _
  rw [w, K.clos_ratProlong]
  rfl

include hc hi in
private lemma col :
    BDR.t p • (i • D.resBase .dr K (V) (u p)).val =
      Periods.pure p _ (fun _ => (1 : ℚ_[p])) := by
  have ia : algebraMap K (BDR p) i = iotaD p := by
    rw [IsScalarTower.algebraMap_apply K (PadicAlgCl p), hc]; rfl
  have isq : iotaD p ^ 2 = -1 := by rw [← ia, ← map_pow, hi, map_neg, map_one]
  rw [D.val_smul, ← IsScalarTower.algebraMap_smul (BDR p) i, ia]
  change _ • _ • (u p).val = _
  apply Periods.col_injective p _
  rw [map_smul, map_smul, col_u, Periods.col_pure]
  funext j
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Function.comp_apply, map_one,
    ← mul_div_assoc, mul_neg, ← sq, isq, neg_neg, one_div, mul_inv_cancel₀ (BDR.t_ne_zero p)]

include hc hi in
private lemma chart :
    (C ℚ).atChartOver p Y.obj (hear p) K (Tangent.resBase K _ (tan p ())) =
      axis K := by
  let d := D.resBase .dr K (V) (u p)
  let a := i • d
  let f := (s).onVpRep p
  let b := DR.map K (g K) a
  have t : Gm.dlog K ((Gm K).lieChart K (Tangent.mk K _ (DR.map K f b))) = -1 := by
    refine Gm.calibrate K _ (hv K i hi hc) _ ?_
    change _ • Periods.map p f.hom (Periods.map p (g K).hom (i • d).val) = _
    rw [← map_smul, ← map_smul, col K i hi hc, Periods.map_pure, Periods.map_pure]
    have he : (g K).hom (fun _ => 1) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] v K := by
      have h : (g K).hom (fun _ => algebraMap ℤ_[p] ℚ_[p] 1) =
          (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] v K :=
        (C ℚ).atVpOver_coe p Y.obj (hear p) K.ratProlong _
      simpa using h
    rw [he]
    exact congrArg (Periods.pure p _) (onVp_tmul p s _ _)
  rw [← Tangent.map_mk, lieChart_map, ← Tangent.map_mk] at t
  change Gm.dlog K ((s).lie ((C ℚ).atChartOver p Y.obj (hear p) K
      (Tangent.mk K _ (i • d)))) = _ at t
  rw [map_smul, map_smul, map_smul, map_smul, smul_eq_mul] at t
  change (C ℚ).atChartOver p Y.obj (hear p) K (Tangent.resBase K _ (Tangent.mk _ _ (u p))) = _
  rw [Tangent.resBase_mk]
  suffices ∀ x : (C K).Lie, i * Gm.dlog K ((s).lie x) = -1 → x = axis K from this _ t
  intro x hx
  obtain ⟨r,rfl⟩ := (axisLine (two_unit K)).surjective x
  change i * Gm.dlog K ((s).lie (r • axis K)) = -1 at hx
  rw [map_smul, map_smul, tune_axis, smul_eq_mul, mul_left_comm, ← sq, hi, mul_neg_one,
    neg_inj] at hx
  exact hx ▸ one_smul K (axis K)

variable (p)

lemma chart_tan : (C ℚ).atChart p Y.obj (hear p) (tan p ()) = axis ℚ_[p] := by
  obtain ⟨K,i,hc⟩ : ∃ K : Base p, ∃ i : K, algebraMap K _ i = iota p := by
    let F := IntermediateField.adjoin ℚ_[p] {iota p}
    have : FiniteDimensional ℚ_[p] F := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (iota p)).isIntegral
    refine ⟨Base.ofField F, ?_⟩
    change iota p ∈ (Base.ofField F).range
    rw [Base.range_ofField]
    exact IntermediateField.subset_adjoin _ _ (by simp)
  have hi : i ^ 2 = -1 := by
    apply (algebraMap K (PadicAlgCl p)).injective
    rw [map_pow, hc, map_neg, map_one, iota_sq]
  have h := chart K i hi hc
  rw [atChartOver_resBase] at h
  apply (C ℚ_[p]).lieBaseChange_injective (algebraMap ℚ_[p] K) (RingHom.injective _)
  exact h.trans (axis_baseChange _).symm

lemma tanBasis_axis :
    tanBasis p = ((C ℚ).lieBasisOver ℚ_[p] (axisBasis (two_unit ℚ))).map
      ((C ℚ).atChart p Y.obj (hear p)).symm := by
  ext ⟨⟩
  rw [coe_tanBasis, Module.Basis.map_apply, LinearEquiv.eq_symm_apply, chart_tan,
    lieBasisOver_apply, axisBasis_apply]
  exact (axis_baseChange _).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo
