module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.RealizationMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiRoot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeTorus

/-!
# Gm and Kummer motives

The positive generator of the period lattice (period 2πi) realizes
the Tate coefficient as the absolute coefficient of Gm. Markings
on Gm correspond to Kummer extensions, with explicit cocycle comparison
in this normalization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix

namespace BSD.Common

open P4
open Complex (I exp)

variable (p : Nat.Primes)

namespace GS.Gm

/-- Positive basis in coefficient coordinates. -/
def cofBasisEquiv : ℤ ≃ₗ[ℤ] ((Gm ℚ).cofShape → ℤ) :=
  (bettiPeriodEquiv ℚ).trans (Gm ℚ).ofBetti

/-- Positive Betti generator. -/
def cofGen : (Gm ℚ).cofShape → ℤ := (Gm ℚ).ofBetti (bettiPeriod ℚ)

lemma cofBasisEquiv_apply (n : ℤ) : cofBasisEquiv n = n • cofGen :=
  map_zsmul (Gm ℚ).ofBetti n (bettiPeriod ℚ)

lemma cofBasisEquiv_one : cofBasisEquiv 1 = cofGen := by
  rw [cofBasisEquiv_apply, one_smul]

lemma perZ_cofGen : (Gm ℚ).perZ cofGen = (bettiPeriod ℚ).val :=
  (Gm ℚ).perZ_ofBetti _

lemma dlog_cofGen :
    dlog ℂ ((Gm ℚ).perZ cofGen) = 2 * Real.pi * I := by
  rw [perZ_cofGen]
  exact dlog_period

lemma endpoint_cofGen (n : ℕ) :
    (unit ((Gm ℚ).emptyMotive.endpoint n cofGen)).val = bettiRoot n := by
  apply (show Function.Injective qbarComplex from qbarComplex.injective)
  rw [bettiRoot_complex]
  change (unit ((Gm ℚ).mapPts qbarComplex _)).val = _
  rw [OneMotive.map_endpoint]
  change ((Gm ℚ).expOver ℂ ((n : ℂ)⁻¹ • (Gm ℚ).perZ cofGen)).toMul.val = _
  rw [expOver_complex, map_smul, dlog_cofGen, smul_eq_mul, inv_mul_eq_div]

lemma tpCof_cofGen : (Gm ℚ).tpCof p cofGen = bettiGen p :=
  Tate.ext fun _ => ext_val (endpoint_cofGen _)

lemma cof_act :
    ∀ σ : GalAbs ℚ, (Gm ℚ).cof.act p σ = (cyc ℚ p σ).val • 1 := by
  intro σ
  apply ext_of_mulVec_single
  intro i
  apply ((Gm ℚ).tateCofEquiv p).injective
  rw [tateCofEquiv_act, ρT_cyc, smul_mulVec, one_mulVec, map_smul]

end GS.Gm

section

variable {T S : Coeff}

/-- Present an isomorphism of coefficients by a linear equivalence. -/
def coefIsoOfEquiv (e : (T.ι → ℤ) ≃ₗ[ℤ] (S.ι → ℤ))
    (h : Coeff.IsEquivariant T S (LinearMap.toMatrix' e.toLinearMap)) :
    T ≅ S :=
  Coeff.Hom.iso ⟨_, h⟩ (LinearMap.toMatrix' e.symm.toLinearMap)
    (by
      dsimp only
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id])
    (by
      dsimp only
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id])

variable (e : (T.ι → ℤ) ≃ₗ[ℤ] (S.ι → ℤ))
    (h : Coeff.IsEquivariant T S (LinearMap.toMatrix' e.toLinearMap))

lemma coefIsoOfEquiv_hom_mulVec (x : T.ι → ℤ) :
    (coefIsoOfEquiv e h).hom.matrix *ᵥ x = e x :=
  LinearMap.toMatrix'_mulVec e.toLinearMap x

lemma coefIsoOfEquiv_inv_mulVec (x : S.ι → ℤ) :
    (coefIsoOfEquiv e h).inv.matrix *ᵥ x = e.symm x :=
  LinearMap.toMatrix'_mulVec e.symm.toLinearMap x

end

namespace GS.Gm

/-- The Tate isomorphism. -/
def cofIso : Coeff.tate ≅ (Gm ℚ).cof :=
  coefIsoOfEquiv ((LinearEquiv.funUnique Unit ℤ ℤ).trans cofBasisEquiv) (by
    intro p σ
    rw [cof_act, Coeff.tate_act, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one])

lemma cofIso_hom_mulVec (x : Unit → ℤ) :
    cofIso.hom.matrix *ᵥ x = x () • cofGen := by
  rw [cofIso, coefIsoOfEquiv_hom_mulVec, LinearEquiv.trans_apply]
  exact cofBasisEquiv_apply (x ())

lemma cofIso_hom_col : cofIso.hom.matrix.col () = cofGen := by
  rw [← mulVec_single_one, cofIso_hom_mulVec, Pi.single_eq_same, one_smul]

lemma cofIso_inv_mulVec (x : (Gm ℚ).cofShape → ℤ) :
    cofIso.inv.matrix *ᵥ x = fun _ => cofBasisEquiv.symm x := by
  rw [cofIso, coefIsoOfEquiv_inv_mulVec]
  rfl

lemma cofIso_hom_mulVec_cast {R : Type*} [CommRing R] (x : Unit → R) :
    cofIso.hom.matrix.castInt R *ᵥ x =
      x () • (fun i => (cofGen i : R)) := by
  rw [OneMotive.mulVec_sum_col]
  change ∑ j : Unit, x j • _ = _
  rw [Fintype.sum_unique, ← cofIso_hom_col]
  rfl

lemma dlog_cofIso (x : Unit → ℂ) :
    dlog ℂ ((Gm ℚ).per (cofIso.hom.matrix.castInt ℂ *ᵥ x)) =
      x () * (2 * Real.pi * I) := by
  rw [cofIso_hom_mulVec_cast, map_smul, map_smul,
    ← (Gm ℚ).emptyMotive.perZ_eq, dlog_cofGen, smul_eq_mul]

lemma tateCofEquiv_cofIso (x : Unit → ℤ_[p]) :
    (Gm ℚ).tateCofEquiv p (cofIso.hom.matrix.castInt _ *ᵥ x) =
      bettiGenT p (x ()) := by
  rw [cofIso_hom_mulVec_cast, map_smul, tateCofEquiv_int, tpCof_cofGen, bettiGenT_apply]

lemma cofIso_inv_tateCofEquiv (x : (Gm ℚ).cofShape → ℤ_[p]) :
    (cofIso.inv.matrix.castInt _ *ᵥ x) () =
      (bettiGenT p).symm ((Gm ℚ).tateCofEquiv p x) := by
  apply (bettiGenT p).injective
  rw [LinearEquiv.apply_symm_apply, ← tateCofEquiv_cofIso, mulVec_mulVec,
    ← castInt_mul, Coeff.iso_hom_mul_inv, castInt_one, one_mulVec]

end GS.Gm

section

variable {T S U V : Coeff} {i : T ⟶ S} {q : S ⟶ U}

/-- Change the first term of a splitting by an isomorphism. -/
def preSplitting (s : Splitting i.matrix q.matrix) (e : V ≅ T) :
    Splitting (e.hom ≫ i).matrix q.matrix where
  r := e.inv.matrix * s.r
  s := s.s
  zero := by rw [Coeff.comp_matrix, ← Matrix.mul_assoc, s.zero, Matrix.zero_mul]
  ri := by rw [Coeff.comp_matrix, Matrix.mul_assoc, ← Matrix.mul_assoc s.r,
    s.ri, Matrix.one_mul, Coeff.iso_inv_mul_hom]
  ps := s.ps
  id := by rw [Coeff.comp_matrix, Matrix.mul_assoc, ← Matrix.mul_assoc e.hom.matrix,
    Coeff.iso_hom_mul_inv, Matrix.one_mul, s.id]

end

namespace OneMotive

open GS Gm

variable {a : Shape} (M : OneMotive (Gm ℚ) a)

/-- Canonical inclusion of the Tate coefficient. -/
def tateι : Coeff.tate ⟶ M.cof :=
  Gm.cofIso.hom ≫ M.ι

def tateSplitting : Splitting M.tateι.matrix M.π.matrix :=
  preSplitting M.splitting Gm.cofIso

lemma tateι_col : M.tateι.matrix.col () = M.incl cofGen := by
  rw [tateι, Coeff.comp_matrix, ι_matrix, ← mulVec_single_one,
    ← mulVec_mulVec, mulVec_single_one, cofIso_hom_col, mulVec_inclMat]

lemma tateSplitting_s : M.tateSplitting.s = (M.projMat ℤ)ᵀ := rfl

/-- Difference cocycle in Tate coordinates. -/
def tateDiff (x : M.shape → ℤ_[p]) (σ : GalAbs ℚ) : ℤ_[p] :=
  (Gm.cofIso.inv.matrix.castInt _ *ᵥ M.diff p x σ) ()

lemma tateDiff_eq (x : M.shape → ℤ_[p]) (σ : GalAbs ℚ) :
    M.tateDiff p x σ = (bettiGenT p).symm ((Gm ℚ).tateCofEquiv p (M.diff p x σ)) :=
  cofIso_inv_tateCofEquiv ..

lemma tateDiff_mul (x : M.shape → ℤ_[p]) (σ τ : GalAbs ℚ) :
    M.tateDiff p x (σ * τ) =
      M.tateDiff p x σ + (cyc ℚ p σ).val * M.tateDiff p x τ := by
  rw [tateDiff_eq, tateDiff_eq, tateDiff_eq, diff_mul, map_add,
    tateCofEquiv_act, map_add, bettiGenT_symm_act]

lemma tateDiff_continuous (x : M.shape → ℤ_[p]) : Continuous (M.tateDiff p x) :=
  (continuous_apply ()).comp (continuous_const.matrix_mulVec (M.diff_continuous p x))

lemma tateι_tateDiff (x : M.shape → ℤ_[p]) (σ : GalAbs ℚ) :
    M.tateι.matrix.castInt _ *ᵥ (fun _ => M.tateDiff p x σ) = M.cof.act p σ *ᵥ x - x := by
  rw [show (fun _ => M.tateDiff p x σ) =
    Gm.cofIso.inv.matrix.castInt _ *ᵥ M.diff p x σ from rfl]
  rw [mulVec_mulVec, ← castInt_mul, tateι, Coeff.comp_matrix, Matrix.mul_assoc,
    Coeff.iso_hom_mul_inv, Matrix.mul_one, ι_matrix, castInt_inclMat,
    mulVec_inclMat, incl_diff]

lemma tateDiff_eval (x : M.shape → ℤ) (σ : GalAbs ℚ) (k : ℕ) :
    (bettiRootIso _ (PadicInt.toZModPow k (M.tateDiff p (fun i => x i) σ))).toMul.val.val =
      σ (unit (M.endpoint ((p : ℕ)^k) x)).val / (unit (M.endpoint ((p : ℕ)^k) x)).val := by
  rw [tateDiff_eq, bettiGenT_symm_val, diff_eval, unit_sub, unit_galois, Units.val_div_eq_div_val]
  rfl

/-- The division point obtained from the i-th logarithm. -/
def markRoot (n : ℕ) (i : a) : (AlgebraicClosure ℚ)ˣ :=
  unit (M.endpoint n (Pi.single (M.right i) 1))

lemma markRoot_pow {n : ℕ} (hn : n ≠ 0) (i : a) :
    (M.markRoot n i).val ^ n = algebraMap ℚ _ (unit (M.point i)).val := by
  rw [markRoot, ← Units.val_pow_eq_pow_val, ← unit_nsmul,
    M.smul_endpoint hn, M.proj_single_right, points_single, one_smul]
  rfl

lemma markRoot_complex (n : ℕ) (i : a) :
    qbarComplex (M.markRoot n i).val =
      Complex.exp (dlog ℂ (M.log i) / n) := by
  change (unit ((Gm ℚ).mapPts qbarComplex (M.endpoint _ _))).val = _
  rw [M.map_endpoint, M.perZ_single, one_smul]
  exact (Gm.expOver_complex _).trans (by rw [map_smul, smul_eq_mul, inv_mul_eq_div]; rfl)

lemma markRoot_step (n : ℕ) {m : ℕ} (hm : m ≠ 0) (i : a) :
    M.markRoot (n*m) i ^ m = M.markRoot n i := by
  rw [markRoot, ← unit_nsmul, M.smul_endpoint_mul _ hm, markRoot]

/-- Kummer formula at a mark. -/
lemma tateDiff_single (i : a) (σ : GalAbs ℚ) (k : ℕ) :
    (bettiRootIso _ (PadicInt.toZModPow k
      (M.tateDiff p (Pi.single (M.right i) 1) σ))).toMul.val.val =
        σ (M.markRoot ((p : ℕ)^k) i).val / (M.markRoot ((p : ℕ)^k) i).val := by
  rw [tateDiff_eq, bettiGenT_symm_val, diff_single_eval,
    unit_sub, unit_galois, Units.val_div_eq_div_val]
  rfl

/-- Marking by arbitrary nonzero rationals, principal logarithms. -/
def ofUnits (x : a → ℚˣ) : OneMotive (Gm ℚ) a where
  point i := unit.symm (x i)
  log i := (dlog ℂ).symm (Complex.log (x i).val)
  exp_log i := by
    apply val_eq_iff.mp
    rw [Gm.expOver_complex, LinearEquiv.apply_symm_apply,
      Complex.exp_log (Rat.cast_ne_zero.mpr (x i).ne_zero)]
    rfl

lemma ofUnits_point (x : a → ℚˣ) (i : a) :
    unit ((ofUnits x).point i) = x i := rfl

lemma ofUnits_log (x : a → ℚˣ) (i : a) :
    dlog ℂ ((ofUnits x).log i) = Complex.log (x i).val :=
  (dlog ℂ).apply_symm_apply _

lemma ofUnits_log_real (x : a → ℚˣ) (i : a) (hi : 0 < (x i).val) :
    dlog ℂ ((ofUnits x).log i) = Real.log (x i).val := by
  rw [ofUnits_log, Complex.ofReal_log (by exact_mod_cast hi.le), Complex.ofReal_ratCast]

lemma ofUnits_conj (x : a → ℚˣ) (i : a) (hi : 0 < (x i).val) :
    (ofUnits x).cof.conj *ᵥ Pi.single ((ofUnits x).right i) 1 =
      Pi.single ((ofUnits x).right i) 1 := by
  apply conj_single
  apply (dlog ℂ).injective
  rw [Gm.dlog_gal, ofUnits_log_real x i hi]
  exact Complex.conj_ofReal _

lemma ofUnits_markRoot_prime (x : a → ℚˣ) (i : a) (hi : (x i).val = (p : ℕ)) (n : ℕ) :
    ((ofUnits x).markRoot n i).val = bettiPosPow p (n : ℚ≥0)⁻¹ := by
  have hi' : 0 < (x i).val := by rw [hi]; exact_mod_cast p.prop.pos
  apply (show Function.Injective qbarComplex from qbarComplex.injective)
  rw [markRoot_complex, ofUnits_log_real x i hi', hi, bettiPosPow_complex,
    Real.rpow_def_of_pos (by exact_mod_cast p.prop.pos), Complex.ofReal_exp, div_eq_mul_inv]
  push_cast
  rfl

end OneMotive

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
