module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Peel.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace
public import Mathlib.RepresentationTheory.Character

/-!
# From determinants to characters

Two ℓ-adic class functions on the absolute Galois group:
* stamp, interpolating the point counts at good primes away from ℓ;
* character of the Tate representation.

This file performs the key local transition.
It also prepares the continuity inputs to the density arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

open Common _root_.Representation Representation Polynomial

variable {K : Type} [Field K] [NumberField K] (A B : AV K) (ℓ : Nat.Primes)

def stamp (g : GalAbs K) : ℚ_[ℓ] :=
  algebraMap ℤ_[ℓ] ℚ_[ℓ] (cyc K ℓ (g⁻¹)) ^ A.dim * (A.ρV ℓ g).charpoly.eval 1

open scoped ModuleTop in
lemma matrix_cont {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ_[ℓ] (A.Vp ℓ)) :
    Continuous fun g => LinearMap.toMatrix b b (A.ρV ℓ g) := by
  refine continuous_matrix fun i j => ?_
  simp_rw [LinearMap.toMatrix_apply]
  exact (b.coord i).continuous_of_finiteDimensional.comp
    (CRep.continuous_ρ (X := A.VpRep ℓ) continuous_id continuous_const)

lemma character_cont : Continuous (A.ρV ℓ).character := by
  unfold character
  let b := Module.finBasis ℚ_[ℓ] (A.Vp ℓ)
  simp_rw [LinearMap.trace_eq_matrix_trace _ b]
  exact (matrix_cont _ _ b).matrix_trace

lemma stamp_cont : Continuous (stamp A ℓ) := by
  refine Continuous.mul ((Continuous.pow ?_) _) ?_
  · exact (continuous_algebraMap ℤ_[ℓ] ℚ_[ℓ]).comp
      (Units.continuous_val.comp ((cyc_continuous _ _).comp continuous_inv))
  · let b := Module.finBasis ℚ_[ℓ] (A.Vp ℓ)
    simp_rw [LinearMap.eval_charpoly, ← LinearMap.det_toMatrix b, map_sub]
    exact (continuous_const.sub (matrix_cont _ _ b)).matrix_det

lemma stamp_conj (g x : GalAbs K) :
    stamp A ℓ (x * g * x⁻¹) = stamp A ℓ g := by
  have hc : cyc K ℓ ((x * g * x⁻¹)⁻¹) = cyc K ℓ (g⁻¹) := by
    simp
  rw [stamp, stamp, hc, map_mul, map_mul]
  let u := (A.ρV ℓ).toHomUnits x
  let e : A.Vp ℓ ≃ₗ[ℚ_[ℓ]] A.Vp ℓ := _root_.LinearEquiv.ofLinearMap _ _ u.val_inv u.inv_val
  rw [show A.ρV ℓ x * A.ρV ℓ g * A.ρV ℓ (x⁻¹) = e.conj (A.ρV ℓ g) from rfl,
    LinearEquiv.charpoly_conj]

variable [Algebra ℚ_[ℓ] ℂ]

lemma map_character (g : GalAbs K) :
    algebraMap ℚ_[ℓ] ℂ ((A.ρV ℓ).character g) = (A.ρVC ℓ).character g :=
  (LinearMap.trace_baseChange (A.ρV ℓ g) ℂ).symm

variable [Places K] (v : FPlace K) (hv : ℓ ≠ v.p) (ha : A.GoodAt v)

include hv in
lemma map_stamp (n : ℕ) :
    algebraMap ℚ_[ℓ] ℂ (stamp A ℓ (v.arithFrob⁻¹ ^ n)) =
      ((v.q : ℂ) ^ n) ^ A.dim * (A.ρVC ℓ (v.arithFrob⁻¹ ^ n)).charpoly.eval 1 := by
  rw [stamp, ← inv_pow, inv_inv, map_pow, Units.val_pow_eq_pow_val, cyc_arithFrob _ hv.symm]
  rw [GS.ρVC, Representation.baseChange_apply ℂ, LinearMap.charpoly_baseChange, eval_map]
  simp only [map_mul, map_pow, map_natCast]
  rw [← eval₂_at_apply, map_one]

include hv ha

lemma euler_good : A.euler v = (A.ρVC ℓ v.arithFrob⁻¹).charpoly := by
  rw [A.eulerCompatible.eq_frobPoly _ _ hv,
    frobPoly_unramified _ _ _ (A.unram_ρVC _ ha _ hv)]
  rfl

lemma stamp_frob :
    algebraMap ℚ_[ℓ] ℂ (stamp A ℓ v.arithFrob⁻¹) =
      (v.q : ℂ) ^ A.dim * (A.euler v).eval 1 := by
  rw [euler_good _ _ _ hv ha]
  simpa only [pow_one] using map_stamp A _ _ hv 1

lemma stamp_power (n : ℕ) :
    algebraMap ℚ_[ℓ] ℂ (stamp A ℓ (v.arithFrob⁻¹ ^ n)) =
    Peel.count (Real.sqrt v.q) (A.euler v).roots n := by
  rw [map_stamp _ _ _ hv, map_pow, euler_good _ _ _ hv ha, Peel.count]
  congr 1
  · rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree, GS.finrank_VpC, pow_mul, pow_right_comm _ n 2,
      ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  · rw [(IsAlgClosed.splits _).eval_eq_prod_roots, (LinearMap.charpoly_monic _).leadingCoeff,
      roots_charpoly_pow, Multiset.map_map]
    simp

omit [Algebra ℚ_[ℓ] ℂ] in
/-- Peel the eigenvalues from stamp values along one progression.
This gives character values at every power. -/
lemma character_power (hb : B.GoodAt v) {h : ℕ} (hh : 0 < h)
    (H : ∀ k, stamp A ℓ (v.arithFrob⁻¹ ^ (1 + h * k)) = stamp B ℓ (v.arithFrob⁻¹ ^ (1 + h * k)))
    (n : ℕ) :
    (A.ρV ℓ).character (v.arithFrob⁻¹ ^ n) = (B.ρV ℓ).character (v.arithFrob⁻¹ ^ n) := by
  let := padicComplex ℓ
  have y : 1 < Real.sqrt v.q := by
    rw [Real.lt_sqrt (by norm_num), one_pow]
    exact_mod_cast v.one_lt_q
  have e : (A.euler v).roots = (B.euler v).roots :=
    Peel.recover y hh (fun _ => A.weight_good _ ha) (fun _ => B.weight_good _ hb)
      fun k => by rw [← stamp_power _ _ _ hv ha, ← stamp_power _ _ _ hv hb, H k]
  apply (algebraMap ℚ_[ℓ] ℂ).injective
  rw [map_character, map_character, character, character, map_pow, map_pow (B.ρVC ℓ),
    trace_pow, trace_pow, ← euler_good _ _ _ hv ha, ← euler_good _ _ _ hv hb, e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
