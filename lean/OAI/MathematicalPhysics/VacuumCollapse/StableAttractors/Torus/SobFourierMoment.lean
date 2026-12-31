module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Fourier moments (derivatives of plane waves)

Plane waves are eigenfunctions of `pds` with eigenvalue the corresponding
monomial at `i ξ`. Bounding all these monomials times a coefficient gives
an isotropic decay estimate for the coefficient.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open scoped Real ContDiff ComplexConjugate

variable {d : ℕ} (w : List (Fin d)) (i : Fin d) (ξ : X d)

/-- Monomial symbol of a partial derivative. -/
@[expose]
def pdsSymbol (w : List (Fin d)) (ξ : X d) : ℂ := (w.map fun i => Complex.I * ξ i).prod

@[simp]
theorem pdsSymbol_nil : pdsSymbol [] ξ = 1 := by simp [pdsSymbol]

theorem pdsSymbol_cons : pdsSymbol (i::w) ξ = Complex.I * ξ i * pdsSymbol w ξ := by
  simp [pdsSymbol]

theorem pdsSymbol_append (v : List (Fin d)) :
    pdsSymbol (w ++ v) ξ = pdsSymbol w ξ * pdsSymbol v ξ := by simp [pdsSymbol]

theorem pdsSymbol_eq : pdsSymbol w ξ = Complex.I ^ w.length * ↑(w.map ξ).prod := by
  change _ = _ * Complex.ofRealHom (w.map ξ).prod
  rw [pdsSymbol, List.prod_map_mul, List.map_const', List.prod_replicate,
    map_list_prod, List.map_map]
  rfl

theorem conj_pdsSymbol : conj (pdsSymbol w ξ) = pdsSymbol w (-ξ) := by
  induction w <;> simp [pdsSymbol_cons, *]

theorem pdsSymbol_smul (r : ℝ) :
    pdsSymbol w (r • ξ) = r ^ w.length • pdsSymbol w ξ := by
  rw [pdsSymbol_eq, pdsSymbol_eq]
  change _ * Complex.ofReal (w.map fun i => r * ξ i).prod = _
  rw [List.prod_map_mul, List.map_const', List.prod_replicate, Complex.ofReal_mul,
    Complex.real_smul, mul_left_comm]

theorem norm_pdsSymbol : ‖pdsSymbol w ξ‖ ≤ ‖ξ‖ ^ w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [pdsSymbol_cons, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      List.length_cons, pow_succ']
    exact mul_le_mul (norm_le_pi_norm ξ i) ih (norm_nonneg _) (norm_nonneg _)

theorem norm_pdsSymbol_br : ‖pdsSymbol w ξ‖ ≤ br ξ ^ w.length :=
  (norm_pdsSymbol ..).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_br _) _)

@[fun_prop]
theorem contDiff_pdsSymbol {k : ℕ∞ω} : ContDiff ℝ k (pdsSymbol w) := by
  induction w with
  | nil => simpa only [funext pdsSymbol_nil] using contDiff_const
  | cons i w ih =>
    rw [funext (pdsSymbol_cons w i)]
    change ContDiff ℝ k (fun x : X d => Complex.I * Complex.ofRealCLM (x i) * pdsSymbol w x)
    fun_prop

theorem pdsSymbol_neg : pdsSymbol w (-ξ) = (w.map fun i => -Complex.I * ξ i).prod := by
  simp [pdsSymbol]

theorem pdsSymbol_lat (k : Z d) :
    pdsSymbol w (lat k) = (w.map fun i => Complex.I * k i).prod := by
  simp [pdsSymbol, lat]

theorem pd_complex_mul (z : ℂ) (f : X d → ℂ) (x : X d) :
    pd i (fun x => z * f x) x = z * pd i f x := by
  change pd i (z • f) x = _
  simp [pd, fderiv_const_smul_field]

theorem pds_wave_mul (z : ℂ) (x : X d) :
    pds w (fun x => wave ξ x * z) x = wave ξ x * (pdsSymbol w ξ * z) := by
  induction w generalizing x with
  | nil => simp [pds]
  | cons i w ih =>
    change pd i (pds w _) x = _
    rw [funext ih, pdsSymbol_cons]
    simp only [mul_comm _ (pdsSymbol w ξ * z), pd_complex_mul, pd_wave]; ring

theorem pds_wave (x : X d) : pds w (wave ξ) x = wave ξ x * pdsSymbol w ξ := by
  simpa using pds_wave_mul w ξ 1 x

theorem br_pow_pdsSymbol (n : ℕ) : ∃ w : List (Fin d), w.length ≤ n ∧
    br ξ ^ n ≤ (4*(d+1 : ℝ))^n * ‖pdsSymbol w ξ‖ := by
  rcases le_or_gt ‖ξ‖ 1 with h | h
  · refine ⟨[], Nat.zero_le _, ?_⟩
    rw [pdsSymbol_nil, norm_one, mul_one]
    gcongr
    refine (br_le_norm _).trans ?_
    rw [mul_comm 4]; gcongr; linarith
  · obtain ⟨i, hi⟩ : ∃ i, ‖ξ‖ ≤ ‖ξ i‖ := by
      by_contra! e
      exact (lt_irrefl _) ((pi_norm_lt_iff (zero_lt_one.trans h)).mpr e)
    refine ⟨List.replicate n i, by simp, ?_⟩
    rw [pdsSymbol, List.map_replicate, List.prod_replicate, norm_pow, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, ← mul_pow]
    gcongr
    refine (br_le_norm _).trans ?_
    rw [mul_comm 4, mul_assoc]
    gcongr; linarith

theorem decay_of_pdsSymbol (n : ℕ) {z : ℂ} {r : ℝ}
    (h : ∀ w : List (Fin d), w.length ≤ n → ‖pdsSymbol w ξ * z‖ ≤ r) :
    ‖z‖ ≤ (4*(d+1 : ℝ))^n * r * (br ξ ^ n)⁻¹ := by
  obtain ⟨w, hw, hb⟩ := br_pow_pdsSymbol ξ n
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm ‖z‖]
  refine (mul_le_mul_of_nonneg_right hb (norm_nonneg z)).trans ?_
  rw [mul_assoc, ← norm_mul]
  gcongr; exact h w hw

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
