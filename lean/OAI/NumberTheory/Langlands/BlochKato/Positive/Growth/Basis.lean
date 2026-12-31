module

public import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Primitives
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.House

/-! # Producing coordinates by the house bound -/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Positive.Growth

open Filter _root_.NumberField Real

variable (K : Type) [Field K] [NumberField K]

theorem repr_bound :
    ∃ c : ℝ, ∀ (x : 𝓞 K) i, ‖(RingOfIntegers.basis K).repr x i‖ ≤ c * house (x : K) := by
  classical
  suffices ∃ c : ℝ, ∀ (x : 𝓞 K) i,
      ‖((((integralBasis K).reindex (equivReindex K).symm).repr x i) : ℂ)‖ ≤
        c * house (x : K) by
    obtain ⟨c, h⟩ := this
    refine ⟨c, fun x i => ?_⟩
    specialize h x ((equivReindex K).symm i)
    rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply] at h
    have eq : (integralBasis K).repr x i = (((RingOfIntegers.basis K).repr x i) : ℚ) :=
      integralBasis_repr_apply K x i
    simpa [eq, Int.norm_eq_abs] using h
  exact ⟨_, house.basis_repr_norm_le_const_mul_house K⟩

public theorem q_pow (v : FinPlace ℚ) (a : ℝ) :
    (v.q : ℝ) ^ a = exp (a * ell v) := by
  rw [rpow_def_of_pos (by exact_mod_cast v.q_pos), ell, mul_comm]

public theorem coordinates_of_bound {p : ℕ} [Fact p.Prime]
    (σ : K →+* QpBar p) {f : FinPlace ℚ → QpBar p} {a C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ v in cofinite, ∃ t, f v = σ t ∧ IsIntegral ℤ t ∧
      ∀ φ : K →+* ℂ, ‖φ t‖ ≤ C * (v.q : ℝ) ^ a) :
    Nonempty (Coordinates f a) := by
  classical
  let P (v : FinPlace ℚ) (x : 𝓞 K) :=
    f v = σ x ∧ house (x : K) ≤ C * (v.q : ℝ) ^ a
  let x (v) := if h : ∃ x, P v x then h.choose else 0
  have hx : ∀ᶠ v in cofinite, P v (x v) := by
    filter_upwards [h] with v hv
    obtain ⟨t, e, hi, b⟩ := hv
    have : ∃ x, P v x :=
      ⟨⟨t, hi⟩, e, (pi_norm_le_iff_of_nonneg (by positivity)).mpr b⟩
    simpa only [x, dite_eq_left this] using this.choose_spec
  obtain ⟨c, hc'⟩ := repr_bound K
  let b := RingOfIntegers.basis K
  let r := |c| * C
  refine ⟨⟨_, fun i => σ (b i), fun i =>
    (RingOfIntegers.isIntegral_coe (b i)).map σ.toIntAlgHom,
    fun v i => b.repr (x v) i, r, ?_⟩⟩
  filter_upwards [hx] with v hv
  constructor
  · rw [hv.1]
    have eq := congrArg (σ.comp (algebraMap (𝓞 K) K)) (b.sum_repr (x v)).symm
    rw [map_sum] at eq
    simp only [zsmul_eq_mul, map_mul, map_intCast] at eq
    exact eq
  · intro i
    refine (hc' (x v) i).trans
      ((mul_le_mul (le_abs_self _) hv.2 (house_nonneg _) (abs_nonneg _)).trans ?_)
    rw [← mul_assoc, q_pow, exp_add]
    exact mul_le_mul_of_nonneg_right (add_one_le_exp r |>.trans' (le_add_of_nonneg_right zero_le_one))
      (exp_pos _).le

end OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
