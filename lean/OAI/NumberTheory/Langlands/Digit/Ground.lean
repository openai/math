module

public import OAI.ArithmeticGeometry.Langlands.AinfBrackets
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Ground checks

Reader checkpoints for P1 (`orddigit`, `H1.4`, etc.). Collecting
properties to make it easy to verify the meaning of `AinfC` and
its basic operations, independently of implementation details.
Depth here in p-units throughout.
-/

public section

namespace OAI.NumberTheory.Langlands.Digit.Ground

open ArithmeticGeometry.Langlands Langlands

open Filter Topology

variable (p : ℕ) [Fact p.Prime]

local notation "K" => Cp p
local notation "K₀" => QpBar p
local notation "F" => Tilt p (Cp p)
local notation "A" => AinfC p

theorem fields :
    IsAlgClosure ℚ_[p] K₀ ∧
    (∀ x, ‖algebraMap ℚ_[p] K₀ x‖ = ‖x‖) ∧
    CompleteSpace K ∧ IsUltrametricDist K ∧ IsAlgClosed K ∧
    DenseRange (algebraMap K₀ K) ∧ (∀ x, ‖algebraMap K₀ K x‖ = ‖x‖) ∧
    (∀ x, algebraMap ℚ_[p] K x = algebraMap K₀ K (algebraMap ℚ_[p] K₀ x)) := by
  refine ⟨inferInstance, fun x => ?_, inferInstance, inferInstance, inferInstance, Cp.denseRange p,
    fun x => ?_, IsScalarTower.algebraMap_apply ℚ_[p] K₀ K⟩ <;>
    simp only [norm_algebraMap, norm_one, mul_one]

theorem tilt :
    CompleteSpace F ∧ IsUltrametricDist F ∧ IsAlgClosed F ∧ CharP F p ∧
    (∀ x : F, ‖x‖ = ‖x.val 0‖) ∧
    (∀ (x y : F) n, (x * y).val n = x.val n * y.val n) ∧
    (∀ (x y : F) n, Tendsto (fun k => (x.val (n + k) + y.val (n + k)) ^ (p ^ k))
      atTop (𝓝 ((x + y).val n))) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun x => x.norm_val_zero.symm,
    Tilt.val_mul, Tilt.tendsto_pow_add⟩

theorem witt :
    (∀ x : unitBall F, (Ainf.theta p K (WittVector.teichmuller p x) : K) = x.val.val 0) ∧
    (∀ (w : A) n, w.digit n ^ (p ^ n) = w.coeff n) ∧
    (∀ (w : A) (k : ℕ), (p : A) ^ k ∣
      w - ∑ n ∈ Finset.range k, WittVector.teichmuller p (w.digit n) * (p : A) ^ n) ∧
    (∀ (w : A) n, (Witt.frob w).coeff n = w.coeff n ^ p) ∧
    (∀ j, boxPhi p j = Witt.frob ^ j) := by
  refine ⟨fun x => ?_, WittVector.digit_pow, WittVector.dvd_sub_sum, Witt.coeff_frob, boxPhi_eq p⟩
  rw [Ainf.theta_teichmuller]
  rfl

theorem scale :
    (∀ r s, Tilt.scale p (r + s) = Tilt.scale p r * Tilt.scale p s) ∧
    (∀ r, ‖Tilt.scale p r‖ = (p : ℝ) ^ (-(r : ℝ))) ∧
    (Tilt.scale p 1).val 0 = p ∧
    (∀ r, boxBracket p r = WittVector.teichmuller p (boxTilt p r)) :=
  ⟨Tilt.scale_add p, Tilt.norm_scale p, Tilt.sharp_pFlat p, boxBracket_eq p⟩

end OAI.NumberTheory.Langlands.Digit.Ground
