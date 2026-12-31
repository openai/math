module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.ShaderMul
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Sheen
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Scalar

/-!
# Peek-to-decoder matrices

At a single axis, if u is the peek and v the decoding of a slot section,
we will arrange that on caps,

    Steep u = Q v.

Here Steep includes undoing the absolute face representatives, using
level-m prints. We collect the congruences ensuring this relation behaves
well in the coefficient exponent m and cutoffs (and for changes of
coefficient used as auxiliary generators).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Local BKF

variable {p : ℕ} [Fact p.Prime] {I J : Type}

namespace Shader

variable [Fintype I] [DecidableEq I] (S : Shader p I)
    (ρ : AbsGal ℚ → Matrix I I ℤ_[p])

/-- Positive matrix times inverse representative action. -/
def steep (a : ℝ) (m : ℕ) : Matrix I I (Light p) :=
  S.P a * sheen (fun g ↦ ρ g⁻¹) m

/-- Partial inverse (mod p^m). -/
def descent (a : ℝ) (m : ℕ) : Matrix I I (Light p) :=
  sheen ρ m * S.U a

variable {ρ}

theorem steep_coherent (h : Continuous ρ) (a) {m n} (le : m ≤ n) :
    CongMat ((p : Light p) ^ m) (S.steep ρ a n) (S.steep ρ a m) :=
  CongMat.refl.mul (sheen_coherent (ρ := fun g ↦ ρ g⁻¹) (h.comp continuous_inv) le)

variable {S}

namespace Good

variable (s : S.Good)
include s

theorem steep_zero (ρ) (m) : S.steep ρ 0 m = sheen (fun g ↦ ρ g⁻¹) m := by
  rw [steep, s.P_zero, Matrix.one_mul]

theorem rise_mul_steep (ρ) (m) {a c a' c'} (h : S.Step a c a' c') :
    S.Q c' • (S.rise a c a' c' * S.steep ρ a m) = S.Q c • S.steep ρ a' m := by
  rw [steep, steep, ← Matrix.mul_assoc, ← smul_mul_assoc, s.rise_mul_P h, smul_mul_assoc]

end Good

variable (S)
variable (h : Continuous ρ) (e : ∀ g, ρ g * ρ g⁻¹ = 1)
include h e

theorem steep_mul_sheen (a m) :
    CongMat ((p : Light p) ^ m) (S.steep ρ a m * sheen ρ m) (S.P a) := by
  rw [steep, Matrix.mul_assoc]
  have hc := sheen_inverse (ρ := fun g ↦ ρ g⁻¹) (h.comp continuous_inv) h
    (fun g ↦ by simpa using e g⁻¹) m
  exact (CongMat.refl.mul hc).trans (by rw [Matrix.mul_one]; exact .refl)

variable {S}

namespace Good
variable (s : S.Good)
include s

theorem steep_mul_descent (a m) :
    CongMat ((p : Light p) ^ m) (S.steep ρ a m * S.descent ρ a m) (S.B a • 1) := by
  rw [descent, ← Matrix.mul_assoc, ← s.P_mul_U]
  exact (S.steep_mul_sheen h e a m).mul .refl

theorem descent_mul_steep (a m) :
    CongMat ((p : Light p) ^ m) (S.descent ρ a m * S.steep ρ a m) (S.B a • 1) := by
  rw [descent, steep, ← Matrix.mul_assoc, Matrix.mul_assoc (sheen ρ m) (S.U a),
    s.U_mul_P, mul_smul_comm, Matrix.mul_one, smul_mul_assoc]
  exact (sheen_inverse (τ := fun g ↦ ρ g⁻¹) h (h.comp continuous_inv) e m).smul _

end Good

end Shader

namespace Shader

variable [Fintype I] [DecidableEq I] (S : Shader p I)

theorem leg_dvd_of_mono (p : ℕ) [Fact p.Prime] {c r : ℝ} (le : c ≤ r) :
    leg p 0 c ∣ leg p 0 r := by
  refine ⟨leg p c r, ?_⟩
  apply Steps.ext
  intro x
  rw [Steps.mul_apply, leg_apply, leg_apply, leg_apply, ix_zero, jump_bot, jump_bot,
    δ_mul_jump p (ix_mono x le)]

theorem Q_dvd_minus {c r k} (le : c ≤ r) (n : S.n ≤ k) :
    S.Q c ∣ (minus p k).Q r := by
  rw [S.Q_leg, (minus p k).Q_leg]
  exact (pow_dvd_pow_of_dvd (leg_dvd_of_mono p le) _).trans (pow_dvd_pow _ n)

variable (ρ : AbsGal ℚ → Matrix I I ℤ_[p]) {τ : AbsGal ℚ → Matrix Unit Unit ℤ_[p]}

/-- Every Light matrix from a sufficiently negative Tate lattice can be
matched by a matrix on decodings. -/
theorem minus_feed {c r k} (le : c ≤ r) (n : S.n ≤ k) (ht : Continuous τ)
    (e : ∀ g, τ g * τ g⁻¹ = 1)
    (a m) (W : Matrix I Unit (Light p)) :
    ∃ D : Matrix I Unit (Light p), CongMat ((p : Light p) ^ m)
      (S.Q c • (D * (minus p k).steep τ 0 m))
      ((minus p k).Q r • (S.steep ρ a m * W)) := by
  obtain ⟨q,hq⟩ := S.Q_dvd_minus le n
  refine ⟨q • (S.steep ρ a m * W * sheen τ m), ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_assoc, smul_smul, ← hq]
  apply CongMat.smul
  have hp : (minus p k).P 0 = 1 := by
    refine eq_light_matrix fun x ↦ ?_
    rw [map_P, mmap_one]
    rfl
  have h : CongMat ((p : Light p) ^ m) (sheen τ m * (minus p k).steep τ 0 m) 1 := by
    rw [steep, hp, Matrix.one_mul]
    exact sheen_inverse (τ := fun g ↦ τ g⁻¹) ht (ht.comp continuous_inv) e m
  exact (CongMat.refl.mul h).trans (by rw [Matrix.mul_one]; exact .refl)

end Shader
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
