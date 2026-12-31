module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero

public import OAI.NumberTheory.Langlands.UltraSB
public import OAI.NumberTheory.Langlands.FiniteRS.Pivot
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Mathlib.Topology.MetricSpace.Ultra.Pi
import OAI.NumberTheory.Langlands.AddCharacter.ScaleUltra

/-! # Local SB lemmas -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open MeasureTheory.Langlands

open _root_.MeasureTheory Matrix

variable {K : Type} [NontriviallyNormedField K]
  {m : ℕ} {Φ : (Fin m → K) → ℂ}

/-- Right translation of row test. -/
def vecT (Φ : (Fin m → K) → ℂ) (g : MGL m K) (x : Fin m → K) : ℂ :=
  Φ (x ᵥ* g.val)

lemma sb_vecT (hΦ : IsLocalSB Φ) (g : MGL m K) : IsLocalSB (vecT Φ g) := by
  let e : (Fin m → K) ≃ₜ+ (Fin m → K) :=
    { toFun := (· ᵥ* g.val)
      invFun := (· ᵥ* (g⁻¹).val)
      left_inv := fun _ => by simp [vecMul_vecMul]
      right_inv := fun _ => by simp [vecMul_vecMul]
      map_add' := fun _ _ => add_vecMul _ _ _
      continuous_toFun := continuous_id.matrix_vecMul continuous_const
      continuous_invFun := continuous_id.matrix_vecMul continuous_const }
  exact hΦ.comp e

/-- Multiply by a character. -/
def modulate (ψ : AddCharacter K) (Φ : (Fin m → K) → ℂ)
    (y x : Fin m → K) : ℂ :=
  ψ (x ⬝ᵥ y) * Φ x

variable [LocalFld K]

lemma fourier_modulate [MeasurableSpace K] [BorelSpace K] (ψ : AddCharacter K)
    (Φ : (Fin m → K) → ℂ) (y z : Fin m → K) :
    ψ.fourierVec (modulate ψ Φ y) z = ψ.fourierVec Φ (z + y) := by
  simp [modulate, AddCharacter.fourierVec, AddCharacter.fourierVecWith, mul_assoc]

variable [IsUltrametricDist K]

lemma lc_vecT (hΦ : IsLocalSB Φ) : IsLocallyConstant (vecT Φ) :=
  hΦ.lc_family (X := MGL m K) (a := fun g x => x ᵥ* g.val) (b := fun g x => x ᵥ* (g⁻¹).val)
    (continuous_snd.matrix_vecMul (Units.continuous_val.comp continuous_fst))
    (continuous_snd.matrix_vecMul (Units.continuous_val.comp continuous_fst.inv))
    (fun g x => by simp [vecMul_vecMul])

lemma sb_modulate (ψ : AddCharacter K) (hΦ : IsLocalSB Φ) (y : Fin m → K) :
    IsLocalSB (modulate ψ Φ y) :=
  hΦ.lc_mul ((ψ.locallyConstant_ultra.comp_continuous (continuous_id.dotProduct
    continuous_const)).comp _)

/-- Cutoff equal to one on prescribed ball. -/
theorem sb_one (m : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (r : ℝ) :
    ∃ Φ : (Fin m → K) → ℂ, IsLocalSB Φ ∧ ∀ x, ‖x‖ ≤ r → Φ x = 1 := by
  let t := max r 1
  have ht : 0 < t := zero_lt_one.trans_le (le_max_right _ _)
  exact ⟨_, .indicator (IsUltrametricDist.isOpen_closedBall _ ht.ne') (isCompact_closedBall 0 t) 1,
    fun _ hx => Set.indicator_of_mem (mem_closedBall_zero_iff.mpr
      (hx.trans (le_max_left _ _))) _⟩


open scoped NNReal
open MGL

variable [MeasurableSpace K] [BorelSpace K]

variable (K) in
/-- Inputs from local Fourier theory. -/
class Fourier : Prop where
  sb_hat {ψ : AddCharacter K} (hψ : ψ ≠ 1) {m : ℕ} {Φ : (Fin m → K) → ℂ}
      (hΦ : IsLocalSB Φ) : IsLocalSB (ψ.fourierVec Φ)
  haar_inv {ψ : AddCharacter K} (hψ : ψ ≠ 1) : ψ⁻¹.haar = ψ.haar
  inversion {ψ : AddCharacter K} (hψ : ψ ≠ 1) {m : ℕ} {Φ : (Fin m → K) → ℂ}
      (hΦ : IsLocalSB Φ) : ψ⁻¹.fourierVec (ψ.fourierVec Φ) = Φ
  hat_add {ψ : AddCharacter K} (hψ : ψ ≠ 1) {m : ℕ} {Φ Φ' : (Fin m → K) → ℂ}
      (hΦ : IsLocalSB Φ) (hΦ' : IsLocalSB Φ') :
    ψ.fourierVec (Φ+Φ') = ψ.fourierVec Φ + ψ.fourierVec Φ'
  hat_smul {ψ : AddCharacter K} (hψ : ψ ≠ 1) {m : ℕ} {Φ : (Fin m → K) → ℂ}
      (hΦ : IsLocalSB Φ) (c : ℂ) : ψ.fourierVec (c • Φ) = c • ψ.fourierVec Φ
  hat_vecT {ψ : AddCharacter K} (hψ : ψ ≠ 1) {m : ℕ} {Φ : (Fin m → K) → ℂ}
      (hΦ : IsLocalSB Φ) (g : MGL m K) (y) :
    ψ.fourierVec (vecT Φ g) y = nu (-1) g * ψ.fourierVec Φ ((g⁻¹).val *ᵥ y)


abbrev leftFactor (d : ℕ) (g : MGL m K) : ℝ≥0 :=
  (detNorm g).toNNReal⁻¹ ^ d

omit [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] in
lemma leftFactor_smul (d : ℕ) (g : MGL m K) (c : ℂ) :
    leftFactor d g • c = nu (-d) g * c := by
  rw [NNReal.smul_def, Complex.real_smul, leftFactor, NNReal.coe_pow, NNReal.coe_inv,
    Real.coe_toNNReal _ (detNorm_pos g).le, Complex.ofReal_pow, Complex.ofReal_inv,
    inv_pow, nu_neg, nu_apply, Complex.cpow_natCast]

variable (K) in
/-- Input from GL geometry. -/
class Jacobian : Prop where
  left {m d : ℕ} (g : MGL m K)
    (μ : Measure (Matrix (Fin m) (Fin d) K))
      [IsAddHaarMeasureForMapOrZero μ] :
    MeasurePreserving (g.val * ·) μ (leftFactor d g • μ)
  right {m d : ℕ} (g : MGL d K)
    (μ : Measure (Matrix (Fin m) (Fin d) K))
      [IsAddHaarMeasureForMapOrZero μ] :
    MeasurePreserving (· * g.val) μ (leftFactor m g • μ)

export Fourier (sb_hat hat_add hat_smul hat_vecT inversion)

end OAI.NumberTheory.Langlands.FiniteRS
