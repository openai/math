module

public import OAI.NumberTheory.Langlands.ArchRS.Gamma

/-!
# Factor in the Rankin–Selberg integral functional equation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArchRS

variable {n m : ℕ} {K : Type} [NontriviallyNormedField K]

/-- Factor multiplying the original integral to obtain the reflected dual integral. -/
def factor [LocalFld K] (χ : Fin n → LocalChar K) (τ : Fin m → LocalChar K) : Mer :=
  Mer.const (((∏ j, τ j) (-1) : ℂ) ^ (n - 1)) * MerUnits.val (rawGamma χ τ)

variable [LocalFld K]

theorem rawGamma_snoc (χ : Fin n → LocalChar K) (τ : Fin m → LocalChar K) (a : LocalChar K) :
    rawGamma χ (Fin.snoc τ a) = rawGamma χ τ * twistGamma χ a := by
  rw [rawGamma_twist, Fin.prod_univ_castSucc, rawGamma_twist]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem factor_zero (χ τ : Fin 0 → LocalChar K) : factor χ τ = 1 := by
  simp [factor, rawGamma]

theorem factor_snoc (χ : Fin n → LocalChar K) (τ : Fin m → LocalChar K) (a : LocalChar K) :
    factor χ (Fin.snoc τ a) =
      Mer.const ((a (-1) : ℂ) ^ (n - 1)) * MerUnits.val (twistGamma χ a) * factor χ τ := by
  rw [factor, rawGamma_snoc, Fin.prod_univ_castSucc, factor]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, ContinuousMonoidHom.mul_apply, Units.val_mul,
    mul_pow, map_mul]
  ring

/-- Factor for the negative Fourier transform in Godement–Jacquet. -/
def minusGamma (τ : Fin m → LocalChar K) (a : LocalChar K) : Mer :=
  Mer.const (((∏ j, τ j) (-1) : ℂ) * (a (-1) : ℂ) ^ m) * MerUnits.val (twistGamma τ a)

omit [LocalFld K] in
private theorem sign_sq (a : LocalChar K) (k : ℕ) :
    (a (-1) : ℂ) ^ k * (a (-1) : ℂ) ^ k = 1 := by
  rw [← mul_pow, ← Units.val_mul, ← map_mul]
  simp

theorem factor_snoc_left (χ τ : Fin m → LocalChar K) (a : LocalChar K) :
    factor (Fin.snoc χ a) τ =
      Mer.const ((a (-1) : ℂ) ^ m) * minusGamma τ a * factor χ τ := by
  let c : ℂ := (∏ j, τ j) (-1)
  have hc : c ^ m = c * c ^ (m - 1) := by
    dsimp [c]
    cases m
    · simp
    · rw [pow_succ', Nat.add_sub_cancel]
  rw [minusGamma, ← mul_assoc, ← map_mul, mul_left_comm _ ((∏ j, τ j) (-1) : ℂ),
    sign_sq, mul_one]
  rw [factor, factor, rawGamma_comm, rawGamma_snoc, rawGamma_comm, Nat.add_sub_cancel, hc]
  simp only [c, map_mul]
  ring

end OAI.NumberTheory.Langlands.ArchRS
