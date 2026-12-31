module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Choir
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor

/-!
# Use an individual choir as archimedean rotor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Choir

open TimeGroup

variable {K d J : Type} (C : Choir K d J)

def rotor (p : ℕ) [Fact p.Prime] (b : C.B) : Rotor K p (Fin (C.wide b)) where
  X z := Real.sqrt (scale z) • C.W b z.2
  P _ := 1
  rate := 1/2

variable (p : ℕ) [Fact p.Prime]

@[simp] theorem rotor_U (b : C.B) (g : K) : (C.rotor p b).U g = C.W b g := by
  change Real.sqrt (Real.exp 0) • _ = _
  rw [Real.exp_zero, Real.sqrt_one, one_smul]

variable [Group K] [TopologicalSpace K] [Fintype J]
variable {C p} {R : Rotor K p J} {χ : Chime K d}

theorem Sound.rotor_lesser (h : C.Sound χ R.U) {q : LieQuotient K}
    (hr : R.Lesser q) (b : C.B) :
    (C.rotor p b).Lesser q := by
  intro g k eq
  rw [rotor_U, rotor_U, h.W_eq, h.W_eq, hr g k eq]

variable [DecidableEq J]

theorem Sound.W_mul (h : C.Sound χ R.U) (hr : R.Sound) (b : C.B) (g k : K) :
    C.W b (g*k) = C.W b g * C.W b k := by
  rw [h.W_eq, hr.U_mul, Matrix.mul_assoc, Matrix.mul_assoc, h.intertwine,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.W_eq]

theorem Sound.rotor_sound (h : C.Sound χ R.U) (hr : R.Sound) (b : C.B) :
    (C.rotor p b).Sound where
  X_continuous := by
    have hh : Continuous (C.W b) := by
      simp_rw [funext (h.W_eq b)]
      exact (continuous_const.matrix_mul hr.U_continuous).matrix_mul continuous_const
    exact continuous_scale.sqrt.smul (hh.comp continuous_snd)
  X_one := by simp [rotor, h.W_one]
  X_mul a b := by
    simp only [rotor, scale_mul, Prod.snd_mul, h.W_mul hr, Real.sqrt_mul (scale_pos _).le,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm]
  X_time z := by
    rw [rotor_U]
    simp [rotor, scale, ← Real.exp_half, div_eq_mul_inv, mul_comm]
  P_continuous := continuous_const
  P_one := rfl
  P_mul _ _ := (Matrix.one_mul _).symm

theorem Sound.rotor_intertwine (h : C.Sound χ R.U) (hr : R.Sound)
    (rate : R.rate = 1/2) (b : C.B) (z : TimeGroup K) :
    R.X z * C.ins b = C.ins b * (C.rotor p b).X z := by
  rw [hr.X_time, (h.rotor_sound hr b).X_time, rotor_U,
    Matrix.smul_mul, Matrix.mul_smul, h.intertwine, rate]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Choir
