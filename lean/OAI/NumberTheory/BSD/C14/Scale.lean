module

public import OAI.NumberTheory.ShaFiniteness.Base

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Param
open Filter

variable (u : ShaFiniteness.Param)

@[money_unfold] def T : ℝ := u.X ^ 30
@[money_unfold] def alpha : ℝ := 2 * u.T * u.X

/-- Marker width $A$. -/
def wid : ℕ := ShaFiniteness.Param.pow2Aux ((100 * C) * u.t)

theorem wid_dyadic : u.wid = 2 ^ ((100 * C) * u.t) := (pow2Aux _).2

@[money_add wid] theorem wid_real :
    (u.wid : ℝ) = u.X ^ ((100 * C) : ℕ) := by
  rw [wid_dyadic, X, r_eq, Nat.mul_comm _ u.t, pow_mul, Nat.cast_pow]

theorem wid_pos : 0 < u.wid := by rw [wid_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.wid := ⟨u.wid_pos.ne'⟩


theorem T_pos : 0 < u.T := pow_pos u.X_pos _

theorem alpha_pos : 0 < u.alpha := mul_pos (mul_pos (by norm_num) u.T_pos) u.X_pos

theorem tendsto_T : Tendsto T large atTop :=
  (tendsto_pow_atTop (by decide : 30 ≠ 0)).comp tendsto_X

instance : NeBot large := by
  have hv : ∀ n, Real.exp 1e100 ≤ ((n + ⌈Real.exp 1e100⌉₊ : ℕ) : ℝ) :=
    fun n => le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Nat.le_add_left ..))
  let f (n : ℕ) : ShaFiniteness.Param := ⟨_, hv n⟩
  have h : Tendsto f atTop large := by
    apply tendsto_comap_iff.mpr
    exact tendsto_atTop_mono (f := id) (fun n => Nat.le_add_right ..) tendsto_id
  exact h.neBot

end OAI.NumberTheory.ShaFiniteness.Param
