module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Grows.Growth

/-! # Grid sizing for thin pulses -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Mesh
open Filter Real

def count (δ n : ℝ) := ⌈n*exp (δ*n)⌉₊
lemma count_pos (δ : ℝ) {n : ℝ} (hn : 0 < n) : 0 < count δ n := by
  unfold count
  exact Nat.ceil_pos.mpr (by positivity)

def step (δ n : ℝ) := n / 100 / count δ n

def D (l n : ℝ) := exp (((l-5)/2)*n)
def R₀ (l n : ℝ) := exp (((6-l)/2)*n)

def cost (T K l δ n : ℝ) := T * D l n * (K / step δ n)
def price (T K l δ n : ℝ) := exp (2*δ*n) * cost T K l δ n

structure Sized (c T K k l δ n : ℝ) : Prop where
  length : 1 ≤ n
  size : count δ n * c ≤ exp (2*δ*n)
  pos : 0 < step δ n
  span : count δ n * step δ n = n/100
  fine : step δ n ≤ exp (-δ*n)
  small : step δ n ≤ 1
  mass : D l n ^ 2 * (T/100*n) ≤ exp ((l-4)*n)
  energy : D l n * price T K l δ n * (T/100*n) ≤ exp (k*n)
  tax : T/100*n + (R₀ l n * D l n)^2 * (T/100*n) +
    R₀ l n * price T K l δ n ≤ exp (2*n)

theorem sizes (c T K : ℝ) {k l δ : ℝ} (hle : l ≤ k) (hd : 0 < δ)
    (tiny : δ ≤ 1/100) :
    ∀ᶠ n : ℝ in atTop, Sized c T K k l δ n := by
  have cnt : Grows (fun n => (count δ n : ℝ)) δ := by
    refine Grows.mono (((Grows.arg.mul (.e δ)).add (.c 1)).cover ?_)
      (by rw [zero_add]; exact max_le le_rfl hd.le)
    filter_upwards [eventually_ge_atTop 0] with n hn
    rw [abs_of_nonneg (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have gd : Grows (D l) ((l-5)/2) := .e _
  have gr : Grows (R₀ l) ((6-l)/2) := .e _
  have inv : Grows (fun n => K / step δ n) δ := by
    refine ((cnt.scale_left (K*100)).div_arg).congr (Eventually.of_forall fun n => ?_)
    unfold step
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have gp : Grows (price T K l δ) (2*δ + ((l-5)/2 + δ)) :=
    (Grows.e _).mul ((gd.scale_left T).mul inv)
  have gv := Grows.arg.scale_left (T/100)
  have gt := (gv.add ((gr.mul gd).sq.mul gv)).add (gr.mul gp)
  filter_upwards [eventually_ge_atTop 1,
    (cnt.scale c).bound (b := 2*δ) (by linarith),
    (gd.sq.mul gv).bound (b := l-4) (by linarith),
    ((gd.mul gp).mul gv).bound (b := k) (by linarith),
    gt.bound (b := 2) (by simp only [max_lt_iff]; constructor; constructor <;> linarith; linarith)]
    with n hn sz ma en tx
  have np : 0 < n := by linarith
  have cp : 0 < (count δ n : ℝ) := Nat.cast_pos.mpr (count_pos δ np)
  have fine : step δ n ≤ exp (-δ*n) := by
    rw [neg_mul, exp_neg, ← one_div, step, div_le_div_iff₀ cp (exp_pos _), one_mul]
    exact (mul_le_mul_of_nonneg_right (show n/100 ≤ n by linarith)
      (exp_pos _).le).trans (Nat.le_ceil _)
  exact ⟨hn, sz, by unfold step; positivity, mul_div_cancel₀ _ cp.ne', fine,
    fine.trans (exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))),
    ma, en, tx⟩

end OAI.NumberTheory.Langlands.BlochKato.SR.Mesh
