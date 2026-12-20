module

public import OAI.NumberTheory.BSD.C12.Division.Slot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C12.Division

open C11 Filter
open scoped Quaternion Topology

abbrev u := hyperfilter ℕ

lemma u_le : (u : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact hyperfilter_le_cofinite

/-- At stage n we simulate division at this level. -/
def N (n : ℕ) := n.factorial

lemma N_pos (n : ℕ) : 0 < N n := n.factorial_pos

lemma N_pos' (n : ℕ) : 0 < (N n : ℝ) := Nat.cast_pos.mpr (N_pos n)

lemma eventually_dvd_N {k : ℕ} (hk : 0 < k) : ∀ᶠ n in u, k ∣ N n :=
  u_le ((eventually_ge_atTop k).mono fun _ h => Nat.dvd_factorial hk h)

def step (n : ℕ) (k : ℤ) : ℤ := k * (N n : ℤ)^2

def eps (n : ℕ) : ℝ := 1 / (n+1 : ℝ)

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

lemma tendsto_eps : Tendsto eps u (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left u_le

/-- Corresponding ordinary axis. -/
def plain (i : Axis) : Axis := { i with div := false }

@[simp] lemma plain_color (i : Axis) : (plain i).color = i.color := rfl
@[simp] lemma plain_div (i : Axis) : (plain i).div = false := rfl

lemma plain_ne {i j : Axis} (h : i.div = j.div) (hne : i ≠ j) : plain i ≠ plain j :=
  fun e => hne (Axis.ext (let c := congrArg Axis.color e; c) h
    (let t := congrArg Axis.tag e; t))

variable {a : ℕ} {G : PhaseGroup}

namespace Slot

@[fun_prop] lemma continuous_q {d} (p : Slot a d) : Continuous (p.q (G := G)) := by
  unfold q; fun_prop

@[fun_prop] lemma continuous_vec {d} (p : Slot a d) (v : Fin (4*a) → Multi a) :
    Continuous (p.vec (G := G) v) := by unfold vec; fun_prop

variable (p : Slot a true)

@[implicit_reducible] def row (n : ℕ) : Slot a false :=
  ⟨plain p.i, rfl, p.ci, p.f, p.j, (N n : ℝ)⁻¹ * p.r,
    mul_ne_zero (inv_ne_zero (N_pos' n).ne') p.hr⟩

lemma q_row (n : ℕ) (z : Z G) :
    (p.row n).q z = (N n : ℝ)⁻¹ • p.q z :=
  (smul_smul _ _ _).symm

lemma vec_row (v : Fin (4*a) → Multi a) (n : ℕ) (z : Z G) :
    (p.row n).vec v z = (N n : ℝ)⁻¹ • p.vec v z := by
  rw [vec, q_row, Multi.rsmul_smul]
  rfl

end Slot

variable (p : Slot a true) (v : Fin (4*a) → Multi a) (k : ℤ)

lemma center_row (n : ℕ) (z : Z G) :
    (step n k : ℝ) * ‖(p.row n).vec v z‖^2 = k * ‖p.vec v z‖^2 := by
  have h := N_pos' n
  rw [Slot.vec_row, norm_smul, Real.norm_of_nonneg (by positivity), step]
  push_cast
  field_simp

lemma radius_row (n : ℕ) (z : Z G) :
    eps n * |(step n k : ℝ)| * ‖(p.row n).q z‖^2 =
      eps n * |(k : ℝ)| * ‖p.q z‖^2 := by
  have h := N_pos' n
  rw [Slot.q_row, norm_smul, Real.norm_of_nonneg (by positivity), step]
  push_cast
  rw [abs_mul, abs_of_nonneg (sq_nonneg (N n : ℝ))]
  field_simp

variable {z : ℕ → Z G} {z₀ : Z G}

lemma tendsto_center (hz : Tendsto z u (𝓝 z₀)) :
    Tendsto (fun n => (step n k : ℝ) * ‖(p.row n).vec v (z n)‖^2)
      u (𝓝 (k * ‖p.vec v z₀‖^2)) := by
  simp_rw [center_row]
  exact tendsto_const_nhds.mul ((((p.continuous_vec v).tendsto z₀).comp hz).norm.pow _)

lemma tendsto_radius (hz : Tendsto z u (𝓝 z₀)) :
    Tendsto (fun n => eps n * |(step n k : ℝ)| * ‖(p.row n).q (z n)‖^2) u (𝓝 0) := by
  simp_rw [radius_row]
  simpa only [zero_mul, Function.comp_apply] using
    (tendsto_eps.mul_const |(k : ℝ)|).mul (((p.continuous_q.tendsto z₀).comp hz).norm.pow 2)

variable (p' : Slot a true)

private lemma mixed_bound (n : ℕ) (z z' : Z G) (d : ℝ)
    (h : |d - ‖(p.row n).vec v z + (p'.row n).vec v z'‖^2| ≤
      eps n * (‖(p.row n).q z‖ + ‖(p'.row n).q z'‖)^2) :
    |(N n : ℝ)^2 * d - ‖p.vec v z + p'.vec v z'‖^2| ≤
      eps n * (‖p.q z‖ + ‖p'.q z'‖)^2 := by
  have hn := N_pos' n
  rw [Slot.vec_row, Slot.vec_row, ← smul_add, norm_smul, Slot.q_row, Slot.q_row,
    norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_add] at h
  have b := mul_le_mul_of_nonneg_left h (sq_nonneg (N n : ℝ))
  refine le_trans (le_of_eq ?_) (le_trans b (le_of_eq ?_))
  · conv_rhs => lhs; rw [← abs_of_nonneg (sq_nonneg (N n : ℝ))]
    rw [← abs_mul]
    exact congrArg abs (by field_simp)
  · field_simp

lemma tendsto_mixed {z' : ℕ → Z G} {z₁ : Z G} {d : ℕ → ℝ}
    (hz : Tendsto z u (𝓝 z₀)) (hz' : Tendsto z' u (𝓝 z₁))
    (h : ∀ n,
      |d n - ‖(p.row n).vec v (z n) + (p'.row n).vec v (z' n)‖^2| ≤
        eps n * (‖(p.row n).q (z n)‖ + ‖(p'.row n).q (z' n)‖)^2) :
    Tendsto (fun n => (N n : ℝ)^2 * d n) u (𝓝 (‖p.vec v z₀ + p'.vec v z₁‖^2)) := by
  have he : Tendsto (fun n => (N n : ℝ)^2 * d n - ‖p.vec v (z n) + p'.vec v (z' n)‖^2)
      u (𝓝 0) := by
    refine squeeze_zero_norm (fun n => mixed_bound p v p' n _ _ _ (h n)) ?_
    simpa only [Function.comp_apply, zero_mul] using tendsto_eps.mul
      ((((p.continuous_q.tendsto z₀).comp hz).norm.add
        ((p'.continuous_q.tendsto z₁).comp hz').norm).pow 2)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using he.add
    (((((p.continuous_vec v).tendsto z₀).comp hz).add
      (((p'.continuous_vec v).tendsto z₁).comp hz')).norm.pow 2)

end OAI.NumberTheory.BSD.C12.Division
