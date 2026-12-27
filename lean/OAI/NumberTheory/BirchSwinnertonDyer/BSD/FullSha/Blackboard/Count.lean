module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.StageBasic

/-!
# Dimension losses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

namespace Blackboard
open Filter

def layers (r : ℝ) (n : ℕ) : ℕ :=
  ⌊(n+1 : ℝ) * r⌋₊ + 1

lemma layers_pos (r : ℝ) (n : ℕ) : 0 < layers r n :=
  Nat.succ_pos _

lemma layers_lower (r : ℝ) (n : ℕ) : (n+1 : ℝ) * r < layers r n := by
  simpa [layers] using Nat.lt_floor_add_one ((n+1 : ℝ)*r)

lemma layers_upper {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (layers r n : ℝ) ≤ (n+1 : ℝ) * r + 1 := by
  simpa [layers] using Nat.floor_le (show 0 ≤ (n+1 : ℝ)*r by positivity)

lemma tendsto_layers {r : ℝ} (hr : 0 < r) : Tendsto (layers r) atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine tendsto_atTop_mono (fun n => (layers_lower r n).le) ?_
  exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hr


lemma eventually_n_mul {r : ℝ} (hr : 0 < r) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B ≤ (n+1 : ℝ) * r :=
  ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hr).eventually
    (eventually_ge_atTop B)

lemma eventually_layers_upper {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, (layers r n : ℝ) ≤ 2*(n+1 : ℝ) * r := by
  filter_upwards [eventually_n_mul hr 1] with n hn
  linarith [layers_upper hr.le n]

lemma layers_linear {r : ℝ} (hr : 0 ≤ r) :
    ∃ C, ∀ n, layers r n ≤ C * (n+1) := by
  obtain ⟨C,hC⟩ := exists_nat_gt (r + 1)
  refine ⟨C,fun n => ?_⟩
  have : (layers r n : ℝ) ≤ (C:ℝ) * (n+1 : ℝ) := by
    nlinarith [layers_upper hr n, show (0:ℝ) ≤ n by positivity]
  exact_mod_cast this

private def size (g n : ℕ) : ℕ := (g + n - 1).choose g

private lemma rise (g : ℕ) {n : ℕ} (hn : 0 < n) :
    n.ascFactorial g = g.factorial * size g n := by
  cases n
  · omega
  · rw [Nat.ascFactorial_eq_factorial_mul_choose, size]
    congr 2
    omega

private lemma compare_size {u v : ℝ} {x y : ℕ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hx : 0 < x) (hy : 0 < y) (h : u*x ≤ v*y) (g : ℕ) :
    u^g * size g x ≤ v^g * size g y := by
  rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < g.factorial by exact_mod_cast g.factorial_pos),
    mul_left_comm, mul_left_comm (_:ℝ) (v^g), ← Nat.cast_mul, ← Nat.cast_mul,
    ← rise _ hx, ← rise _ hy]
  have hv := hu.trans huv
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ,
      Nat.cast_mul,Nat.cast_mul,pow_succ',pow_succ',
      mul_mul_mul_comm, mul_mul_mul_comm v]
    refine mul_le_mul ?_ ih (by positivity) (by positivity)
    rw [Nat.cast_add,Nat.cast_add,mul_add,mul_add]
    exact add_le_add h (by gcongr)

private lemma pow_bound {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (g : ℕ) :
    (1+a)^g ≤ 1 + (2^g-1)*a := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [pow_succ, pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by linarith)).trans ?_
    have hn : 0 ≤ ((2:ℝ)^g - 1)*a :=
      mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) ha
    linarith [mul_le_of_le_one_right hn hu]

private lemma far_size (g d N m c j : ℕ) (hd : 0 < d) (hj : 0 < j)
    {δ : ℝ} (hn : 0 ≤ δ) (hδ : δ ≤ 1)
    (h : N + m + c + (1:ℝ) ≤ (1+δ) * (d:ℝ)^2 * j) :
    ((N+m+c+g).choose g : ℝ) ≤
      (1 + 2^g * δ) * (d:ℝ)^(2*g) * size g j := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h' : (1:ℝ) ≤ (1+δ) * (d:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hd')
  have hh := compare_size zero_le_one h' (Nat.succ_pos (N+m+c)) hj (by
    simpa using h) g
  rw [one_pow,one_mul,size,show g+(N+m+c+1)-1=N+m+c+g by omega,
    mul_pow, ← pow_mul] at hh
  refine hh.trans ?_
  have hu : (1+δ)^g ≤ 1 + 2^g * δ := by linarith [pow_bound hn hδ g]
  gcongr

/-- Far-cell dimension loss. `r` is the number of pins, `d` the stride,
`J` and `M` the jet and multiplier rates, `k₀` the padding,
`c` the Hilbert bound offset. `l` is the probe length. -/
lemma eventually_far_loss (g d r k₀ c : ℕ) (hd : 0 < d)
    {J M : ℝ} (hJ : 0 < J) (hM : 0 < M)
    (hr : 4 * M / ((d:ℝ)^2 * J) ≤ 1)
    {ε : ℝ} (hε : 2^g * (4 * M / ((d:ℝ)^2 * J)) ≤ ε) :
    ∀ᶠ n : ℕ in atTop,
      let j := layers J n
      let m := layers M n
      let N := d^2 * (j+k₀)
      ∀ a l rk : ℕ, a = r * d^(2*g) * (g+j-1).choose g →
        rk + l*a ≤ l*r*(N+m+c+g).choose g →
        (rk:ℝ) ≤ ε * (l:ℝ) * a := by
  let δ := 4 * M / ((d:ℝ)^2 * J)
  have hn : 0 ≤ δ := by unfold δ; positivity
  have he : δ * ((d:ℝ)^2 * J) = 4 * M := div_mul_cancel₀ _ (by positivity)
  filter_upwards [eventually_n_mul hM ((d:ℝ)^2*k₀+c+1), eventually_layers_upper hM]
    with n hm hm'
  intro j m N a l rk ha hk
  have hs : N + m + c + (1:ℝ) ≤ (1+δ) * (d:ℝ)^2 * j := by
    have hl : (n+1:ℝ) * (4*M) ≤ δ * d^2 * j := by
      rw [← he]
      convert! mul_le_mul_of_nonneg_left (layers_lower J n).le (show (0:ℝ) ≤ δ * d^2 by positivity)
        using 1
      ring
    dsimp only [N,j,m] at *
    push_cast
    linarith
  have hs' := far_size g d N m c j hd (layers_pos _ _) hn hr hs
  have hh := calc
    (rk:ℝ) + (l:ℝ)*a ≤ (l:ℝ)*r*((N+m+c+g).choose g) := by exact_mod_cast hk
    _ ≤ (l:ℝ)*r*((1+ε)*(d:ℝ)^(2*g)*size g j) := by
      refine mul_le_mul_of_nonneg_left (hs'.trans ?_) (by positivity)
      gcongr
    _ = ε*l*a + l*a := by rw [ha,size]; push_cast; ring
  exact le_of_add_le_add_right hh

lemma layers_gt {J : ℝ} (hJ : 1 ≤ J) (n : ℕ) : n+1 < layers J n := by
  exact_mod_cast lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) hJ)
    (layers_lower J n)

/-- Discarded rows for coarse skipping. -/
lemma skip_loss (g sites : ℕ) {J ε : ℝ} (hJ : 1 ≤ J) (hε : g / J ≤ ε)
    (n : ℕ) :
    let j := layers J n
    ∀ a rk : ℕ, a = sites * (g+j-1).choose g →
      rk + sites * (g + (j-(n+1)) - 1).choose g ≤ a →
      (rk:ℝ) ≤ ε * a := by
  intro j a rk ha hk
  have hJ' : 0 < J := lt_of_lt_of_le zero_lt_one hJ
  have hj := layers_gt hJ n
  have h₁ : 0 ≤ (1 - 1/J) :=
    sub_nonneg.mpr ((div_le_iff₀ hJ').mpr (by simpa))
  have h₂ : (1 - 1/J)*j ≤ ((j-(n+1):ℕ):ℝ) := by
    rw [Nat.cast_sub hj.le, Nat.cast_add,Nat.cast_one, sub_mul,one_mul,
      one_div,sub_le_sub_iff_left, le_inv_mul_iff₀ hJ', mul_comm]
    exact (layers_lower J n).le
  have h₃ := compare_size h₁ (sub_le_self _ (by positivity)) (layers_pos J n)
    (Nat.sub_pos_of_lt hj) (by simpa using h₂) g
  rw [one_pow,one_mul] at h₃
  have h₄ : 1 - ε ≤ (1-1/J)^g := by
    have := one_add_mul_le_pow (show -2 ≤ -(1/J) by linarith) g
    rw [← sub_eq_add_neg] at this
    refine (sub_le_sub_left hε 1).trans (le_trans ?_ this)
    exact le_of_eq (by ring)
  have hs : (1-ε) * a ≤ (sites:ℝ) * size g (j-(n+1)) := by
    rw [ha, Nat.cast_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg _)).trans h₃)
      (Nat.cast_nonneg _)
  have hs' : (rk:ℝ) + (sites:ℝ) * size g (j-(n+1)) ≤ a := by exact_mod_cast hk
  linarith

lemma layer_poly (g sites : ℕ) {J : ℝ} (hJ : 0 ≤ J) :
    ∃ C, ∀ n, sites * (g + layers J n - 1).choose g ≤ C * (n+1)^g := by
  obtain ⟨L,hL⟩ := layers_linear hJ
  refine ⟨sites * (g+L)^g,fun n => ?_⟩
  rw [mul_assoc, ← mul_pow]
  apply Nat.mul_le_mul_left
  refine (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left ?_ _)
  refine (Nat.sub_le ..).trans ?_
  rw [add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (hL n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
