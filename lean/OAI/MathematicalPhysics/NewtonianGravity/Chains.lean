module

public import OAI.MathematicalPhysics.NewtonianGravity.CompDiff

/-!
# Near-identity chains

We consider compositions where every step differs from the identity by a small $C^k$
perturbation, with small total error budget. The displacement is exactly a sum of step
displacements composed with earlier prefixes. This lets us bootstrap estimates on the
prefixes, and also yields a sum approximation with quadratic error by the composition
difference estimate.
-/

public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.NewtonianGravity

/-- Composition of the first n maps in a sequence (indices starting at zero). -/
@[expose] def chain {X : Type*} (f : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | n+1 => fun x => f n (chain f n x)

section
variable {X : Type*}

theorem chain_zero (f : ℕ → X → X) (x : X) : chain f 0 x = x := rfl

theorem chain_succ (f : ℕ → X → X) (n : ℕ) (x : X) :
    chain f (n+1) x = f n (chain f n x) := rfl

theorem chain_add (f : ℕ → X → X) (m n : ℕ) (x : X) :
    chain f (m+n) x = chain (fun i => f (m+i)) n (chain f m x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, chain_succ, chain_succ, ih]

theorem chain_congr {f g : ℕ → X → X} {n : ℕ} (h : ∀ i < n, f i = g i) :
    chain f n = chain g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [chain_succ, chain_succ, h n (Nat.lt_succ_self n),
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

open Finset in
theorem chain_sub_eq_sum [AddCommGroup X] (f : ℕ → X → X) (n : ℕ) (x : X) :
    chain f n x - x = ∑ i ∈ range n, (f i (chain f i x) - chain f i x) :=
  (sum_range_sub (fun i => chain f i x) n).symm

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- A dimensional constant (here only dependent on derivative order). -/
@[expose] def chainCoeff (k : ℕ) : ℝ := (lipCoeff k 2) ^ 2

private theorem one_le_lip : 1 ≤ lipCoeff k 2 :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (Nat.one_le_cast.mpr k.factorial_pos))
    (one_le_pow₀ (le_max_left ..))

private theorem lip_chain : lipCoeff k 2 ≤ chainCoeff k := by
  rw [chainCoeff, sq]
  exact le_mul_of_one_le_left (lipCoeff_pos ..).le one_le_lip

theorem one_le_chainCoeff (k : ℕ) : 1 ≤ chainCoeff k :=
  one_le_lip.trans lip_chain

section Exact

variable {n : ℕ} {x : E} {R r : ℝ} {f g : ℕ → E → E} {ε σ δ : ℕ → ℝ}

/-! ### Displacement bound -/

private theorem disp_comp {p q : E → E} {M : ℝ} (hr : 0 < r)
    (hq : CScaled k r q (p x) M)
    (hp : CScaled k r (fun z => p z - p x) x (2*r)) :
    CScaled k r (fun z => q (p z)) x (lipCoeff k 2 * M) := by
  refine (hq.comp_factor hp hr).mono ?_
  rw [mul_right_comm _ M]
  refine mul_le_mul_of_nonneg_right ?_ hq.nonneg
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)))
    (pow_nonneg (zero_le_one.trans (le_max_left ..)) _)

private theorem centered {p : E → E} {M : ℝ} (hr : 0 < r)
    (hp : CScaled k r (fun z => p z - z) x M) (hm : M ≤ r) :
    CScaled k r (fun z => p z - p x) x (2*r) := by
  simpa only [sub_sub_sub_comm (p _) _ (p x) _, sub_add_cancel, two_mul, abs_of_pos hr]
    using (hp.mono hm).sub_center.add CScaled.sub_id

open Finset in
theorem sum_range_le_of_prefix {m : ℕ} (hm : m ≤ n) (hp : ∀ i < n, 0 ≤ ε i) :
    ∑ i ∈ range m, ε i ≤ ∑ i ∈ range n, ε i :=
  sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i hi _ => hp i (mem_range.mp hi))

open Finset in
private theorem prefix_est (hR : 0 ≤ R) (hr : 0 < r)
    (hf : ∀ i < n, ∀ y ∈ closedBall x R, CScaled k r (fun z => f i z - z) y (ε i))
    (h : ∑ i ∈ range n, ε i ≤ R / 2)
    (h' : chainCoeff k * ∑ i ∈ range n, ε i ≤ r)
    {y : E} (hy : y ∈ closedBall x (R/2)) {m : ℕ} (hm : m ≤ n) :
    CScaled k r (fun z => chain f m z - z) y (lipCoeff k 2 * ∑ i ∈ range n, ε i) ∧
    chain f m y ∈ closedBall x R ∧
    CScaled k r (fun z => chain f m z - chain f m y) y (2*r) := by
  have hp i hi := (hf i hi x (mem_closedBall_self hR)).nonneg
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have pre (i) (hi : i ∈ range m) :=
      ih i (mem_range.mp hi) ((mem_range.mp hi).le.trans hm)
    have hb (i) (hi : i ∈ range m) :=
      hf i ((mem_range.mp hi).trans_le hm) _ (pre i hi).2.1
    have hs := sum_range_le_of_prefix hm hp
    have hc : CScaled k r (fun z => chain f m z - z) y (lipCoeff k 2 * ∑ i ∈ range n, ε i) := by
      simp only [chain_sub_eq_sum (n := m)]
      refine CScaled.mono ?_ (mul_le_mul_of_nonneg_left hs (lipCoeff_pos ..).le)
      rw [mul_sum]
      exact CScaled.sum fun i hi => disp_comp hr (hb i hi) (pre i hi).2.2
    refine ⟨hc, ?_, centered hr hc ((mul_le_mul_of_nonneg_right lip_chain
      (sum_nonneg fun i hi => hp i (mem_range.mp hi))).trans h')⟩
    have hd : dist (chain f m y) y ≤ R / 2 := by
      rw [dist_eq_norm, chain_sub_eq_sum]
      exact (norm_sum_le_of_le _ fun i hi => (hb i hi).norm_le).trans (hs.trans h)
    exact (dist_triangle _ y _).trans ((add_le_add hd (mem_closedBall.mp hy)).trans
      (add_halves R).le)

/-- Estimate for the displacement. -/
theorem CScaled.chain_sub_id (hR : 0 ≤ R) (hr : 0 < r)
    (hf : ∀ i < n, ∀ y ∈ closedBall x R, CScaled k r (fun z => f i z - z) y (ε i))
    (h : ∑ i ∈ Finset.range n, ε i ≤ R / 2)
    (h' : chainCoeff k * ∑ i ∈ Finset.range n, ε i ≤ r) :
    ∀ y ∈ closedBall x (R / 2), CScaled k r (fun z => chain f n z - z) y
      (chainCoeff k * ∑ i ∈ Finset.range n, ε i) := by
  intro y hy
  exact (prefix_est hR hr hf h h' hy le_rfl).1.mono (mul_le_mul_of_nonneg_right lip_chain
    (Finset.sum_nonneg fun i hi => (hf i (Finset.mem_range.mp hi) x
      (mem_closedBall_self hR)).nonneg))

/-! ### Approximation by sums -/

/-- Approximation by a sum of signals, requiring one more derivative on the signals only. -/
theorem CScaled.chain_sub_signal [CompleteSpace E] (hR : 0 ≤ R) (hr : 0 < r)
    (hf : ∀ i < n, ∀ y ∈ closedBall x R, CScaled k r (fun z => f i z - z) y (ε i))
    (hg : ∀ i < n, ∀ y ∈ closedBall x R, CScaled (k+1) r (g i) y (σ i))
    (he : ∀ i < n, ∀ y ∈ closedBall x R, CScaled k r (fun z => f i z - z - g i z) y (δ i))
    (h : ∑ i ∈ Finset.range n, ε i ≤ R / 2)
    (h' : chainCoeff k * ∑ i ∈ Finset.range n, ε i ≤ r) :
    ∀ y ∈ closedBall x (R / 2),
      CScaled k r (fun z => chain f n z - z - ∑ i ∈ Finset.range n, g i z) y
        (chainCoeff k * ((∑ i ∈ Finset.range n, δ i) +
          (∑ i ∈ Finset.range n, ε i) * (∑ i ∈ Finset.range n, σ i) / r)) := by
  intro y hy
  let T := ∑ i ∈ Finset.range n, ε i
  have hid : CScaled k r (fun z => z - y) y (2*r) :=
    CScaled.sub_id.mono (by rw [abs_of_pos hr, two_mul]; exact le_add_of_nonneg_right hr.le)
  simp only [chain_sub_eq_sum (n := n), ← Finset.sum_sub_distrib]
  rw [mul_div_right_comm T _ r, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine CScaled.sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  obtain ⟨hc, hb, hp⟩ := prefix_est hR hr hf h h' hy hi'.le
  have hd := he i hi' _ hb
  -- Error in the signal composed with this prefix.
  have h₁ := (disp_comp hr hd hp).mono (mul_le_mul_of_nonneg_right lip_chain hd.nonneg)
  -- Difference due to evaluating the signal on the moving input.
  have hy' := closedBall_subset_closedBall (half_le_self hR) hy
  have h₂ : CScaled k r (fun z => g i (chain f i z) - g i z) y
      (lipCoeff k 2 * σ i * ((lipCoeff k 2 * T) / r)) :=
    CScaled.comp_sub (a := chain f i) (b := fun z => z) hr hr
      (fun z hz => hg i hi' z ((convex_closedBall ..).segment_subset hb hy' hz))
      hp hid hc
  rw [mul_div_assoc, mul_right_comm, ← mul_assoc, ← sq] at h₂
  simpa only [sub_add_sub_cancel, mul_add, chainCoeff, mul_assoc] using h₁.add h₂

/-- Sum-of-displacements approximation. -/
theorem CScaled.chain_sub_sum [CompleteSpace E] (hR : 0 ≤ R) (hr : 0 < r)
    (hf : ∀ i < n, ∀ y ∈ closedBall x R, CScaled (k+1) r (fun z => f i z - z) y (ε i))
    (h : ∑ i ∈ Finset.range n, ε i ≤ R / 2)
    (h' : chainCoeff k * ∑ i ∈ Finset.range n, ε i ≤ r) :
    ∀ y ∈ closedBall x (R / 2),
      CScaled k r (fun z => chain f n z - z - ∑ i ∈ Finset.range n, (f i z - z)) y
        (chainCoeff k * (∑ i ∈ Finset.range n, ε i) ^ 2 / r) := by
  simpa only [Finset.sum_const_zero, zero_add, sq, mul_div_assoc] using
    CScaled.chain_sub_signal (δ := fun _ => 0) (g := fun i z => f i z - z) hR hr
      (fun i hi y hy => (hf i hi y hy).of_le (Nat.le_succ k)) hf
      (fun i _ _ _ => by simp only [sub_self]; exact CScaled.zero) h h'

/-- Estimate for the displacement. -/
theorem CBound.chain_sub_id (hR : 0 ≤ R)
    (hf : ∀ i < n, ∀ y ∈ closedBall x R, CBound k (fun z => f i z - z) y (ε i))
    (h : ∑ i ∈ Finset.range n, ε i ≤ R / 2)
    (h' : chainCoeff k * ∑ i ∈ Finset.range n, ε i ≤ 1) :
    ∀ y ∈ closedBall x (R / 2), CBound k (fun z => chain f n z - z) y
      (chainCoeff k * ∑ i ∈ Finset.range n, ε i) :=
  fun y hy => cScaled_one.mp (CScaled.chain_sub_id hR one_pos
    (fun i hi y hy => cScaled_one.mpr (hf i hi y hy)) h h' y hy)

/-- Sum-of-displacements approximation. -/
theorem CBound.chain_sub_sum [CompleteSpace E] (hR : 0 ≤ R)
    (hf : ∀ i < n, ∀ y ∈ closedBall x R, CBound (k+1) (fun z => f i z - z) y (ε i))
    (h : ∑ i ∈ Finset.range n, ε i ≤ R / 2)
    (h' : chainCoeff k * ∑ i ∈ Finset.range n, ε i ≤ 1) :
    ∀ y ∈ closedBall x (R / 2),
      CBound k (fun z => chain f n z - z - ∑ i ∈ Finset.range n, (f i z - z)) y
        (chainCoeff k * (∑ i ∈ Finset.range n, ε i) ^ 2) := by
  simpa only [div_one, cScaled_one] using CScaled.chain_sub_sum (f := f) hR one_pos
    (fun i hi y hy => cScaled_one.mpr (hf i hi y hy)) h h'

/-- Approximation by a sum of signals, requiring one more derivative on the signals only. -/
theorem CBound.chain_sub_signal [CompleteSpace E] (hR : 0 ≤ R)
    (hf : ∀ i < n, ∀ y ∈ closedBall x R, CBound k (fun z => f i z - z) y (ε i))
    (hg : ∀ i < n, ∀ y ∈ closedBall x R, CBound (k+1) (g i) y (σ i))
    (he : ∀ i < n, ∀ y ∈ closedBall x R, CBound k (fun z => f i z - z - g i z) y (δ i))
    (h : ∑ i ∈ Finset.range n, ε i ≤ R / 2)
    (h' : chainCoeff k * ∑ i ∈ Finset.range n, ε i ≤ 1) :
    ∀ y ∈ closedBall x (R / 2),
      CBound k (fun z => chain f n z - z - ∑ i ∈ Finset.range n, g i z) y
        (chainCoeff k * ((∑ i ∈ Finset.range n, δ i) +
          (∑ i ∈ Finset.range n, ε i) * (∑ i ∈ Finset.range n, σ i))) := by
  simpa only [div_one, cScaled_one] using CScaled.chain_sub_signal (f := f) (g := g) hR one_pos
    (fun i hi y hy => cScaled_one.mpr (hf i hi y hy))
    (fun i hi y hy => cScaled_one.mpr (hg i hi y hy))
    (fun i hi y hy => cScaled_one.mpr (he i hi y hy)) h h'

end Exact

/-! ### Asymptotics -/

open Asymptotics

variable {ι : Type*} {l : Filter ι} {x : ι → E} {r : ι → ℝ} {f : ι → ℕ → E → E}
  {n : ι → ℕ} {ε : ι → ℕ → ℝ}

open Finset in
private theorem chain_setup (K : ℝ)
    (hf : CEst k (wide l (fun i => Iio (n i)))
      (fun z => x z.1) (fun z => r z.1)
      (fun z y => f z.1 z.2 y - y) (fun z => ε z.1 z.2))
    (h : (fun i => ∑ j ∈ range (n i), |ε i j|) =o[l] r) :
    ∃ C > 0, ∀ᶠ z in near l x r,
      let i := z.1
      let b j := C * |ε i j|
      ∃ R ≥ 0, (∀ j < n i, ∀ y ∈ closedBall (x i) R,
        CScaled k (r i) (fun u => f i j u - u) y (b j)) ∧
        ∑ j ∈ range (n i), b j ≤ R / 2 ∧
        K * ∑ j ∈ range (n i), b j ≤ r i ∧
        z.2 ∈ closedBall (x i) (R / 2) := by
  obtain ⟨d, hd, C, hC, he⟩ := hf.bound_ball
  refine ⟨C, hC, ?_⟩
  have hn := (h.const_mul_left C).comp_tendsto (tendsto_fst_near (x := x) (r := r))
  have hp := half_pos (half_pos hd)
  filter_upwards [tendsto_fst_near.eventually (eventually_wide.mp he), near_pos,
    lt_of_littleO hn near_pos hp, lt_of_littleO (hn.const_mul_left K) near_pos one_pos,
    near_ball hp] with z he hr h₁ h₂ hz
  dsimp only
  refine ⟨_, (mul_pos (half_pos hd) hr).le, fun j hj y hy => he j hj y
    (closedBall_subset_ball (mul_lt_mul_of_pos_right (half_lt_self hd) hr) hy), ?_⟩
  rw [← mul_sum, mul_div_right_comm]
  rw [one_mul] at h₂
  exact ⟨(le_abs_self _).trans h₁.le, (le_abs_self _).trans h₂.le, ball_subset_closedBall hz⟩

theorem CEst.chain_sub_id (hr : ∀ᶠ i in l, 0 < r i)
    (hf : CEst k (wide l (fun i => Iio (n i)))
      (fun z => x z.1) (fun z => r z.1)
      (fun z y => f z.1 z.2 y - y) (fun z => ε z.1 z.2))
    (h : (fun i => ∑ j ∈ Finset.range (n i), |ε i j|) =o[l] r) :
    CEst k l x r (fun i y => chain (f i) (n i) y - y)
      (fun i => ∑ j ∈ Finset.range (n i), |ε i j|) := by
  obtain ⟨C, hC, hb⟩ := chain_setup (chainCoeff k) hf h
  refine ⟨hr, chainCoeff k * C, mul_pos (one_pos.trans_le (one_le_chainCoeff _)) hC, ?_⟩
  filter_upwards [near_pos, hb] with z hr hb
  obtain ⟨R, hR, hf, h₁, h₂, hz⟩ := hb
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), mul_assoc, Finset.mul_sum]
  exact CScaled.chain_sub_id hR hr hf h₁ h₂ _ hz

theorem CEst.chain_sub_sum [CompleteSpace E] (hr : ∀ᶠ i in l, 0 < r i)
    (hf : CEst (k+1) (wide l (fun i => Iio (n i)))
      (fun z => x z.1) (fun z => r z.1)
      (fun z y => f z.1 z.2 y - y) (fun z => ε z.1 z.2))
    (h : (fun i => ∑ j ∈ Finset.range (n i), |ε i j|) =o[l] r) :
    CEst k l x r (fun i y => chain (f i) (n i) y - y - ∑ j ∈ Finset.range (n i), (f i j y - y))
      (fun i => (∑ j ∈ Finset.range (n i), |ε i j|) ^ 2 / r i) := by
  obtain ⟨C, hC, hb⟩ := chain_setup (chainCoeff k) hf h
  refine ⟨hr, chainCoeff k * C ^ 2, mul_pos (one_pos.trans_le (one_le_chainCoeff _))
    (pow_pos hC _), ?_⟩
  filter_upwards [near_pos, hb] with z hr hb
  obtain ⟨R, hR, hf, h₁, h₂, hz⟩ := hb
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hr.le), ← mul_div_assoc, mul_assoc,
    ← mul_pow, Finset.mul_sum]
  exact CScaled.chain_sub_sum hR hr hf h₁ h₂ _ hz

end OAI.MathematicalPhysics.NewtonianGravity
