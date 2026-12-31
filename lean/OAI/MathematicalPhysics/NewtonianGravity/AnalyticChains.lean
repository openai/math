module

public import OAI.MathematicalPhysics.NewtonianGravity.Analytic
public import OAI.MathematicalPhysics.NewtonianGravity.Chains
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticInverse
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Analytic chains

Small sums of displacements and a shadowing estimate via polynomial control of
all prefixes.
-/

public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {n : ℕ} {x : E} {r : ℝ} {f g : ℕ → E → E} {ε δ : ℕ → ℝ}

/-! ### Near-identity chains -/

private theorem chain_ball {M : ℝ}
    (hf : ABound (r/2) (fun y => chain f n y - y) x M)
    (h : M ≤ r/4) :
    ABound (r/2) (fun y => chain f n y - x) x (3*r/4) := by
  have h' := hf.add ABound.sub_center
  simp only [sub_add_sub_cancel] at h'
  exact h'.mono (by est [h])

theorem ABound.chain_sub_id (hr : 0 < r)
    (hf : ∀ i < n, ABound r (fun y => f i y - y) x (ε i))
    (h : ∑ i ∈ Finset.range n, ε i ≤ r / 4) :
    ABound (r / 2) (fun y => chain f n y - y) x (∑ i ∈ Finset.range n, ε i) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    simp only [chain_sub_eq_sum (n := n)]
    refine ABound.sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have h' := (sum_range_le_of_prefix hi'.le (fun j hj => (hf j hj).nonneg hr)).trans h
    have hp := ih i hi' (fun j hj => hf j (hj.trans hi')) h'
    exact (hf i hi').comp_lt (chain_ball hp h') (by est [hr])

omit [NormedSpace ℝ E] in
private theorem diff_eq (f g : ℕ → E → E) (n : ℕ) (y : E) :
    chain f n y - chain g n y =
      ∑ i ∈ Finset.range n, ((f i (chain f i y) - chain f i y) -
        (g i (chain g i y) - chain g i y)) := by
  rw [Finset.sum_sub_distrib, ← chain_sub_eq_sum, ← chain_sub_eq_sum, sub_sub_sub_cancel_right]

private theorem diff_step {f g p q : E → E} {a b D : ℝ} (hr : 0 < r)
    (hf : ABound r (fun y => f y - y) x a)
    (he : ABound r (fun y => f y - g y) x b)
    (hp : ABound (r/2) (fun y => p y - x) x (3*r/4))
    (hq : ABound (r/2) (fun y => q y - x) x (3*r/4))
    (hd : ABound (r/2) (fun y => p y - q y) x D) :
    ABound (r/2) (fun y => (f (p y) - p y) - (g (q y) - q y)) x
      (a / (r - 3*r/4) * D + b) := by
  have hs : 3*r/4 < r := by est [hr]
  have h' : ABound r (fun y => (f y - y) - (g y - y)) x b := by
    simpa only [sub_sub_sub_cancel_right] using he
  simpa only [sub_add_sub_cancel] using (hf.comp_sub hp hq hd hs).add (h'.comp_lt hq hs)

theorem ABound.chain_sub (hr : 0 < r)
    (hf : ∀ i < n, ABound r (fun y => f i y - y) x (ε i))
    (hg : ∀ i < n, ABound r (fun y => g i y - y) x (ε i))
    (he : ∀ i < n, ABound r (fun y => f i y - g i y) x (δ i))
    (h : ∑ i ∈ Finset.range n, ε i ≤ r / 16) :
    ABound (r / 2) (fun y => chain f n y - chain g n y) x
      (2 * ∑ i ∈ Finset.range n, δ i) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let D := ∑ i ∈ Finset.range n, δ i
    simp only [diff_eq f g n]
    have hD : 0 ≤ D := Finset.sum_nonneg fun i hi => (he i (Finset.mem_range.mp hi)).nonneg hr
    have hle : ∑ i ∈ Finset.range n, (ε i / (r - 3*r/4) * (2*D) + δ i) ≤ 2*D := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      change (∑ i ∈ Finset.range n, ε i) * _ * (2*D) + D ≤ 2*D
      est [h, hr, hD]
    refine ABound.mono ?_ hle
    refine ABound.sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have h' := (sum_range_le_of_prefix hi'.le (fun j hj => (hf j hj).nonneg hr)).trans h
    have h'' := h'.trans (show r / 16 ≤ r / 4 by est [hr])
    have hf' j hj := hf j (lt_trans hj hi')
    have hg' j hj := hg j (lt_trans hj hi')
    exact diff_step hr (hf i hi') (he i hi')
      (chain_ball (ABound.chain_sub_id hr hf' h'') h'')
      (chain_ball (ABound.chain_sub_id hr hg' h'') h'')
      ((ih i hi' hf' hg' (fun j hj => he j (hj.trans hi')) h').mono
        (mul_le_mul_of_nonneg_left
          (sum_range_le_of_prefix hi'.le fun j hj => (he j hj).nonneg hr) (by norm_num)))

end

section
open Asymptotics

variable {ι : Type*} {l : Filter ι} {x : ι → E} {r : ι → ℝ} {f : ι → ℕ → E → E}
  {n : ι → ℕ} {ε : ι → ℕ → ℝ}

theorem AEst.chain_sub_id (hr : ∀ᶠ i in l, 0 < r i)
    (hf : AEst (wide l (fun i => Iio (n i)))
      (fun z => x z.1) (fun z => r z.1)
      (fun z y => f z.1 z.2 y - y) (fun z => ε z.1 z.2))
    (h : (fun i => ∑ j ∈ Finset.range (n i), |ε i j|) =o[l] r) :
    AEst l x r (fun i y => chain (f i) (n i) y - y)
      (fun i => ∑ j ∈ Finset.range (n i), |ε i j|) := by
  obtain ⟨d, hd, C, _, hf⟩ := hf.bound
  refine AEst.of_bound hr (half_pos hd) (isBigO_const_mul_self C _ _) ?_
  filter_upwards [hr, eventually_wide.mp hf,
    lt_of_littleO (h.const_mul_left C) hr (show 0 < d/4 by positivity)] with i hr hf hi
  rw [← mul_div_right_comm] at hi
  rw [← mul_div_right_comm, Finset.mul_sum]
  refine ABound.chain_sub_id (mul_pos hd hr) (fun j hj => hf j hj) ?_
  rw [← Finset.mul_sum]
  exact (le_abs_self _).trans hi.le

end

/-! ### Polynomial bound on the inverse via the determinant -/

section

open Module

variable [FiniteDimensional ℝ E]

private theorem adj_exists {I : Type*} [Fintype I] [DecidableEq I] (b : Basis I ℝ E) :
    ∃ f : (E →L[ℝ] E) → E →L[ℝ] E, Continuous f ∧
      ∀ A v, f A (A v) = A.det • v := by
  let T : (E →L[ℝ] E) ≃ₗ[ℝ] Matrix I I ℝ :=
    LinearMap.toContinuousLinearMap.symm.trans (LinearMap.toMatrix b b)
  have tc : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have tc' : Continuous T.symm := T.symm.toLinearMap.continuous_of_finiteDimensional
  let f A := T.symm (T A).adjugate
  refine ⟨f, tc'.comp tc.matrix_adjugate, fun A v => ?_⟩
  have hh : (f A).comp A = A.det • ContinuousLinearMap.id ℝ E := by
    apply T.injective
    have h₁ : T ((f A).comp A) = T (f A) * T A := LinearMap.toMatrix_comp b b b _ _
    have h₂ : T (f A) = (T A).adjugate := T.apply_symm_apply _
    have h₃ : (T A).det = A.det := LinearMap.det_toMatrix b _
    have h₄ : T (ContinuousLinearMap.id ℝ E) = 1 := LinearMap.toMatrix_id b
    rw [h₁, h₂, Matrix.adjugate_mul, h₃, map_smul, h₄]
  exact congrArg (fun B : E →L[ℝ] E => B v) hh

variable (E)

/-- An adjugate estimate (using the dimension as exponent to cover also dimension zero). -/
theorem exists_det_mul_bound :
    ∃ C ≥ (1 : ℝ), ∀ R ≥ 1, ∀ A : E →L[ℝ] E, ‖A‖ ≤ R → ∀ v : E,
      |A.det| * ‖v‖ ≤ R ^ finrank ℝ E * (C * ‖A v‖) := by
  obtain ⟨f, hc, hf⟩ := adj_exists (finBasis ℝ E)
  obtain ⟨C, hC⟩ := (isCompact_closedBall 0 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, le_max_right .., fun R hR A hA v => ?_⟩
  let B := R⁻¹ • A
  have hr : 0 < R := one_pos.trans_le hR
  have hB : B ∈ closedBall 0 1 := by
    rw [mem_closedBall, dist_zero_right]
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    est [hA, hr]
  have ha : R • B = A := smul_inv_smul₀ hr.ne' A
  have hd : A.det = R ^ finrank ℝ E * B.det := by
    rw [← ha]
    exact LinearMap.det_smul R _
  have hv : ‖B v‖ ≤ ‖A v‖ := by
    rw [show A v = R • B v by rw [← ha]; rfl, norm_smul R, Real.norm_of_nonneg hr.le]
    exact le_mul_of_one_le_left (norm_nonneg _) hR
  have hp := pow_nonneg hr.le (finrank ℝ E)
  rw [hd, abs_mul, abs_of_nonneg hp, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [← Real.norm_eq_abs, ← norm_smul, ← hf]
  exact ((f B).le_opNorm _).trans (mul_le_mul ((hC B hB).trans (le_max_left ..))
    hv (norm_nonneg _) (zero_le_one.trans (le_max_right ..)))

private theorem inverse_power :
    ∃ k : ℕ, 7 ≤ k ∧ ∀ M ≥ (2 : ℝ), ∀ A : E →L[ℝ] E, ‖A‖ ≤ M ^ 2 → 1/M ≤ |A.det| →
      A.IsInvertible ∧ ‖A.inverse‖ ≤ M ^ k := by
  obtain ⟨C, _, hC⟩ := exists_det_mul_bound E
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt C (show 1 < (2 : ℝ) by norm_num)
  let k := 1 + 2 * finrank ℝ E + j
  refine ⟨max k 7, le_max_right .., fun M hM A hA hd => ?_⟩
  have h1 : 1 ≤ M := by est [hM]
  have hp := one_pos.trans_le h1
  have hc := hj.le.trans (pow_le_pow_left₀ (by norm_num) hM j)
  refine inverse_bound_of_lower_bound rfl (pow_nonneg hp.le _) (fun v => ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (le_max_left k _))
    (norm_nonneg (A v)))
  dsimp only [k]
  rw [pow_add, pow_add, pow_one, pow_mul, mul_assoc M, mul_assoc M, mul_assoc]
  rw [one_div] at hd
  rw [← inv_mul_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans
    ((hC _ (one_le_pow₀ h1) A hA v).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
        (by positivity)))

end

/-! ### Shadowing

If the prescribed prefixes are analytically bounded and their derivatives not too close
to singular, use each prefix as a chart around the corresponding position in the orbit.
Transitions in chart coordinates are now near the identity: if
`f = A_i ∘ B_i`, `b = B_{i+1}`, then f - b is small, so b⁻¹ ∘ f - id is small.
We need no estimates on the maps A except in this combination! -/

section

variable {x : E} {r s d L ε : ℝ}

/-- Transition p in chart coordinates: b ∘ p = f and displacement is small. -/
private theorem transition [CompleteSpace E] {b f : E → E}
    (hb : ABound s b x L)
    (he : ABound s (fun y => f y - b y) x ε)
    (hi : (fderiv ℝ b x).IsInvertible) (hn : ‖(fderiv ℝ b x).inverse‖ ≤ L)
    (hr : 0 < r) (hL : 0 < L) (hd : 0 < d)
    (h₁ : 4*L*d ≤ s) (h₂ : 64 * L * L^2 * d ≤ s^2)
    (h₃ : r ≤ 4*L*d) (h₄ : ε + 2*L*r/s ≤ d/2) :
    ∃ p : E → E, ABound r (fun y => p y - y) x (4*L*ε) ∧ ∀ y ∈ ball x r, b (p y) = f y := by
  have hrs := h₃.trans h₁
  have hs := hr.trans_le hrs
  obtain ⟨hg, hu⟩ := hb.inverse hs hL hi hn hd h₁ h₂
  let g y := rootNear (fun z => b z - y) x
  change ABound d (fun y => g y - x) (b x) _ at hg
  -- Both b and f map our ball into the inverse chart.
  have hv := hb.variation hrs
  have he' := he.shrink hrs
  have hf' : ABound r (fun y => f y - b x) x (d/2) := by
    simpa only [sub_add_sub_cancel] using (he'.add hv).mono h₄
  have hb' := hv.mono ((le_add_of_nonneg_left (he.nonneg hs)).trans h₄)
  have hhalf := half_lt_self hd
  refine ⟨fun y => g (f y), ?_, fun y hy => (hu _ ?_).1⟩
  · have hp := hg.comp_sub hf' hb' he' hhalf
    rw [show 2*L*d / (d - d/2) = 4*L by est [hd]] at hp
    simp only [sub_sub_sub_cancel_right] at hp
    refine hp.congr fun y hy => ?_
    have hz : b y ∈ ball (b x) d :=
      (dist_eq_norm ..).trans_lt ((hb'.bound y hy).trans_lt hhalf)
    have heq : g (b y) = y := ((hu _ hz).2 y (ball_subset_ball h₃ hy) rfl).symm
    simp only [heq]
  · exact (dist_eq_norm ..).trans_lt ((hf'.bound y hy).trans_lt hhalf)

variable {A B : ℕ → E → E} {n : ℕ}

private theorem via_transitions {δ : ℝ}
    (hB : ∀ i ≤ n, ABound s (B i) x L)
    (ht : ∀ i < n, ∃ p : E → E, ABound r (fun y => p y - y) x δ ∧
      ∀ y ∈ ball x r, B (i+1) (p y) = A i (B i y))
    (hr : 0 < r) (hs : r ≤ s/2) (hδ : 0 ≤ δ) (hn : n*δ ≤ r/4) :
    ∀ i ≤ n, ABound (r/2) (fun y => chain A i (B 0 y) - B i y) x
      (L / (s - s/2) * (n*δ)) := by
  choose! p hp he using ht
  have hc i (hi : i ≤ n) : ABound (r/2) (fun y => chain p i y - y) x (n*δ) := by
    have h : (∑ _j ∈ Finset.range i, δ) ≤ n*δ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hδ
    exact (ABound.chain_sub_id hr (fun j hj => hp j (hj.trans_le hi)) (h.trans hn)).mono h
  have heq y (hy : y ∈ ball x (r/2)) i (hi : i ≤ n) :
      chain A i (B 0 y) = B i (chain p i y) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' := (Nat.le_succ i).trans hi
      rw [chain_succ, chain_succ, ih hi', he i hi]
      exact (dist_eq_norm ..).trans_lt (((chain_ball (hc i hi') hn).bound y hy).trans_lt
        (by est [hr]))
  intro i hi
  refine ((hB i hi).comp_sub (f := chain p i) (f' := fun y => y) (M := s/2)
    ((chain_ball (hc i hi) hn).mono (by est [hs, hr]))
    (ABound.sub_center.mono (by est [hs, hr]))
    (hc i hi) (by est [hs, hr])).congr ?_
  exact fun y hy => congrArg (· - _) (heq y hy i hi)

-- Generous room in the polynomial losses simplifies arithmetic.
private theorem transition_powers [CompleteSpace E] {b f : E → E} (hL : 128 ≤ L)
    (hb : ABound (1/L) b x L)
    (he : ABound (1/L) (fun y => f y - b y) x ε) (hε : ε ≤ 1/L^9)
    (hi : (fderiv ℝ b x).IsInvertible) (hn : ‖(fderiv ℝ b x).inverse‖ ≤ L) :
    ∃ p : E → E, ABound (1/L^9) (fun y => p y - y) x (4*L*ε) ∧
      ∀ y ∈ ball x (1/L^9), b (p y) = f y := by
  have h : 0 < L := by est [hL]
  refine transition (d := 1/L^6) hb he hi hn (by positivity) h (by positivity)
    (by est [hL]) (by est [hL]) (by est [hL]) ?_
  exact (add_le_add_left hε _).trans (by est [hL])

private theorem shadow_powers [CompleteSpace E]
    (hL : 128 ≤ L) (hε : 0 ≤ ε) (hn : n*ε ≤ 1/L^12)
    (hb : ∀ i ≤ n, ABound (1/L) (B i) x L)
    (hd : ∀ i ≤ n, (fderiv ℝ (B i) x).IsInvertible ∧ ‖(fderiv ℝ (B i) x).inverse‖ ≤ L)
    (he : ∀ i < n, ABound (1/L) (fun y => A i (B i y) - B (i+1) y) x ε) :
    ∀ i ≤ n, ABound (1/L^12) (fun y => chain A i (B 0 y) - B i y) x (L^12 * n * ε) := by
  have hp : 0 < L := by est [hL]
  have hlt : 1/L^12 ≤ (1/L^9)/2 := by est [hL]
  have ht i (hi : i < n) := transition_powers (f := fun y => A i (B i y)) hL
    (hb (i+1) hi) (he i hi) (by
      have hnn : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr ((Nat.zero_le i).trans_lt hi)
      exact (le_mul_of_one_le_left hε hnn).trans
        (hn.trans (hlt.trans (half_le_self (by positivity))))) (hd _ hi).1 (hd _ hi).2
  have hδ : n*(4*L*ε) ≤ (1/L^9)/4 := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans (by est [hL])
  intro i hi
  have ha := via_transitions (A := A) hb ht (by positivity) (by est [hL])
    (by positivity) hδ i hi
  refine (ha.shrink hlt).mono ?_
  rw [mul_left_comm (n : ℝ), ← mul_assoc, mul_assoc (L^12)]
  exact mul_le_mul_of_nonneg_right (by est [hL]) (by positivity)

end

/--
Stability with polynomial losses even over long times, provided we have polynomial
bounds on the approximate prefixes and nondegeneracy at the central point. Only the
residual on the original input domain needs to be controlled.

`A i` are the actual transitions. `B i` are the prescribed approximate prefixes.
-/
theorem analytic_chain_shadow (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ C : ℕ, ∀ (n : ℕ) (A B : ℕ → E → E) (x : E) (M ε : ℝ),
      2 ≤ M → 0 ≤ ε → n * ε ≤ 1 / M ^ C →
      (∀ i ≤ n, ABound (1 / M) (B i) x M) →
      (∀ i ≤ n, 1 / M ≤ |(fderiv ℝ (B i) x).toLinearMap.det|) →
      (∀ i < n, ABound (1 / M) (fun y => A i (B i y) - B (i+1) y) x ε) →
      ∀ i ≤ n, ABound (1 / M ^ C) (fun y => chain A i (B 0 y) - B i y) x
        (M ^ C * n * ε) := by
  obtain ⟨k, hk, hi⟩ := inverse_power E
  refine ⟨k*12, fun n A B x M ε hM hε hn hb hd he => ?_⟩
  have hp : 1 ≤ M := by est [hM]
  have hpos := one_pos.trans_le hp
  have hL : 128 ≤ M^k := calc
    _ = (2 : ℝ)^7 := by norm_num
    _ ≤ M^7 := pow_le_pow_left₀ (by norm_num) hM _
    _ ≤ M^k := pow_le_pow_right₀ hp hk
  have hml : M ≤ M^k := by
    simpa only [pow_one] using pow_le_pow_right₀ hp ((by decide : 1 ≤ 7).trans hk)
  have hs := one_div_le_one_div_of_le hpos hml
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [pow_mul] at hn ⊢
  refine shadow_powers hL hε hn (fun i h => ((hb i h).shrink hs).mono hml)
    (fun i h => hi M hM _ ?_ (hd i h)) (fun i h => (he i h).shrink hs)
  exact ((hb i h).norm_fderiv_le (by positivity)).trans (by rw [one_div, div_inv_eq_mul, sq])

end OAI.MathematicalPhysics.NewtonianGravity
