module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Arch.AffineGrowth.AffineGrowth

/-!
# Polynomial growth on basic affine opens
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Retro
open Function Asymptotics Bornology Filter Polynomial
open scoped Topology

variable {ι : Type} [Fintype ι]

private lemma poly_growth {g : (ι → ℂ) → ℂ} (hg : Differentiable ℂ g) (n : ℕ)
    (h : ∀ x, ‖g x‖ ≤ (2 + ‖x‖)^n) :
    ∃ p : MvPolynomial ι ℂ, ∀ x, MvPolynomial.eval x p = g x := by
  classical
  have hn (x : ι → ℂ) (i : ι) :
      ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ t, p.eval t = g (update x i t) := by
    apply Common.Arch.AffineGrowth.poly_of_growth
    · apply hg.comp
      rw [differentiable_pi]
      intro j
      rcases eq_or_ne j i with rfl|ne
      · simp
      · simp [ne]
    · rw [isBigO_iff]
      refine ⟨(2:ℝ)^n, ?_⟩
      filter_upwards [tendsto_norm_cobounded_atTop.eventually
        (eventually_ge_atTop (max 2 ‖x‖))] with t ht
      rw [norm_pow, ← mul_pow]
      apply (h _).trans
      have : ‖update x i t‖ ≤ ‖t‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro j
        rcases eq_or_ne j i with rfl|ne
        · simp
        rw [update_of_ne ne]
        exact (norm_le_pi_norm x j).trans ((le_max_right ..).trans ht)
      apply pow_le_pow_left₀ (by positivity)
      linarith [(le_max_left ..).trans ht]
  -- Interpolate (as in AffineGrowth.polynomial)
  let D := Finset.range (n+1)
  let v : ℕ → ℂ := Nat.cast
  have hv : Set.InjOn v D := Nat.cast_injective.injOn
  suffices ∀ (s : Finset ι) (z : ι → ℂ),
      ∃ p : MvPolynomial ι ℂ, ∀ x, MvPolynomial.aeval x p = g (s.piecewise x z) by
    simpa [MvPolynomial.aeval_eq_eval] using this Finset.univ 0
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun z => ⟨MvPolynomial.C (g z),by simp⟩
  | @insert i s hi ih =>
    intro z
    choose p hp using fun j => ih (update z i (v j))
    refine ⟨∑ j ∈ D, p j * aeval (MvPolynomial.X i) (Lagrange.basis D v j), fun x => ?_⟩
    obtain ⟨q,hq,e⟩ := hn (s.piecewise x z) i
    have hd : q.degree < ↑D.card := degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (by simpa [D, Nat.lt_succ_iff] using hq))
    rw [Finset.piecewise_insert, ← e, Lagrange.eq_interpolate hv hd, Lagrange.interpolate_apply,
      eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul,hp,eval_mul,eval_C,e,← aeval_algHom_apply,MvPolynomial.aeval_X]
    have he : s.piecewise x (update z i (v j)) = update (s.piecewise x z) i (v j) := by
      ext k; by_cases hk : k = i <;> simp [hk, Finset.piecewise, hi]
    rw [he]
    rfl

lemma pow_cover (c : ℝ) : ∃ n : ℕ, ∀ w : ℝ, 2 ≤ w → c ≤ w ^ n := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt c (show (1:ℝ) < 2 by norm_num)
  exact ⟨n,fun w hw => h.le.trans (pow_le_pow_left₀ (by norm_num) hw _)⟩

lemma pow_add_cover {w : ℝ} (hw : 2 ≤ w) (m n : ℕ) :
    w^m + w^n ≤ w^(max m n + 1) := by
  have w1 : 1 ≤ w := by linarith
  rw [pow_succ]
  exact (add_le_add (pow_le_pow_right₀ w1 (le_max_left ..))
    (pow_le_pow_right₀ w1 (le_max_right ..))).trans
      (by rw [← mul_two]; gcongr)

def ev (d : MvPolynomial ι ℂ) (x : ι → ℂ) : ℂ := MvPolynomial.eval x d

lemma diff_ev (d : MvPolynomial ι ℂ) : Differentiable ℂ (ev d) := by
  unfold ev
  induction d using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,MvPolynomial.eval_X]; exact hp.mul (differentiable_apply i)

private lemma bound_ev (d : MvPolynomial ι ℂ) :
    ∃ n : ℕ, ∀ x : ι → ℂ, ‖ev d x‖ ≤ (2 + ‖x‖)^n ∧
      ∀ y, dist y x ≤ 1 → ‖ev d y - ev d x‖ ≤ (2 + ‖x‖)^n * dist y x := by
  unfold ev
  induction d using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨n,h⟩ := pow_cover ‖c‖
    simp only [MvPolynomial.eval_C, sub_self, norm_zero]
    exact ⟨n,fun x => ⟨h _ (by simp),fun _ _ => by positivity⟩⟩
  | add p q hp hq =>
    obtain ⟨m,hp⟩ := hp; obtain ⟨n,hq⟩ := hq
    simp only [map_add]
    refine ⟨max m n + 1, fun x => ?_⟩
    have b := pow_add_cover (show 2 ≤ 2 + ‖x‖ by simp) m n
    refine ⟨(norm_add_le ..).trans ((add_le_add (hp x).1 (hq x).1).trans b),
      fun y hy => ?_⟩
    rw [add_sub_add_comm]
    refine (norm_add_le ..).trans ((add_le_add ((hp x).2 y hy) ((hq x).2 y hy)).trans ?_)
    rw [← add_mul]
    gcongr
  | mul_X p i hp =>
    obtain ⟨m,hp⟩ := hp
    simp only [map_mul, MvPolynomial.eval_X]
    refine ⟨m+1, fun x => ⟨?_, fun y hy => ?_⟩⟩
    · rw [norm_mul,pow_succ]
      gcongr
      · exact (hp x).1
      · linarith [norm_le_pi_norm x i]
    · generalize h₁ : MvPolynomial.eval y p = a
      generalize h₂ : MvPolynomial.eval x p = b
      rw [show a * y i - b * x i = (a-b)*y i + b*(y i - x i) by ring, ← h₁, ← h₂]
      apply (norm_add_le ..).trans
      rw [norm_mul, norm_mul, pow_succ]
      calc
        _ ≤ (2+‖x‖)^m * dist y x * (1+‖x‖) + (2+‖x‖)^m * dist y x := by
          gcongr
          · exact (hp x).2 y hy
          · linarith [norm_le_pi_norm y i,norm_sub_norm_le y x,dist_eq_norm_sub y x]
          · exact (hp x).1
          · rw [dist_eq_norm_sub]; exact norm_le_pi_norm (y-x) i
        _ = _ := by ring

variable (d : MvPolynomial ι ℂ)

def size (x : ι → ℂ) : ℝ := 2 + ‖x‖ + ‖ev d x‖⁻¹

lemma size_ge (x : ι → ℂ) : 2 ≤ size d x := by unfold size; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)

lemma radius_ev : ∃ n : ℕ, ∀ x y, ev d x ≠ 0 → dist y x ≤ (size d x ^ n)⁻¹ →
    ev d y ≠ 0 ∧ ‖ev d y‖⁻¹ ≤ 2 * ‖ev d x‖⁻¹ := by
  obtain ⟨m,h⟩ := bound_ev d
  refine ⟨m+2, fun x y hx hy => ?_⟩
  have w := size_ge d x
  have hx' : 0 < ‖ev d x‖ := norm_pos_iff.mpr hx
  have w' : 1 ≤ size d x := by linarith
  have hy1 := hy.trans (inv_le_one_of_one_le₀ (one_le_pow₀ w'))
  have b : ‖ev d y - ev d x‖ ≤ ‖ev d x‖ / 2 := by
    refine ((h x).2 y hy1).trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num), mul_comm ‖_‖,
      ← div_le_iff₀ hx', div_eq_mul_inv, show m + 2 = m + 1 + 1 by omega, pow_succ, pow_succ]
    gcongr
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  rw [norm_sub_rev] at b
  have b' : ‖ev d x‖ / 2 ≤ ‖ev d y‖ := by
    linarith [norm_sub_norm_le (ev d x) (ev d y)]
  rw [← one_div ‖ev d y‖]
  exact ⟨norm_pos_iff.mp (by linarith),
    (one_div_le_one_div_of_le (by positivity) b').trans (by rw [one_div,inv_div,div_eq_mul_inv])⟩

lemma pole_growth {f : (ι → ℂ) → ℂ} (n : ℕ)
    (h : ∀ x, ev d x ≠ 0 → DifferentiableAt ℂ f x ∧ ‖f x‖ ≤ size d x ^ n) :
    ∃ p : MvPolynomial ι ℂ, ∀ x, ev p x = ev d x ^ (n+2) * f x := by
  obtain ⟨m,hb⟩ := bound_ev d
  let k := (m+2)*n
  let g x := ev d x ^ (n+2) * f x
  have bound (x) : ‖g x‖ ≤ (2 + ‖x‖)^k * ‖ev d x‖^2 := by
    unfold g
    rw [norm_mul,norm_pow,pow_add,mul_right_comm]
    by_cases hx : ev d x = 0
    · simp [hx]
    refine mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (h x hx).2 (by positivity)).trans ?_) (by positivity)
    unfold k
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) ((by norm_num : (0:ℝ) ≤ 2).trans (size_ge d x))) ?_ _
    rw [size, mul_add, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hz : 2 ≤ 2 + ‖x‖ := by simp
    calc
      _ ≤ (2 + ‖x‖) ^ (m+1) + (2 + ‖x‖) ^ (m+1) := by
        apply add_le_add
        · rw [pow_succ]; gcongr; exact (hb x).1
        · exact one_le_pow₀ (by linarith)
      _ ≤ _ := by simpa using pow_add_cover hz (m+1) (m+1)
  have hg : Differentiable ℂ g := by
    intro x
    by_cases hx : ev d x = 0
    · have l : (fun y => (2 + ‖y‖)^k * ‖ev d y‖) =o[𝓝 x] (fun _ => (1 : ℝ)) := by
        rw [isLittleO_one_iff]
        have := ((tendsto_const_nhds (x := (2:ℝ))).add
          (continuous_norm.tendsto x)).pow k
        simpa [hx] using this.mul ((diff_ev d x).continuousAt.norm)
      have r := (diff_ev d x).isBigO_sub.norm_left.norm_right
      simp only [hx, sub_zero] at r
      have lr := l.mul_isBigO r
      simp only [mul_assoc, ← sq, one_mul] at lr
      refine (show HasFDerivAt g (0 : (ι → ℂ) →L[ℂ] ℂ) x from ?_).differentiableAt
      have : g x = 0 := by simp [g,hx]
      rw [hasFDerivAt_iff_isLittleO]
      refine (isBigO_of_le _ ?_).trans_isLittleO lr.of_norm_right
      intro y
      rw [this,sub_zero,zero_apply,sub_zero,
        Real.norm_of_nonneg (by positivity)]
      exact bound y
    · exact ((diff_ev d x).pow _).mul (h x hx).1
  apply poly_growth hg (k + m*2)
  intro x
  rw [pow_add,pow_mul _ m]
  exact (bound x).trans (by gcongr; exact (hb x).1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Retro
