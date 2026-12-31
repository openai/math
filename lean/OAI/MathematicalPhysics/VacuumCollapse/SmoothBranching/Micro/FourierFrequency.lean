module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Frequency conventions and elementary lemmas

Dimension `n`, physical and frequency space `V n` (with the sup norm).
On the unit torus the mode with index `k : Λ n` has angular frequency
`freq k`. We record elementary properties (bracket, Sobolev weights,
lattice sums, phases) and some algebraic identities for Fourier analysis
and synthesis. Analytic results like Parseval and inversion are deferred.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ContDiff
open scoped Topology ComplexConjugate

/-! ## Elementary properties of the frequency bracket -/

section
variable {ι : Type} [Fintype ι]

theorem brk_zero : brk (0 : ι → ℝ) = 1 := by simp [brk]

theorem brk_neg (x : ι → ℝ) : brk (-x) = brk x := by simp [brk]

theorem brk_sq (x : ι → ℝ) : brk x ^ 2 = 1 + ∑ i, x i ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem one_le_brk (x : ι → ℝ) : 1 ≤ brk x :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

theorem norm_le_brk (x : ι → ℝ) : ‖x‖ ≤ brk x := by
  rw [pi_norm_le_iff_of_nonneg (brk_pos x).le]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt (le_add_of_nonneg_of_le zero_le_one ?_)
  exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private def prependBrk (t : ℝ) (x : ι → ℝ) : EuclideanSpace ℝ (Option ι) :=
  WithLp.toLp 2 fun i => i.elim t x

private lemma norm_prependBrk (t : ℝ) (x : ι → ℝ) :
    ‖prependBrk t x‖ = Real.sqrt (t^2 + ∑ i, x i ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fintype.sum_option, prependBrk]

theorem abs_brk_sub_le_sqrt (x y : ι → ℝ) :
    |brk x - brk y| ≤ Real.sqrt (∑ i, ((x - y) i) ^ 2) := by
  have h := abs_norm_sub_norm_le (prependBrk 1 x) (prependBrk 1 y)
  have e : prependBrk 1 x - prependBrk 1 y = prependBrk 0 (x - y) := by
    ext i
    cases i
    · exact sub_self _
    · rfl
  simpa only [e, norm_prependBrk, one_pow, zero_pow (by decide : 2 ≠ 0), brk, zero_add] using h

theorem brk_add_le (x y : ι → ℝ) : brk (x + y) ≤ brk x + brk y := by
  have h := (le_abs_self _).trans (abs_brk_sub_le_sqrt (x + y) x)
  rw [add_sub_cancel_left] at h
  exact sub_le_iff_le_add'.mp (h.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)))

theorem brk_sub_le (x y : ι → ℝ) : brk (x - y) ≤ brk x + brk y := by
  simpa only [brk_neg, sub_eq_add_neg] using brk_add_le x (-y)

theorem abs_brk_sub_le (x y : ι → ℝ) :
    |brk x - brk y| ≤ Fintype.card ι * ‖x - y‖ := by
  refine (abs_brk_sub_le_sqrt x y).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  have hc (n : ℕ) : (n : ℝ) ≤ ↑n ^ 2 := by
    cases n
    · simp
    · exact le_self_pow₀ (by simp) (by decide)
  calc
    _ ≤ ∑ _i : ι, ‖x - y‖ ^ 2 := Finset.sum_le_sum fun i _ =>
      sq_le_sq.mpr (by simpa using norm_le_pi_norm (x - y) i)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (hc _) (sq_nonneg _)

theorem brk_le (x : ι → ℝ) : brk x ≤ 1 + Fintype.card ι * ‖x‖ := by
  rw [← sub_le_iff_le_add']
  simpa only [brk_zero, sub_zero] using (le_abs_self _).trans (abs_brk_sub_le x 0)

theorem brk_nonneg (x : ι → ℝ) : 0 ≤ brk x := (brk_pos x).le

theorem abs_le_brk (x : ι → ℝ) (i : ι) : |x i| ≤ brk x :=
  (norm_le_pi_norm x i).trans (norm_le_brk _)

theorem contDiff_brk {k : ℕ∞ω} : ContDiff ℝ k (brk (I := ι)) := by
  unfold brk
  refine ContDiff.sqrt (by fun_prop) ?_
  intros
  positivity

theorem continuous_brk : Continuous (brk (I := ι)) :=
  (contDiff_brk (k := 0)).continuous

theorem brk_smul_le {a b : ℝ} (hb : 1 ≤ b) (ha : |a| ≤ b) (x : ι → ℝ) :
    brk (a • x) ≤ b * brk x := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (zero_le_one.trans hb) (brk_nonneg _))
  rw [mul_pow, brk_sq, brk_sq, mul_add, mul_one, Finset.mul_sum]
  refine add_le_add (one_le_pow₀ hb) (Finset.sum_le_sum fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  gcongr ?_ * _
  exact sq_le_sq.mpr (ha.trans (le_abs_self _))

/-- Comparing real powers on comparable bases. -/
theorem rpow_le_mul_of_le {x y C : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x ≤ C * y) (h' : y ≤ C * x) (s : ℝ) :
    x ^ s ≤ C ^ |s| * y ^ s := by
  have hC : 0 < C := pos_of_mul_pos_left (hx.trans_le h) hy.le
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, ← Real.mul_rpow hC.le hy.le]
    gcongr
  · rw [abs_of_nonpos hs, Real.rpow_neg hC.le, ← div_eq_inv_mul,
      ← Real.div_rpow hy.le hC.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) ((div_le_iff₀' hC).mpr h') hs

theorem brk_mul_le (x y : ι → ℝ) :
    brk x ≤ (2 * brk (x - y)) * brk y := by
  calc
    _ ≤ brk (x - y) + brk y := by simpa using brk_add_le (x-y) y
    _ ≤ _ := by
      rw [mul_assoc, two_mul]
      exact add_le_add (le_mul_of_one_le_right (brk_nonneg _) (one_le_brk _))
        (le_mul_of_one_le_left (brk_nonneg _) (one_le_brk _))

/-- Peetre inequality. -/
theorem brk_rpow_le (x y : ι → ℝ) (s : ℝ) :
    brk x ^ s ≤ (2 * brk (x - y)) ^ |s| * brk y ^ s := by
  refine rpow_le_mul_of_le (brk_pos _) (brk_pos _) (brk_mul_le x y) ?_ s
  rw [← neg_sub y x, brk_neg]
  exact brk_mul_le y x

theorem integrable_brk {s : ℝ} (hs : s < -(Fintype.card ι : ℝ)) :
    Integrable (fun x : ι → ℝ => brk x ^ s) := by
  have h : Integrable (fun x : ι → ℝ => (1 + ‖x‖) ^ s) := by
    simpa using integrable_one_add_norm (μ := (volume : Measure (ι → ℝ))) (r := -s)
      (by simpa using neg_lt_neg hs)
  apply (h.div_const ((2 : ℝ) ^ s)).mono'
  · exact (continuous_brk.rpow_const (fun x => .inl (brk_pos x).ne')).aestronglyMeasurable
  · refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (brk_nonneg _) _),
      ← Real.div_rpow (by positivity) (by norm_num)]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (hs.le.trans (neg_nonpos.mpr (by positivity)))
    linarith only [norm_le_brk x, one_le_brk x]

end

/-! ## Lattice -/

variable {n : ℕ}

theorem grid_apply (k : Λ n) (i) : grid k i = k i := rfl

@[simp] theorem grid_zero : grid (0 : Λ n) = 0 := funext fun _ => Int.cast_zero

@[simp] theorem grid_neg (k : Λ n) : grid (-k) = -grid k := funext fun _ => Int.cast_neg _

theorem grid_add (k l : Λ n) : grid (k+l) = grid k + grid l := funext fun _ => Int.cast_add ..

theorem grid_sub (k l : Λ n) : grid (k-l) = grid k - grid l := funext fun _ => Int.cast_sub ..

theorem grid_injective : Function.Injective (grid (n := n)) :=
  fun _ _ h => funext fun _ => Int.cast_injective (α := ℝ) (congrFun h _)

@[simp] theorem norm_grid (k : Λ n) : ‖grid k‖ = ‖k‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm k i
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (grid k) i

theorem one_le_norm_grid {k : Λ n} (hk : k ≠ 0) : 1 ≤ ‖grid k‖ := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := not_forall.mp (fun h => hk (funext h))
  refine le_trans ?_ (norm_le_pi_norm (grid k) i)
  rw [grid_apply, Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

theorem exists_norm_add_grid_le (x : V n) : ∃ k, ‖x + grid k‖ ≤ 1 / 2 := by
  refine ⟨-(fun i => round (x i)), ?_⟩
  rw [grid_neg, ← sub_eq_add_neg, pi_norm_le_iff_of_nonneg (by norm_num)]
  exact fun _ => abs_sub_round _

open scoped Real

theorem freq_apply (k : Λ n) (i) : freq k i = 2 * π * k i := rfl

theorem freq_grid (k : Λ n) : freq k = (2 * π) • grid k := rfl

@[simp] theorem freq_zero : freq (0 : Λ n) = 0 := by rw [freq_grid, grid_zero, smul_zero]

@[simp] theorem freq_neg (k : Λ n) : freq (-k) = -freq k := by simp [freq_grid]

theorem freq_add (k l : Λ n) : freq (k+l) = freq k + freq l := by
  simp [freq_grid, grid_add, smul_add]

theorem freq_sub (k l : Λ n) : freq (k-l) = freq k - freq l := by
  simp [freq_grid, grid_sub, smul_sub]

theorem freq_injective : Function.Injective (freq (n := n)) := by
  simpa only [Function.Injective, freq_grid, smul_right_inj (by positivity : 2*π ≠ 0)]
    using grid_injective (n := n)

theorem norm_freq (k : Λ n) : ‖freq k‖ = 2 * π * ‖k‖ := by
  rw [freq_grid, norm_smul, Real.norm_of_nonneg (by positivity), norm_grid]

theorem two_pi_le_norm_freq {k : Λ n} (hk : k ≠ 0) : 2 * π ≤ ‖freq k‖ := by
  rw [norm_freq, ← norm_grid]
  exact le_mul_of_one_le_right (by positivity) (one_le_norm_grid hk)

/-- Finite set of modes up to angular frequency `r` in sup norm. -/
def freqBall (n : ℕ) (r : ℝ) : Finset (Λ n) :=
  if r < 0 then ∅ else
    Finset.Icc (fun _ => -⌊r / (2*π)⌋) (fun _ => ⌊r / (2*π)⌋)

@[simp] theorem mem_freqBall {k : Λ n} {r : ℝ} : k ∈ freqBall n r ↔ ‖freq k‖ ≤ r := by
  unfold freqBall
  split
  next h => simp [not_le.mpr (h.trans_le (norm_nonneg _))]
  next h =>
    rw [Finset.mem_Icc, norm_freq, ← le_div_iff₀' (by positivity),
      pi_norm_le_iff_of_nonneg (div_nonneg (le_of_not_gt h) (by positivity))]
    rw [Pi.le_def, Pi.le_def, ← forall_and]
    refine forall_congr' fun i => ?_
    rw [← abs_le, Int.le_floor, Int.cast_abs]
    rfl

theorem freqBall_mono : Monotone (freqBall n) :=
  fun _ _ h _ hk => mem_freqBall.mpr ((mem_freqBall.mp hk).trans h)

theorem card_freqBall_le {r : ℝ} (hr : 0 ≤ r) :
    ((freqBall n r).card : ℝ) ≤ (r + 1) ^ n := by
  rw [freqBall, ite_eq_right (not_lt.mpr hr), Pi.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Int.card_Icc, Nat.cast_pow]
  gcongr
  have h₀ : 0 ≤ ⌊r / (2*π)⌋ := Int.floor_nonneg.mpr (by positivity)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  have h : r / (2*π) ≤ r / 2 := by
    gcongr
    linarith only [Real.two_le_pi]
  linarith only [(Int.floor_le (r / (2*π))).trans h]

theorem card_freqBall_le' {r : ℝ} (hr : 1 ≤ r) :
    ((freqBall n r).card : ℝ) ≤ (2*r) ^ n := by
  have h := zero_le_one.trans hr
  apply (card_freqBall_le h).trans
  gcongr
  linarith

theorem tendsto_freqBall : Tendsto (freqBall n) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  simp only [Finset.subset_iff, mem_freqBall]
  exact (eventually_all_finset s).mpr fun k _ => eventually_ge_atTop _

theorem tendsto_norm_freq : Tendsto (fun k : Λ n => ‖freq k‖) cofinite atTop := by
  refine tendsto_atTop.2 fun r => ?_
  rw [Filter.eventually_cofinite]
  exact (freqBall n r).finite_toSet.subset fun _ hk => mem_freqBall.mpr (le_of_not_ge hk)

theorem tendsto_brk_freq : Tendsto (fun k : Λ n => brk (freq k)) cofinite atTop :=
  tendsto_atTop_mono (fun _ => norm_le_brk _) tendsto_norm_freq

/-! ## Radial sums -/

/-- Elementary dyadic summation principle (at arbitrary geometric ratio).
`v` is a geometric scale controlling the local mass on each shell.
No sign condition needed on `f`. -/
theorem sum_le_of_shell {α : Type*} {q A : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hA : 0 ≤ A) {v f : α → ℝ} (hv : ∀ i, 0 < v i)
    (hloc : ∀ i (s : Finset α), (∀ j ∈ s, q * v i < v j ∧ v j ≤ v i) →
      ∑ j ∈ s, f j ≤ A * v i)
    (s : Finset α) {R : ℝ} (hR : 0 ≤ R) (h : ∀ i ∈ s, v i ≤ R) :
    ∑ i ∈ s, f i ≤ A / (1-q) * R := by
  have hp := sub_pos.mpr hq'
  have hd : 0 ≤ A / (1-q) := by positivity
  induction s using Finset.strongInductionOn generalizing R with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [Finset.sum_empty]
      positivity
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image v hs
    apply le_trans _ (mul_le_mul_of_nonneg_left (h i hi) hd)
    rw [← s.sum_filter_add_sum_filter_not (fun j => q * v i < v j)]
    calc
      _ ≤ A * v i + A / (1-q) * (q * v i) := by
        apply add_le_add
        · refine hloc _ _ fun j hj => ?_
          obtain ⟨hj, hqj⟩ := Finset.mem_filter.mp hj
          exact ⟨hqj, hmax _ hj⟩
        · refine ih _ ?_ (mul_nonneg hq (hv i).le) ?_
          · exact Finset.filter_ssubset.mpr ⟨i, hi, not_not.mpr (mul_lt_of_lt_one_left (hv i) hq')⟩
          · exact fun j hj => le_of_not_gt (Finset.mem_filter.mp hj).2
      _ = _ := by field_simp; ring

theorem le_mul_of_rpow_le {x y C t : ℝ} (hx : 0 < x) (hy : 0 < y) (hC : 0 < C)
    (ht : t ≠ 0) (h : x ^ t ≤ C ^ |t| * y ^ t) (h' : y ^ t ≤ C ^ |t| * x ^ t) :
    x ≤ C * y := by
  rcases ht.lt_or_gt with ht | ht
  · rw [← Real.rpow_le_rpow_iff_of_neg (mul_pos hC hy) hx ht, Real.mul_rpow hC.le hy.le]
    rw [abs_of_neg ht, Real.rpow_neg hC.le] at h'
    exact (le_inv_mul_iff₀ (by positivity)).mp h'
  · rw [abs_of_pos ht, ← Real.mul_rpow hC.le hy.le] at h
    exact (Real.rpow_le_rpow_iff hx.le (by positivity) ht).mp h

theorem sob_apply (s : ℝ) (k : Λ n) : sob s k = brk (freq k) ^ s := rfl

/-- Estimate on one dyadic shell. -/
theorem sum_sob_shell (s : ℝ) (S : Finset (Λ n)) {R : ℝ} (hR : 1 ≤ R)
    (h : ∀ k ∈ S, brk (freq k) ≤ 2 * R ∧ R ≤ 2 * brk (freq k)) :
    ∑ k ∈ S, sob s k ≤ 4 ^ n * (2 : ℝ) ^ |s| * R ^ (s + n) := by
  have hR' := zero_lt_one.trans_le hR
  have hc : (S.card : ℝ) ≤ (4 * R) ^ n := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
    apply le_trans _ (card_freqBall_le' (n := n) (by linarith : 1 ≤ 2 * R))
    exact_mod_cast Finset.card_le_card (show S ⊆ freqBall n (2*R) from
      fun k hk => mem_freqBall.mpr ((norm_le_brk _).trans (h k hk).1))
  calc
    _ ≤ ∑ _k ∈ S, 2 ^ |s| * R ^ s :=
      Finset.sum_le_sum fun k hk =>
        rpow_le_mul_of_le (brk_pos _) hR' (h k hk).1 (h k hk).2 s
    _ ≤ (4 * R) ^ n * (2 ^ |s| * R ^ s) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
    _ = _ := by rw [Real.rpow_add hR', Real.rpow_natCast, mul_pow]; ring

def radialC (n : ℕ) (s : ℝ) : ℝ :=
  4 ^ n * (2 : ℝ) ^ |s| / (1 - (2 ^ |s+n|)⁻¹)

theorem radialC_nonneg (n : ℕ) (s : ℝ) : 0 ≤ radialC n s := by
  have hp : (1 : ℝ) ≤ 2 ^ |s+n| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
  exact div_nonneg (by positivity) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp))

theorem sum_sob_radial {s : ℝ} (hs : s + n ≠ 0)
    (S : Finset (Λ n)) {A : ℝ} (hA : 0 ≤ A) (h : ∀ k ∈ S, sob (s+n) k ≤ A) :
    ∑ k ∈ S, sob s k ≤ radialC n s * A := by
  have hp : (1 : ℝ) < 2 ^ |s+n| := Real.one_lt_rpow (by norm_num) (abs_pos.mpr hs)
  unfold radialC
  refine sum_le_of_shell (by positivity) (inv_lt_one_of_one_lt₀ hp) (by positivity)
    (sob (s+n)).pos ?_ S hA h
  intro i s' h'
  rw [sob_apply]
  refine sum_sob_shell _ _ (one_le_brk _) fun k hk => ?_
  obtain ⟨ha, hb⟩ := h' k hk
  have ha' := (inv_mul_le_iff₀ (zero_lt_one.trans hp)).mp ha.le
  have hb' := hb.trans (le_mul_of_one_le_left ((sob (s+n)).pos i).le hp.le)
  exact ⟨le_mul_of_rpow_le (brk_pos _) (brk_pos _) (by norm_num) hs hb' ha',
    le_mul_of_rpow_le (brk_pos _) (brk_pos _) (by norm_num) hs ha' hb'⟩

theorem sum_sob_inside {s : ℝ} (hs : -(n : ℝ) < s)
    (S : Finset (Λ n)) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ k ∈ S, brk (freq k) ≤ R) :
    ∑ k ∈ S, sob s k ≤ radialC n s * R ^ (s + n) := by
  have he : 0 < s + n := by linarith only [hs]
  exact sum_sob_radial he.ne' _ (by positivity) fun k hk =>
    Real.rpow_le_rpow (brk_nonneg _) (h k hk) he.le

theorem sum_sob_outside {s : ℝ} (hs : s < -(n : ℝ))
    (S : Finset (Λ n)) {R : ℝ} (hR : 0 < R)
    (h : ∀ k ∈ S, R ≤ brk (freq k)) :
    ∑ k ∈ S, sob s k ≤ radialC n s * R ^ (s + n) := by
  have he : s + n < 0 := by linarith only [hs]
  exact sum_sob_radial he.ne _ (by positivity) fun k hk =>
    Real.rpow_le_rpow_of_nonpos hR (h k hk) he.le

theorem sum_sob_le {s : ℝ} (hs : s < -(n : ℝ)) (S : Finset (Λ n)) :
    ∑ k ∈ S, sob s k ≤ radialC n s := by
  simpa using sum_sob_outside hs S zero_lt_one (fun _ _ => one_le_brk _)

theorem summable_sob {s : ℝ} (hs : s < -(n : ℝ)) :
    Summable (sob s : Λ n → ℝ) :=
  summable_of_sum_le (fun k => ((sob s).pos k).le) (sum_sob_le hs)

theorem tsum_sob_le {s : ℝ} (hs : s < -(n : ℝ)) :
    ∑' k : Λ n, sob s k ≤ radialC n s :=
  (summable_sob hs).tsum_le_of_sum_le (sum_sob_le hs)

/-! ## Sobolev weights -/

variable {I J : Type} {s t r : ℝ}

@[simp] theorem sob_zero : sob 0 = (1 : Wt (Λ n)) :=
  Wt.ext' fun _ => Real.rpow_zero _

theorem sob_add (s t : ℝ) : sob (s + t) = (sob s * sob t : Wt (Λ n)) :=
  Wt.ext' fun _ => Real.rpow_add (brk_pos _) ..

theorem sob_neg (s : ℝ) : sob (-s) = (sob s : Wt (Λ n))⁻¹ :=
  Wt.ext' fun _ => Real.rpow_neg (brk_nonneg _) _

theorem sob_sub (s t : ℝ) : sob (s - t) = (sob s / sob t : Wt (Λ n)) :=
  Wt.ext' fun _ => Real.rpow_sub (brk_pos _) ..

theorem sob_mul (s t : ℝ) : sob (s * t) = ((sob s).rpow t : Wt (Λ n)) :=
  Wt.ext' fun _ => Real.rpow_mul (brk_nonneg _) ..

theorem sob_mono : Monotone (sob (n := n)) :=
  fun _ _ h _ => Real.rpow_le_rpow_of_exponent_le (one_le_brk _) h

@[simp] theorem sob_at_zero (s : ℝ) : sob s (0 : Λ n) = 1 := by simp [sob_apply, brk_zero]

@[simp] theorem sob_at_neg (s : ℝ) (k : Λ n) : sob s (-k) = sob s k := by
  simp [sob_apply, brk_neg]

theorem sob_one (k : Λ n) : sob 1 k = brk (freq k) := Real.rpow_one _

theorem sob_nat (m : ℕ) (k : Λ n) : sob m k = brk (freq k) ^ m := Real.rpow_natCast ..

theorem sob_peetre (s : ℝ) (k l : Λ n) :
    sob s k ≤ 2 ^ |s| * sob |s| (k - l) * sob s l := by
  simpa only [sob_apply, freq_sub, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (brk_nonneg _)]
    using brk_rpow_le (freq k) (freq l) s

theorem vsob_apply (s : ℝ) (p : Λ n × I) : vsob s p = sob s p.1 := rfl

@[simp] theorem vsob_zero : vsob 0 = (1 : Wt (Λ n × I)) := by simp [vsob]

theorem vsob_add (s t : ℝ) : vsob (s + t) = (vsob s * vsob t : Wt (Λ n × I)) := by
  rw [vsob, sob_add]; rfl

theorem vsob_neg (s : ℝ) : vsob (-s) = (vsob s : Wt (Λ n × I))⁻¹ := by
  rw [vsob, sob_neg]; rfl

theorem vsob_sub (s t : ℝ) : vsob (s - t) = (vsob s / vsob t : Wt (Λ n × I)) := by
  rw [vsob, sob_sub]; rfl

theorem vsob_mono : Monotone (vsob (n := n) (I := I)) :=
  fun _ _ h _ => sob_mono h _

theorem Ball.smono {x : Arr (Λ n)} (hx : Ball (sob s) x r) (h : t ≤ s) :
    Ball (sob t) x r :=
  hx.wmono (sob_mono h)

theorem Ball.vmono {x : FSeq n I} (hx : Ball (vsob s) x r) (h : t ≤ s) :
    Ball (vsob t) x r :=
  hx.wmono (vsob_mono h)

theorem Fits.smono {x : Arr (Λ n)} (hx : Fits (sob s) x) (h : t ≤ s) :
    Fits (sob t) x :=
  hx.wmono (sob_mono h)

theorem Fits.vmono {x : FSeq n I} (hx : Fits (vsob s) x) (h : t ≤ s) :
    Fits (vsob t) x :=
  hx.wmono (vsob_mono h)

theorem compactWt_sob (h : t < s) : CompactWt (sob (n := n) s) (sob t) := by
  have h' := (tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp (tendsto_brk_freq (n := n))
  simpa only [CompactWt, Function.comp_def, neg_sub, sob_apply,
    Real.rpow_sub (brk_pos _)] using h'

theorem compactWt_vsob [Finite I] (h : t < s) :
    CompactWt (vsob (n := n) (I := I) s) (vsob t) :=
  (compactWt_sob h).fiber

/-! ### Interpolation of weights -/

private theorem geo_sum {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) (S : Finset I) :
    ∑ i ∈ S, f i ^ p * g i ^ q ≤ (∑ i ∈ S, f i) ^ p * (∑ i ∈ S, g i) ^ q := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [show q = 1 by simpa using h]
  rcases hq.eq_or_lt with rfl | hq
  · simp [show p = 1 by simpa using h]
  have hc : Real.HolderConjugate p⁻¹ q⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ hp).mpr (by linarith), by simpa⟩
  simpa only [Real.rpow_rpow_inv (hf _) hp.ne', Real.rpow_rpow_inv (hg _) hq.ne',
    one_div, inv_inv] using
    Real.inner_le_Lp_mul_Lq_of_nonneg S hc
      (f := fun i => f i ^ p) (g := fun i => g i ^ q)
      (fun _ _ => Real.rpow_nonneg (hf _) _) (fun _ _ => Real.rpow_nonneg (hg _) _)

private theorem sq_rpow {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : (x ^ p)^2 = (x ^ 2) ^ p := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]

def Wt.mix (w z : Wt I) (θ : ℝ) : Wt I := w.rpow (1 - θ) * z.rpow θ

theorem Wt.mix_apply (w z : Wt I) (θ : ℝ) (i) :
    w.mix z θ i = w i ^ (1 - θ) * z i ^ θ := rfl

theorem Ball.interp {w z : Wt I} {x : Arr I} {a b θ : ℝ}
    (ha : Ball w x a) (hb : Ball z x b) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Ball (w.mix z θ) x (a ^ (1-θ) * b ^ θ) := by
  obtain ⟨hp, hq⟩ := hθ
  have hp' := sub_nonneg.mpr hq
  have ha' := ha.nonneg
  have hb' := hb.nonneg
  refine ⟨by positivity, fun S => ?_⟩
  rw [mul_pow, sq_rpow ha', sq_rpow hb']
  calc
    _ = ∑ i ∈ S, ((w i * ‖x i‖)^2) ^ (1-θ) * ((z i * ‖x i‖)^2) ^ θ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hw := w.nonneg i
      have hz := z.nonneg i
      rw [Wt.mix_apply, ← sq_rpow (by positivity), ← sq_rpow (by positivity), ← mul_pow,
        Real.mul_rpow hw (norm_nonneg _), Real.mul_rpow hz (norm_nonneg _),
        mul_mul_mul_comm _ (‖x i‖ ^ (1-θ)), ← Real.rpow_add_of_nonneg (norm_nonneg _) hp' hp,
        sub_add_cancel, Real.rpow_one]
    _ ≤ _ := by
      apply (geo_sum (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hp' hp (sub_add_cancel ..) S).trans
      gcongr
      · exact ha.bound S
      · exact hb.bound S

theorem mix_sob (s t θ : ℝ) :
    (sob s).mix (sob t) θ = (sob ((1-θ)*s + θ*t) : Wt (Λ n)) := by
  rw [mul_comm (1-θ), mul_comm θ, sob_add, sob_mul, sob_mul]
  rfl

theorem mix_vsob (s t θ : ℝ) :
    (vsob s).mix (vsob t) θ = (vsob ((1-θ)*s + θ*t) : Wt (Λ n × I)) :=
  congrArg Wt.fiber (mix_sob s t θ)

theorem TorBall.interp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w z : Wt (Λ n)} {f : V n → E} {a b θ : ℝ}
    (ha : TorBall w f a) (hb : TorBall z f b) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    TorBall (w.mix z θ) f (a ^ (1-θ) * b ^ θ) := by
  have ha' := ha.nonneg
  have hb' := hb.nonneg
  refine ⟨ha.per, ha.continuous, by positivity, fun L => ?_⟩
  have h := (ha.bound L).interp (hb.bound L) hθ
  rw [Real.mul_rpow (norm_nonneg _) ha', Real.mul_rpow (norm_nonneg _) hb',
    mul_mul_mul_comm, ← Real.rpow_add_of_nonneg (norm_nonneg _) (sub_nonneg.mpr hθ.2) hθ.1,
    sub_add_cancel, Real.rpow_one] at h
  exact h

/-! ## Differentiation -/

theorem diffOp_apply (i : Fin n) (x : Arr (Λ n)) (k) :
    diffOp i x k = Complex.I * freq k i * x k := rfl

theorem vdiffOp_apply (i : Fin n) (x : FSeq n I) (p) :
    vdiffOp i x p = Complex.I * freq p.1 i * x p := rfl

theorem pr_vdiffOp (i : Fin n) (x : FSeq n I) (j) :
    pr j (vdiffOp i x) = diffOp i (pr j x) := rfl

section
variable (κ : I → Λ n)

private def dsym (i : Fin n) (j : I) : ℂ := Complex.I * freq (κ j) i

private theorem star_dsym (i : Fin n) : star (dsym κ i) = -dsym κ i := by
  funext j; simp [dsym]

private theorem bd_dsym (w : Wt I) (i : Fin n) :
    Bd (w * (sob 1).pull κ) w (diagOp (dsym κ i)) 1 := by
  refine bd_diagOp zero_le_one fun j => ?_
  rw [one_mul, Wt.mul_apply, Wt.pull_apply, sob_one]
  apply mul_le_mul_of_nonneg_left _ (w.nonneg j)
  simpa [dsym] using abs_le_brk (freq (κ j)) i

private theorem ball_dsym {w : Wt I} {x : Arr I} {a : ℝ} {b : Fin n → ℝ}
    (hx : Ball w x a) (hd : ∀ i, Ball w (diagOp (dsym κ i) x) (b i))
    (hr : 0 ≤ r) (h : a^2 + ∑ i, b i ^ 2 ≤ r^2) :
    Ball (w * (sob 1).pull κ) x r := by
  refine ⟨hr, fun S => ?_⟩
  calc
    _ = ∑ j ∈ S, (w j * ‖x j‖)^2 +
        ∑ i, ∑ j ∈ S, (w j * ‖diagOp (dsym κ i) x j‖)^2 := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Wt.mul_apply, Wt.pull_apply, sob_one, mul_right_comm, mul_pow, brk_sq, mul_add,
        mul_one, Finset.mul_sum]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
      simp [diagOp_apply, dsym, mul_pow]
      ring
    _ ≤ _ := (add_le_add (hx.bound S) (Finset.sum_le_sum fun i _ => (hd i).bound S)).trans h

end

theorem bd_diffOp (w : Wt (Λ n)) (i : Fin n) :
    Bd (w * sob 1) w (diffOp i) 1 :=
  bd_dsym id w i

theorem bd_diffOp_sob (s : ℝ) (i : Fin n) :
    Bd (sob (s + 1)) (sob s) (diffOp i) 1 := by
  rw [sob_add]; exact bd_diffOp _ i

theorem Ball.of_diffOp {w : Wt (Λ n)} {x : Arr (Λ n)} {a : ℝ} {b : Fin n → ℝ}
    (hx : Ball w x a) (hd : ∀ i, Ball w (diffOp i x) (b i))
    (hr : 0 ≤ r) (h : a^2 + ∑ i, b i ^ 2 ≤ r^2) :
    Ball (w * sob 1) x r :=
  ball_dsym id hx hd hr h

@[simp] theorem adj_diffOp (i : Fin n) : adj (diffOp i) = -diffOp i :=
  (adj_diagOp (dsym id i)).trans (by rw [star_dsym, map_neg]; rfl)

theorem pair_diffOp (i : Fin n) (x y : Arr (Λ n)) :
    pair (diffOp i x) y = -pair x (diffOp i y) :=
  (pair_diagOp x y (dsym id i)).trans (by
    rw [star_dsym, map_neg, LinearMap.neg_apply, pair_neg_right]; rfl)

theorem bd_vdiffOp (w : Wt (Λ n × I)) (i : Fin n) :
    Bd (w * vsob 1) w (vdiffOp i) 1 :=
  bd_dsym Prod.fst w i

theorem bd_vdiffOp_sob (s : ℝ) (i : Fin n) :
    Bd (vsob (s + 1)) (vsob s) (vdiffOp (I := I) i) 1 := by
  rw [vsob_add]; exact bd_vdiffOp _ i

theorem Ball.of_vdiffOp {w : Wt (Λ n × I)} {x : FSeq n I} {a : ℝ} {b : Fin n → ℝ}
    (hx : Ball w x a) (hd : ∀ i, Ball w (vdiffOp i x) (b i))
    (hr : 0 ≤ r) (h : a^2 + ∑ i, b i ^ 2 ≤ r^2) :
    Ball (w * vsob 1) x r :=
  ball_dsym Prod.fst hx hd hr h

@[simp] theorem adj_vdiffOp (i : Fin n) : adj (vdiffOp (I := I) i) = -vdiffOp i :=
  (adj_diagOp (dsym Prod.fst i)).trans (by rw [star_dsym, map_neg]; rfl)

theorem pair_vdiffOp (i : Fin n) (x y : FSeq n I) :
    pair (vdiffOp i x) y = -pair x (vdiffOp i y) :=
  (pair_diagOp x y (dsym Prod.fst i)).trans (by
    rw [star_dsym, map_neg, LinearMap.neg_apply, pair_neg_right]; rfl)

/-- Symbol of an iterated coordinate derivative. -/
def diffWord (l : List I) (ξ : I → ℝ) : ℂ :=
  (l.map fun i => Complex.I * ξ i).prod

@[simp] theorem diffWord_nil (ξ : I → ℝ) : diffWord [] ξ = 1 := rfl

theorem diffWord_cons (i : I) (l) (ξ) :
    diffWord (i::l) ξ = Complex.I * ξ i * diffWord l ξ := rfl

theorem diffWord_append (l l' : List I) (ξ) :
    diffWord (l ++ l') ξ = diffWord l ξ * diffWord l' ξ := by simp [diffWord]

theorem diffWord_neg (l : List I) (ξ) : diffWord l (-ξ) = conj (diffWord l ξ) := by
  induction l with
  | nil => simp
  | cons i l ih => simp [diffWord_cons, ih]

theorem norm_diffWord [Fintype I] (l : List I) (ξ) : ‖diffWord l ξ‖ ≤ ‖ξ‖ ^ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [diffWord_cons, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      List.length_cons, pow_succ']
    exact mul_le_mul (norm_le_pi_norm ξ i) ih (norm_nonneg _) (norm_nonneg _)

theorem norm_diffWord_le (l : List (Fin n)) (k) :
    ‖diffWord l (freq k)‖ ≤ sob l.length k := by
  rw [sob_nat]
  exact (norm_diffWord _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_brk _) _)

def diffsOp (l : List (Fin n)) : Op (Λ n) (Λ n) :=
  diagOp fun k => diffWord l (freq k)

theorem diffsOp_apply (l : List (Fin n)) (x : Arr (Λ n)) (k) :
    diffsOp l x k = diffWord l (freq k) * x k := rfl

@[simp] theorem diffsOp_nil : diffsOp ([] : List (Fin n)) = (LinearMap.id : Op (Λ n) (Λ n)) := by
  ext; simp [diffsOp_apply]

theorem diffsOp_cons (i : Fin n) (l) :
    diffsOp (i::l) = diffOp i ∘ₗ diffsOp l := by
  ext; simp [diffsOp_apply, diffOp_apply, diffWord_cons, mul_assoc]

theorem bd_diffsOp (w : Wt (Λ n)) (l : List (Fin n)) :
    Bd (w * sob l.length) w (diffsOp l) 1 := by
  refine bd_diagOp zero_le_one fun k => ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (norm_diffWord_le _ _) (w.nonneg k)

theorem bd_diffsOp_sob (s : ℝ) (l : List (Fin n)) :
    Bd (sob (s + l.length)) (sob s) (diffsOp l) 1 := by
  rw [sob_add]; exact bd_diffsOp _ l

def vdiffsOp (l : List (Fin n)) : FOp n I I :=
  diagOp fun k => diffWord l (freq k.1)

theorem vdiffsOp_apply (l : List (Fin n)) (x : FSeq n I) (k) :
    vdiffsOp l x k = diffWord l (freq k.1) * x k := rfl

@[simp] theorem vdiffsOp_nil : vdiffsOp ([] : List (Fin n)) = (LinearMap.id : FOp n I I) := by
  ext; simp [vdiffsOp_apply]

theorem vdiffsOp_cons (i : Fin n) (l) :
    vdiffsOp (I := I) (i::l) = vdiffOp i ∘ₗ vdiffsOp l := by
  ext; simp [vdiffsOp_apply, vdiffOp_apply, diffWord_cons, mul_assoc]

theorem bd_vdiffsOp (w : Wt (Λ n × I)) (l : List (Fin n)) :
    Bd (w * vsob l.length) w (vdiffsOp l) 1 := by
  refine bd_diagOp zero_le_one fun k => ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (norm_diffWord_le _ _) (w.nonneg k)

theorem bd_vdiffsOp_sob (s : ℝ) (l : List (Fin n)) :
    Bd (vsob (s + l.length)) (vsob s) (vdiffsOp (I := I) l) 1 := by
  rw [vsob_add]; exact bd_vdiffsOp _ l

theorem pr_vdiffsOp (l : List (Fin n)) (x : FSeq n I) (j) :
    pr j (vdiffsOp l x) = diffsOp l (pr j x) := rfl

theorem diffOp_comm_scalarK (i : Fin n) (M : Λ n → Λ n → ℂ) :
    diffOp i ∘ₗ scalarK M - scalarK M ∘ₗ diffOp i =
      scalarK (fun k l => Complex.I * freq (k-l) i * M k l) := by
  rw [diffOp, diagOp_comp_scalarK, scalarK_comp_diagOp, ← map_sub]
  congr 1
  funext k l; simp only [Pi.sub_apply, freq_sub, Complex.ofReal_sub]; ring

theorem diffOp_comm_convOp (i : Fin n) (a : Arr (Λ n)) :
    diffOp i ∘ₗ convOp a - convOp a ∘ₗ diffOp i = convOp (diffOp i a) :=
  diffOp_comm_scalarK _ _

theorem diffOp_conv (i : Fin n) (a x : Arr (Λ n)) :
    diffOp i (convOp a x) = convOp (diffOp i a) x + convOp a (diffOp i x) :=
  sub_eq_iff_eq_add.mp (DFunLike.congr_fun (diffOp_comm_convOp i a) x)

theorem vdiffOp_comm_matK [Fintype I] (i : Fin n) (M : Λ n → Λ n → Matrix J I ℂ) :
    vdiffOp i ∘ₗ matK M - matK M ∘ₗ vdiffOp i =
      matK (fun k l => (Complex.I * freq (k-l) i) • M k l) := by
  unfold vdiffOp
  let d : Arr (Λ n) := fun k => Complex.I * freq k i
  rw [diagOp_comp_matK d, matK_comp_diagOp M d, ← map_sub]
  congr 1
  funext k l
  simp only [Pi.sub_apply, d, freq_sub, Complex.ofReal_sub, mul_sub, sub_smul]

/-! ## Phases -/

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

@[simp] theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := by
  rw [cis, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem cis_ne_zero (t : ℝ) : cis t ≠ 0 := Complex.exp_ne_zero _

theorem cis_add (s t : ℝ) : cis (s+t) = cis s * cis t := by
  simp [cis, mul_add, Complex.exp_add]

theorem conj_cis (t : ℝ) : conj (cis t) = cis (-t) := by
  simp [cis, ← Complex.exp_conj]

theorem cis_neg (t : ℝ) : cis (-t) = (cis t)⁻¹ := by simp [cis, Complex.exp_neg]

theorem cis_sub (s t : ℝ) : cis (s-t) = cis s / cis t := by
  rw [sub_eq_add_neg, cis_add, cis_neg, div_eq_mul_inv]

@[simp] theorem cis_neg_mul (t : ℝ) : cis (-t) * cis t = 1 := by simp [← cis_add]

@[simp] theorem cis_mul_neg (t : ℝ) : cis t * cis (-t) = 1 := by simp [← cis_add]

theorem cis_eq_one_iff (t : ℝ) : cis t = 1 ↔ ∃ k : ℤ, t = 2 * π * k := by
  rw [cis, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ?_
  conv_rhs => rw [← Complex.ofReal_inj, ← mul_right_inj' Complex.I_ne_zero]
  push_cast
  ring_nf

theorem cis_period (k : ℤ) : cis (2 * π * k) = 1 :=
  (cis_eq_one_iff _).mpr ⟨k, rfl⟩

theorem cis_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    cis (∑ i ∈ S, f i) = ∏ i ∈ S, cis (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert _ _ h ih => simp [h, cis_add, ih]

variable {k : ℕ∞ω}

theorem contDiff_cis : ContDiff ℝ k cis := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem continuous_cis : Continuous cis := (contDiff_cis (k := 0)).continuous

theorem hasDerivAt_cis (t : ℝ) : HasDerivAt cis (Complex.I * cis t) t := by
  rw [mul_comm]
  have h := ((hasDerivAt_id' t).ofReal_comp.const_mul Complex.I).cexp
  rw [Complex.ofReal_one, mul_one] at h
  exact h

theorem norm_cis_sub_le (s t : ℝ) : ‖cis s - cis t‖ ≤ |s - t| := by
  rw [← Real.norm_eq_abs, ← one_mul ‖s - t‖]
  refine convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hasDerivAt_cis x).differentiableAt) ?_ trivial trivial
  intro x _
  rw [(hasDerivAt_cis x).deriv]
  simp

theorem fderiv_cis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun y => cis (f y)) x v = Complex.I * fderiv ℝ f x v * cis (f x) := by
  change fderiv ℝ (cis ∘ f) x v = _
  rw [((hasDerivAt_cis _).hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  simp
  ring

section
variable [Fintype I]

private def phaseCL (ξ : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => ξ ⬝ᵥ x
    map_add' := fun _ _ => dotProduct_add ..
    map_smul' := fun _ _ => dotProduct_smul ..
  }

theorem contDiff_cis_dot (ξ : I → ℝ) : ContDiff ℝ k (fun x => cis (ξ ⬝ᵥ x)) :=
  contDiff_cis.comp (phaseCL ξ).contDiff

theorem fderiv_cis_dot (ξ x v : I → ℝ) :
    fderiv ℝ (fun y => cis (ξ ⬝ᵥ y)) x v = Complex.I * (ξ ⬝ᵥ v : ℝ) * cis (ξ ⬝ᵥ x) := by
  have h := fderiv_cis ((phaseCL ξ).differentiableAt (x := x)) v
  rw [(phaseCL ξ).fderiv] at h
  exact h

variable [DecidableEq I]

theorem pd_cis (i : I) {f : (I → ℝ) → ℝ} {x} (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => cis (f y)) x = Complex.I * pd i f x * cis (f x) :=
  fderiv_cis hf _

theorem pd_cis_dot (i : I) (ξ x : I → ℝ) :
    pd i (fun y => cis (ξ ⬝ᵥ y)) x = Complex.I * ξ i * cis (ξ ⬝ᵥ x) := by
  rw [pd, fderiv_cis_dot, dotProduct_single, mul_one]

theorem pds_cis_dot (l : List I) (ξ x : I → ℝ) :
    pds l (fun y => cis (ξ ⬝ᵥ y)) x = diffWord l ξ * cis (ξ ⬝ᵥ x) := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    have h := (contDiff_cis_dot (k := 1) ξ).differentiable (by simp) x
    rw [pds_cons, funext ih, pd, fderiv_const_mul h, smul_apply,
      smul_eq_mul, fderiv_cis_dot, dotProduct_single, mul_one, diffWord_cons]
    ring

end

/-! ## Modes -/

@[simp] theorem norm_osc (p : Λ n) (x) : ‖osc p x‖ = 1 := norm_cis _

theorem osc_ne_zero (p : Λ n) (x) : osc p x ≠ 0 := cis_ne_zero _

@[simp] theorem osc_zero (x : V n) : osc 0 x = 1 := by simp [osc]

theorem osc_add (p q : Λ n) (x) : osc (p+q) x = osc p x * osc q x := by
  rw [osc, freq_add, add_dotProduct, cis_add]; rfl

theorem osc_neg (p : Λ n) (x) : osc (-p) x = (osc p x)⁻¹ := by
  rw [osc, freq_neg, neg_dotProduct, cis_neg]; rfl

theorem conj_osc (p : Λ n) (x) : conj (osc p x) = osc (-p) x := by
  simp [osc, conj_cis]

@[simp] theorem osc_neg_mul (p : Λ n) (x) : osc (-p) x * osc p x = 1 := by simp [← osc_add]

@[simp] theorem osc_mul_neg (p : Λ n) (x) : osc p x * osc (-p) x = 1 := by simp [← osc_add]

@[simp] theorem osc_at_zero (p : Λ n) : osc p 0 = 1 := by simp [osc]

theorem osc_at_add (p : Λ n) (x y) : osc p (x+y) = osc p x * osc p y := by
  rw [osc, dotProduct_add, cis_add]; rfl

theorem osc_at_neg (p : Λ n) (x) : osc p (-x) = osc (-p) x := by simp [osc]

@[simp] theorem osc_grid (p q : Λ n) : osc p (grid q) = 1 := by
  rw [osc, dotProduct, cis_sum]
  apply Finset.prod_eq_one
  intro i _
  rw [freq_apply, grid_apply, mul_assoc, ← Int.cast_mul, cis_period]

theorem tper_osc (p : Λ n) : TPer (osc p) := by
  intro x q
  rw [osc_at_add, osc_grid, mul_one]

theorem contDiff_osc (p : Λ n) : ContDiff ℝ k (osc p) := contDiff_cis_dot _

theorem continuous_osc (p : Λ n) : Continuous (osc p) :=
  (contDiff_osc (k := 0) p).continuous

theorem pd_osc (i : Fin n) (p : Λ n) (x) :
    pd i (osc p) x = Complex.I * freq p i * osc p x :=
  pd_cis_dot ..

theorem pds_osc (l : List (Fin n)) (p : Λ n) (x) :
    pds l (osc p) x = diffWord l (freq p) * osc p x :=
  pds_cis_dot ..

/-! ## Reality involution -/

private theorem pair_flip {w : Wt I} {x y : Arr I}
    (hx : Fits w⁻¹ x) (hy : Fits w y) (e : I ≃ I) :
    pair (reindexOp e (star x)) (reindexOp e (star y)) = conj (pair x y) := by
  have h : HasSum (fun i => conj (conj (x i)) * conj (y i)) (conj (pair x y)) := by
    simpa using (hx.hasSum_pair hy).star
  have h' := e.hasSum_iff.mpr h
  rw [pair_def]
  exact (hsum_eq h'.summable).trans h'.tsum_eq

private def vneg : (Λ n × I) ≃ (Λ n × I) :=
  Equiv.prodCongr (Equiv.neg _) (Equiv.refl _)

theorem FinSupp.flip {x : Arr (Λ n)} (hx : FinSupp x) :
    FinSupp (flipConj x) :=
  hx.star.reindex (Equiv.neg _).injective

theorem Ball.flip_of_even {w : Wt (Λ n)} {x} (hx : Ball w x r)
    (hw : ∀ k, w (-k) = w k) :
    Ball w (flipConj x) r := by
  have h := hx.star.reindex (Equiv.neg _).injective
  rw [show w.pull (Equiv.neg _) = w from Wt.ext' hw] at h
  exact h

theorem Ball.flip {x : Arr (Λ n)} (hx : Ball (sob s) x r) :
    Ball (sob s) (flipConj x) r :=
  hx.flip_of_even (fun _ => sob_at_neg ..)

theorem Fits.pair_flipConj {w : Wt (Λ n)} {x y} (hx : Fits w⁻¹ x) (hy : Fits w y) :
    pair (flipConj x) (flipConj y) = conj (pair x y) :=
  pair_flip hx hy (Equiv.neg _)

theorem flipConj_diagOp (d x : Arr (Λ n)) :
    flipConj (diagOp d x) = diagOp (flipConj d) (flipConj x) :=
  funext fun k => map_mul (starRingEnd ℂ) (d (-k)) (x (-k))

theorem flipConj_diffOp (i : Fin n) (x : Arr (Λ n)) :
    flipConj (diffOp i x) = diffOp i (flipConj x) := by
  funext k; simp [flipConj_apply, diffOp_apply]

theorem FinSupp.vflip {x : FSeq n I} (hx : FinSupp x) :
    FinSupp (vflipConj x) :=
  hx.star.reindex vneg.injective

theorem Ball.vflip_of_even {w : Wt (Λ n × I)} {x} (hx : Ball w x r)
    (hw : ∀ k, w (-k.1,k.2) = w k) :
    Ball w (vflipConj x) r := by
  have h := hx.star.reindex vneg.injective
  rw [show w.pull vneg = w from Wt.ext' hw] at h
  exact h

theorem Ball.vflip {x : FSeq n I} (hx : Ball (vsob s) x r) :
    Ball (vsob s) (vflipConj x) r :=
  hx.vflip_of_even (fun _ => sob_at_neg ..)

theorem Fits.pair_vflipConj {w : Wt (Λ n × I)} {x y} (hx : Fits w⁻¹ x) (hy : Fits w y) :
    pair (vflipConj x) (vflipConj y) = conj (pair x y) :=
  pair_flip hx hy vneg

theorem vflipConj_diagOp (d x : FSeq n I) :
    vflipConj (diagOp d x) = diagOp (vflipConj d) (vflipConj x) :=
  funext fun k => map_mul (starRingEnd ℂ) (d (-k.1,k.2)) (x (-k.1,k.2))

theorem vflipConj_vdiffOp (i : Fin n) (x : FSeq n I) :
    vflipConj (vdiffOp i x) = vdiffOp i (vflipConj x) := by
  funext k; simp [vflipConj_apply, vdiffOp_apply]

theorem flipConj_analyze (f : V n → ℂ) : flipConj (analyze f) = analyze (star f) := by
  funext p
  rw [flipConj_apply, analyze_def, analyze_def, starRingEnd_apply, ← hintegral_star]
  refine congrArg (hintegral tvol) (funext fun x => ?_)
  simp [conj_osc]

theorem flipConj_analyze_real (f : V n → ℝ) :
    flipConj (analyze fun x => ↑(f x)) = analyze (fun x => ↑(f x)) := by
  rw [flipConj_analyze]
  exact congrArg analyze (funext fun _ => Complex.conj_ofReal _)

theorem synth_flipConj (a : Arr (Λ n)) : synth (flipConj a) = star (synth a) := by
  funext x
  change _ = conj (synth a x)
  rw [synth_def, synth_def, conj_freqSum, ← freqSum_neg]
  simp [flipConj_apply, conj_osc]

theorem flipConj_mulOp (f : V n → ℂ) (x) :
    flipConj (mulOp f x) = mulOp (star f) (flipConj x) := by
  rw [mulOp_eq, mulOp_eq, flipConj_convOp, flipConj_analyze]

/-! ## Systems -/

theorem vanalyze_apply (f : V n → I → ℂ) (p) :
    vanalyze f p = analyze (fun x => f x p.2) p.1 := rfl

theorem pr_vanalyze (f : V n → I → ℂ) (i) :
    pr i (vanalyze f) = analyze (fun x => f x i) := rfl

theorem vsynth_apply (a : FSeq n I) (x i) : vsynth a x i = synth (pr i a) x := rfl

theorem manalyze_apply (f : V n → Matrix J I ℂ) (p j i) :
    manalyze f p j i = analyze (fun x => f x j i) p := rfl

theorem vflipConj_vanalyze (f : V n → I → ℂ) :
    vflipConj (vanalyze f) = vanalyze (star f) :=
  funext fun p => congrFun (flipConj_analyze (fun x => f x p.2)) p.1

theorem vsynth_vflipConj (a : FSeq n I) :
    vsynth (vflipConj a) = star (vsynth a) :=
  funext fun x => funext fun i => congrFun (synth_flipConj (pr i a)) x

theorem manalyze_conj (f : V n → Matrix J I ℂ) (p) :
    manalyze (fun x => (f x).map conj) p = (manalyze f (-p)).map conj := by
  ext j i
  exact congrFun (flipConj_analyze (fun x => f x j i)).symm p

theorem manalyze_conjTranspose (f : V n → Matrix J I ℂ) (p) :
    manalyze (fun x => (f x).conjTranspose) p = (manalyze f (-p)).conjTranspose := by
  ext i j
  exact congrFun (flipConj_analyze (fun x => f x j i)).symm p

section
variable [Fintype I]

theorem vflipConj_vmulOp (f : V n → Matrix J I ℂ) (a) :
    vflipConj (vmulOp f a) = vmulOp (fun x => (f x).map conj) (vflipConj a) := by
  rw [vmulOp_eq, vmulOp_eq, vflipConj_matK]
  simp only [manalyze_conj, neg_sub_neg, neg_sub]

theorem vflipConj_mmulOp (M : Λ n → Matrix J I ℂ) (a) :
    vflipConj (mmulOp M a) = mmulOp (fun p => (M (-p)).map conj) (vflipConj a) := by
  funext p
  simp [mmulOp_eq, vflipConj_apply, block_apply, diagOp_apply, pr_apply]

private theorem through_sum {X Y : Type} (A : Op X Y) (z : I → ℂ) (f : I → Arr X) (y) :
    A (fun x => ∑ i, z i * f i x) y = ∑ i, z i * A (f i) y := by
  rw [show (fun x => ∑ i, z i * f i x) = ∑ i, z i • f i by ext; simp]
  simp

theorem vanalyze_mulVec (M : Matrix J I ℂ) (f : V n → I → ℂ) :
    vanalyze (fun x => M.mulVec (f x)) = mmulOp (fun _ => M) (vanalyze f) := by
  funext p
  rw [mmulOp_eq, block_apply]
  exact through_sum analyze (M p.2) (fun i x => f x i) p.1

theorem vsynth_mmulOp (M : Matrix J I ℂ) (a : FSeq n I) :
    vsynth (mmulOp (fun _ => M) a) = fun x => M.mulVec (vsynth a x) := by
  funext x j
  rw [vsynth_apply, mmulOp_eq]
  rw [pr_block]
  change synth (∑ i, M j i • pr i a) x = ∑ i, M j i * synth (pr i a) x
  simp

variable {K : Type}

theorem manalyze_mul_left (M : Matrix J I ℂ) (f : V n → Matrix I K ℂ) (p) :
    manalyze (fun x => M * f x) p = M * manalyze f p := by
  ext j k
  exact through_sum analyze (M j) (fun i x => f x i k) p

theorem manalyze_mul_right (f : V n → Matrix J I ℂ) (M : Matrix I K ℂ) (p) :
    manalyze (fun x => f x * M) p = manalyze f p * M := by
  ext j k
  simpa only [Matrix.mul_apply, manalyze_apply, mul_comm] using
    through_sum analyze (fun i => M i k) (fun i x => f x j i) p

theorem mmulOp_comp_vmulOp [Fintype K] (M : Matrix J I ℂ) (f : V n → Matrix I K ℂ) :
    mmulOp (fun _ => M) ∘ₗ vmulOp f = vmulOp (fun x => M * f x) := by
  simp [vmulOp_eq, mmulOp_comp_matK, manalyze_mul_left]

theorem vmulOp_comp_mmulOp [Fintype K] (f : V n → Matrix J I ℂ) (M : Matrix I K ℂ) :
    vmulOp f ∘ₗ mmulOp (fun _ => M) = vmulOp (fun x => f x * M) := by
  simp [vmulOp_eq, matK_comp_mmulOp, manalyze_mul_right]

end

/-! ## Analysis and synthesis -/

theorem analyze_osc_mul (q : Λ n) (f : V n → ℂ) (p) :
    analyze (fun x => osc q x * f x) p = analyze f (p-q) := by
  rw [analyze_def, analyze_def]
  simp only [sub_eq_add_neg, neg_add, neg_neg, osc_add, mul_assoc]

theorem tper_synth (a : Arr (Λ n)) : TPer (synth a) := by
  intro x p; simp [synth_def, osc_at_add]

theorem tper_vsynth (a : FSeq n I) : TPer (vsynth a) :=
  fun x p => funext fun _ => tper_synth _ x p

theorem synth_add (a : Arr (Λ n)) (x y) :
    synth a (x+y) = synth (fun p => osc p y * a p) x := by
  simp only [synth_def, osc_at_add, mul_assoc]

theorem synth_neg (a : Arr (Λ n)) (x) :
    synth a (-x) = synth (fun p => a (-p)) x := by
  rw [synth_def, synth_def, ← freqSum_neg]
  simp [osc_at_neg]

variable {a : Arr (Λ n)}

theorem hasSum_synth (ha : Summable a) (x) :
    HasSum (fun p => osc p x * a p) (synth a x) := by
  have h : Summable (fun p => osc p x * a p) :=
    .of_norm (by simpa using ha.norm)
  rw [synth_def, freqSum_eq h]
  exact h.hasSum

theorem synth_eq (ha : Summable a) (x) :
    synth a x = ∑' p, osc p x * a p :=
  (hasSum_synth ha x).tsum_eq.symm

theorem norm_synth_le (ha : Summable a) (x) : ‖synth a x‖ ≤ ∑' p, ‖a p‖ :=
  (hasSum_synth ha x).norm_le_of_bounded ha.norm.hasSum (by simp)

theorem tendstoUniformly_synth (ha : Summable a) :
    TendstoUniformly (fun S x => ∑ p ∈ S, osc p x * a p) (synth a) atTop := by
  rw [funext (synth_eq ha)]
  exact tendstoUniformly_tsum ha.norm (by simp)

theorem continuous_synth (ha : Summable a) : Continuous (synth a) := by
  rw [funext (synth_eq ha)]
  exact continuous_tsum (fun p => (continuous_osc p).mul continuous_const) ha.norm (by simp)

theorem synth_sum (S : Finset (Λ n)) (h : ∀ p ∉ S, a p = 0) (x) :
    synth a x = ∑ p ∈ S, osc p x * a p := by
  rw [synth_def]
  exact freqSum_eq_of_hasSum (hasSum_sum_of_ne_finset_zero fun p hp => by rw [h p hp, mul_zero])

theorem synth_unit (p : Λ n) : synth (unit p) = osc p := by
  funext x; rw [synth_sum {p}] <;> simp [unit_apply]

theorem synth_proj (S : Finset (Λ n)) (a) (x) :
    synth (projOp S a) x = ∑ p ∈ S, osc p x * a p := by
  rw [synth_sum S]
  · exact Finset.sum_congr rfl fun p hp => by simp [projOp_apply, hp]
  · intro p hp; simp [projOp_apply, hp]

theorem summable_pr {b : Arr (I × J)} (hb : Summable b) (j) : Summable (pr j b) :=
  hb.comp_injective (i := fun i => (i,j)) (fun _ _ h => congrArg Prod.fst h)

theorem hasSum_vsynth {b : FSeq n I} (hb : Summable b) (x) :
    HasSum (fun p => osc p x • vecAt p b) (vsynth b x) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [Finset.sum_apply]
  exact hasSum_synth (summable_pr hb i) x

theorem continuous_vsynth {b : FSeq n I} (hb : Summable b) : Continuous (vsynth b) :=
  continuous_pi fun i => continuous_synth (summable_pr hb i)

variable {f : V n → ℂ}

theorem integrable_osc_mul {μ : Measure (V n)} (hf : Integrable f μ) (p) :
    Integrable (fun x => osc p x * f x) μ :=
  hf.bdd_mul (continuous_osc p).aestronglyMeasurable (c := 1) (by simp)

theorem analyze_eq (hf : Integrable f tvol) (p) :
    analyze f p = ∫ x, osc (-p) x * f x ∂tvol := by
  rw [analyze_def, hintegral_eq tvol (integrable_osc_mul hf _)]

theorem norm_analyze_le (hf : Integrable f tvol) (p) :
    ‖analyze f p‖ ≤ ∫ x, ‖f x‖ ∂tvol := by
  rw [analyze_eq hf]
  apply (norm_integral_le_integral_norm _).trans
  simp

/-! ## Embedding into absolutely summable sequences -/

section
variable {w : Wt I} {x : Arr I}

theorem Fits.summable (hx : Fits w x) (hw : Fits w⁻¹ 1) : Summable x :=
  .of_norm (by simpa using hw.summable_mul hx)

theorem Ball.l1 (hx : Ball w x r) (hw : Ball w⁻¹ 1 s) :
    ∑' i, ‖x i‖ ≤ s * r := by
  simpa using hw.tsum_mul_le hx

/-- Pointwise convergence on high weighted balls implies ℓ¹ convergence.
Test the (pointwise weakly null) absolute difference against `1`. -/
theorem tendsto_l1 {α : Type*} {l : Filter α} {y : α → Arr I}
    (hw : Fits w⁻¹ 1) (hy : Tendsto y l (𝓝 x)) (hb : ∀ᶠ i in l, Ball w (y i) r) :
    Tendsto (fun i => ∑' j, ‖x j - y i j‖) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hx := Ball.of_tendsto hy hb
  let g (i) : Arr I := fun j => (‖x j - y i j‖ : ℝ)
  have hg : Tendsto g l (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    simpa using (((tendsto_pi_nhds.mp hy) j).const_sub (x j)).norm.ofReal
  have hgb : ∀ᶠ i in l, Ball w (g i) (r+r) := by
    filter_upwards [hb] with i hi
    exact (hx.sub hi).of_le (by simp [g])
  have h := (Complex.continuous_re.tendsto _).comp (hw.tendsto_pair hg hgb)
  rw [pair_zero_right, Complex.zero_re] at h
  apply h.congr'
  filter_upwards [hgb] with i hi
  have hh := hw.hasSum_pair hi.fits
  rw [Function.comp_apply, ← hh.tsum_eq]
  simp [g, ← Complex.ofReal_tsum]

end

theorem Ball.synth_le {w : Wt (Λ n)} (ha : Ball w a r) (hw : Ball w⁻¹ 1 s) (x) :
    ‖synth a x‖ ≤ s * r :=
  (norm_synth_le (ha.fits.summable hw.fits) x).trans (ha.l1 hw)

theorem synth_uniform {w : Wt (Λ n)} {α : Type*} {l : Filter α} {b : α → Arr (Λ n)}
    (hw : Fits w⁻¹ 1) (h : Tendsto b l (𝓝 a)) (hb : ∀ᶠ i in l, Ball w (b i) r) :
    TendstoUniformly (fun i => synth (b i)) (synth a) l := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  rcases l.eq_or_neBot with rfl | hl
  · simp
  have ha := Ball.of_tendsto h hb
  filter_upwards [hb, (tendsto_l1 hw h hb).eventually (gt_mem_nhds hε)] with i hi hεi
  intro x
  rw [dist_eq_norm, ← Pi.sub_apply, ← map_sub]
  exact (norm_synth_le ((ha.sub hi).fits.summable hw) x).trans_lt hεi

def embedC (n : ℕ) (s : ℝ) : ℝ := Real.sqrt (radialC n (-s + -s))

theorem embedC_nonneg (n : ℕ) (s : ℝ) : 0 ≤ embedC n s := Real.sqrt_nonneg _

theorem ball_one_sob (h : (n : ℝ) / 2 < s) :
    Ball (sob (n := n) s)⁻¹ 1 (embedC n s) := by
  refine ⟨embedC_nonneg .., fun S => ?_⟩
  rw [embedC, Real.sq_sqrt (radialC_nonneg ..), ← sob_neg]
  simpa [sq, sob_add] using
    sum_sob_le (by linarith only [h] : -s + -s < -(n : ℝ)) S

theorem fits_one_sob (h : (n : ℝ) / 2 < s) : Fits (sob (n := n) s)⁻¹ 1 :=
  (ball_one_sob h).fits

theorem fits_one_vsob [Finite I] (h : (n : ℝ) / 2 < s) :
    Fits (vsob (n := n) (I := I) s)⁻¹ 1 := by
  change Fits ((sob s)⁻¹).fiber _
  exact fits_fiber_iff.mpr fun _ => fits_one_sob h

theorem Fits.summable_sob (ha : Fits (sob s) a) (h : (n : ℝ) / 2 < s) :
    Summable a := ha.summable (fits_one_sob h)

theorem Fits.summable_vsob [Finite I] {b : FSeq n I} (hb : Fits (vsob s) b)
    (h : (n : ℝ) / 2 < s) : Summable b :=
  hb.summable (fits_one_vsob h)

theorem Ball.sum_l1 {w : Wt I} {x : Arr I} (hx : Ball w x r) (S : Finset I) :
    ∑ i ∈ S, ‖x i‖ ≤ √(∑ i ∈ S, (w i)⁻¹ ^ 2) * r := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hx.sqrt_le S) (Real.sqrt_nonneg _))
  simpa [← mul_assoc, inv_mul_cancel₀ (w.ne_zero _)] using
    Real.sum_mul_le_sqrt_mul_sqrt S (fun i => (w i)⁻¹) (fun i => w i * ‖x i‖)

theorem Ball.sum_l1_one {x : Arr I} (hx : Ball 1 x r) (S : Finset I) :
    ∑ i ∈ S, ‖x i‖ ≤ √S.card * r := by simpa using hx.sum_l1 S

theorem Ball.synth_finite (ha : Ball 1 a r) (S : Finset (Λ n))
    (h : ∀ p ∉ S, a p = 0) (x) :
    ‖synth a x‖ ≤ √S.card * r := by
  rw [synth_sum S h]
  apply (norm_sum_le ..).trans
  simpa using ha.sum_l1_one S

theorem Ball.synth_band (ha : Ball 1 a r) {R : ℝ} (hR : 1 ≤ R)
    (h : ∀ p, a p ≠ 0 → ‖freq p‖ ≤ R) (x) :
    ‖synth a x‖ ≤ (2 * R) ^ ((n : ℝ) / 2) * r := by
  have hs : ∀ p ∉ freqBall n R, a p = 0 :=
    fun _ hp => not_not.mp (fun hn => hp (mem_freqBall.mpr (h _ hn)))
  apply (ha.synth_finite _ hs x).trans
  rw [div_eq_mul_one_div, Real.rpow_natCast_mul (by linarith), ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (card_freqBall_le' hR)) ha.nonneg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
