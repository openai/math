module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Estimates at infinite scales

For the growth lower bound of P9. We work at one infinite member of
a sequence of approximation data (use an ultrafilter). In particular
the statements "every choice" may include choices not definable from
the input.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Positive.Growth

open Real Filter Topology

abbrev U : Filter ℕ := hyperfilter ℕ

/-- Infinite scale. -/
structure Scale where
  val : ℕ → ℝ
  top : Tendsto val U atTop

namespace Scale

instance : CoeFun Scale (fun _ => ℕ → ℝ) := ⟨val⟩

/-- Upper little-o bound (used also for signed quantities). -/
def Low (B : Scale) (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in U, a j ≤ ε * B j

/-- Bounded by exponentials with infinitesimal exponent. -/
def Slow (B : Scale) {R : Type*} [Norm R] (x : ℕ → R) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in U, ‖x j‖ ≤ exp (ε * B j)

/-- Exponentially decaying. -/
def Tiny (B : Scale) {R : Type*} [Norm R] (x : ℕ → R) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in U, ‖x j‖ ≤ exp (-(ε * B j))

variable {B : Scale} {a b : ℕ → ℝ}

theorem low_const (B : Scale) (c : ℝ) : B.Low (fun _ => c) :=
  fun _ he => (B.top.const_mul_atTop he).eventually (eventually_ge_atTop c)

theorem Low.mono (h : B.Low b) (e : ∀ᶠ j in U, a j ≤ b j) : B.Low a := by
  intro ε he
  filter_upwards [e, h ε he] with j hj h' using le_trans hj h'

theorem Low.add (h : B.Low a) (k : B.Low b) : B.Low (fun j => a j + b j) := by
  intro ε he
  filter_upwards [h _ (half_pos he), k _ (half_pos he)] with j hj kj
  linarith

theorem Low.max (h : B.Low a) (k : B.Low b) : B.Low (fun j => max (a j) (b j)) := by
  intro ε he
  filter_upwards [h ε he, k ε he] with j hj kj using max_le hj kj

theorem Low.mul (h : B.Low a) {c : ℝ} (hc : 0 ≤ c) : B.Low (fun j => c * a j) := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa only [zero_mul] using B.low_const 0
  intro ε he
  filter_upwards [h (ε / c) (div_pos he hc)] with j hj
  apply (mul_le_mul_of_nonneg_left hj hc.le).trans
  rw [← mul_assoc, mul_div_cancel₀ ε hc.ne']

theorem low_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i, B.Low (f i)) : B.Low (fun j => ∑ i ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.low_const 0
  | @insert i s hi ih => simpa [hi] using (hf i).add ih

section Norm

variable {R S : Type*} [Norm R] [Norm S] {x : ℕ → R} {y : ℕ → S}

theorem slow_const (B : Scale) (r : R) : B.Slow (fun _ => r) :=
  fun _ he => (tendsto_exp_atTop.comp (B.top.const_mul_atTop he)).eventually
    (eventually_ge_atTop ‖r‖)

theorem Low.slow (h : B.Low a) : B.Slow (fun j => exp (a j)) := by
  intro ε he
  filter_upwards [h ε he] with j hj
  simpa using exp_le_exp.mpr hj

theorem Slow.mono (h : B.Slow x) (e : ∀ᶠ j in U, ‖y j‖ ≤ ‖x j‖) : B.Slow y := by
  intro ε he
  filter_upwards [e, h ε he] with j hj h' using le_trans hj h'

theorem Slow.congr (h : B.Slow x) {z : ℕ → R} (e : x =ᶠ[U] z) : B.Slow z :=
  h.mono (e.mono fun _ h => le_of_eq (congrArg _ h.symm))

theorem Tiny.mono (h : B.Tiny x) (e : ∀ᶠ j in U, ‖y j‖ ≤ ‖x j‖) : B.Tiny y := by
  obtain ⟨ε, he, h⟩ := h
  refine ⟨ε, he, ?_⟩
  filter_upwards [e, h] with j hj h' using le_trans hj h'

theorem Tiny.congr (h : B.Tiny x) {z : ℕ → R} (e : x =ᶠ[U] z) : B.Tiny z :=
  h.mono (e.mono fun _ h => le_of_eq (congrArg _ h.symm))

end Norm

section Add

variable {R : Type*} [SeminormedAddCommGroup R] {x y : ℕ → R}

theorem Slow.neg (h : B.Slow x) : B.Slow (fun j => -x j) :=
  h.mono (Eventually.of_forall fun _ => (norm_neg _).le)

private theorem double {u v : ℝ} (h : 2 ≤ exp (v - u)) :
    exp u + exp u ≤ exp v := by
  rwa [← two_mul, ← le_div_iff₀ (exp_pos u), ← exp_sub]

theorem Slow.add (h : B.Slow x) (k : B.Slow y) : B.Slow (fun j => x j + y j) := by
  intro ε he
  filter_upwards [h _ (half_pos he), k _ (half_pos he),
      B.low_const (log 2) _ (half_pos he)] with j hj kj dj
  refine (norm_add_le ..).trans ((add_le_add hj kj).trans (double ?_))
  apply (log_le_iff_le_exp (by norm_num)).mp
  linarith

theorem tiny_zero (B : Scale) (S : Type*) [SeminormedAddCommGroup S] :
    B.Tiny (fun _ => (0 : S)) :=
  ⟨1, one_pos, Eventually.of_forall fun _ => (norm_zero.trans_le (exp_pos _).le)⟩

theorem Tiny.add (h : B.Tiny x) (k : B.Tiny y) : B.Tiny (fun j => x j + y j) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := k
  have he := half_pos (lt_min ha hb)
  refine ⟨_, he, ?_⟩
  filter_upwards [h, k, B.top.eventually (eventually_ge_atTop 0),
      B.low_const (log 2) _ he] with j hj kj bj dj
  have hx := hj.trans (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_left a b) bj)))
  have hy := kj.trans (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_right a b) bj)))
  refine (norm_add_le ..).trans ((add_le_add hx hy).trans (double ?_))
  apply (log_le_iff_le_exp (by norm_num)).mp
  linarith

theorem Tiny.limit (h : B.Tiny x) : Tendsto x U (𝓝 0) := by
  obtain ⟨ε, he, h⟩ := h
  exact squeeze_zero_norm' h (tendsto_exp_neg_atTop_nhds_zero.comp (B.top.const_mul_atTop he))

end Add

section Mul

variable {R : Type*} [SeminormedRing R] {x y : ℕ → R}

theorem Slow.mul (h : B.Slow x) (k : B.Slow y) : B.Slow (fun j => x j * y j) := by
  intro ε he
  filter_upwards [h _ (half_pos he), k _ (half_pos he)] with j hj kj
  refine (norm_mul_le ..).trans
    ((mul_le_mul hj kj (norm_nonneg _) (exp_pos _).le).trans ?_)
  rw [← exp_add, ← add_mul, add_halves]

theorem Slow.mul_tiny (h : B.Slow x) (k : B.Tiny y) : B.Tiny (fun j => x j * y j) := by
  obtain ⟨ε, he, k⟩ := k
  refine ⟨_, half_pos he, ?_⟩
  filter_upwards [h _ (half_pos he), k] with j hj kj
  refine (norm_mul_le ..).trans
    ((mul_le_mul hj kj (norm_nonneg _) (exp_pos _).le).trans ?_)
  rw [← exp_add, exp_le_exp]
  linarith

end Mul

theorem slow_iff_low {R : Type*} [Norm R] {x : ℕ → R} :
    B.Slow x ↔ B.Low (fun j => log (max ‖x j‖ 1)) := by
  have h (j) : 0 < max ‖x j‖ 1 := lt_of_lt_of_le one_pos (le_max_right ..)
  constructor
  · intro hx ε he
    filter_upwards [hx ε he, B.top.eventually (eventually_ge_atTop 0)] with j hj bj
    exact (log_le_iff_le_exp (h j)).mpr (max_le hj (one_le_exp (mul_nonneg he.le bj)))
  · intro hx ε he
    filter_upwards [hx ε he] with j hj
    exact (le_max_left ..).trans ((log_le_iff_le_exp (h j)).mp hj)

theorem interpolate {A : ℕ → ℝ} (h : B.Low A) (ha : ∀ j, 1 ≤ A j) :
    ∃ D : Scale, B.Low D ∧ D.Low A := by
  let d (j) := √(A j * B j)
  have hd : Tendsto d U atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_mono' U (by
      filter_upwards [B.top.eventually (eventually_ge_atTop 0)] with j hj
      exact le_mul_of_one_le_left hj (ha j)) B.top)
  refine ⟨⟨d, hd⟩, ?_, ?_⟩
  · intro ε he
    filter_upwards [h (ε ^ 2) (by positivity),
      B.top.eventually (eventually_ge_atTop 0)] with j hj bj
    refine sqrt_le_iff.mpr ⟨mul_nonneg he.le bj, ?_⟩
    rw [mul_pow, sq (B j), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hj bj
  · intro ε he
    filter_upwards [h (ε ^ 2) (by positivity),
      B.top.eventually (eventually_ge_atTop 0)] with j hj bj
    change A j ≤ ε * √(A j * B j)
    have aj := zero_le_one.trans (ha j)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (mul_nonneg aj bj), mul_left_comm, sq (A j)]
    exact mul_le_mul_of_nonneg_left hj aj

/-- Select a smaller scale which still dominates all the given sequences. -/
theorem interpolate_slow {R I : Type*} [Norm R] [Fintype I] {x : I → ℕ → R}
    (ha : B.Low a) (hx : ∀ i, B.Slow (x i)) :
    ∃ D : Scale, B.Low D ∧ D.Low a ∧ ∀ i, D.Slow (x i) := by
  let f (i : I) j := log (max ‖x i j‖ 1)
  let A (j) := max (max (a j) (∑ i, f i j)) 1
  have h : B.Low A :=
    (ha.max (low_sum _ fun i => slow_iff_low.mp (hx i))).max (B.low_const 1)
  obtain ⟨D, d, k⟩ := interpolate h (fun _ => le_max_right ..)
  refine ⟨D, d, k.mono (Eventually.of_forall fun _ =>
    (le_max_left ..).trans (le_max_left ..)), fun i => slow_iff_low.mpr ?_⟩
  apply k.mono
  apply Eventually.of_forall
  intro j
  have e : f i j ≤ ∑ i, f i j :=
    Finset.single_le_sum (f := fun i => f i j) (fun _ _ => log_nonneg (le_max_right ..))
      (Finset.mem_univ i)
  exact e.trans ((le_max_right ..).trans (le_max_left ..))

end Scale
end OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
