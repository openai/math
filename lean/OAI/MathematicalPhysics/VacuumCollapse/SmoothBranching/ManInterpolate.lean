module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Interpolating convergence

A `TendsCAt` test especially for limits of iterative constructions (in Hb).
We prove it for Banach targets, arbitrary normed-space domains. We assume:

* finite-order `TendsCAt` at each finite stage;
* uniform bounds through one extra derivative;
* uniform convergence of values as the number of stages goes to infinity.

Then we still have `TendsCAt` at the limit. The proof uses first differences
to bound derivatives and induction on order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Filter Metric Set
open scoped ContDiff Topology

namespace Interpolate

universe u v
variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {r M : ℝ} {x : E} {k : ℕ}

private def Modulus (N : ℝ → Set ℕ) : Prop := ∀ ε, 0 < ε → N ε ∈ atTop

private structure Approx (k : ℕ) (x : E) (r M : ℝ) (N : ℝ → Set ℕ)
    (a : ℕ → E → F) (f : E → F) : Prop where
  cd n y : y ∈ ball x r → ContDiffAt ℝ (k + 1) (a n) y
  bound n y : y ∈ ball x r → jnorm (k + 1) (a n) y ≤ M
  close ε : 0 < ε → ∀ n ∈ N ε, ∀ y ∈ ball x r, dist (a n y) (f y) ≤ ε

variable {N : ℝ → Set ℕ} {a : ℕ → E → F} {f : E → F}

private lemma Approx.uniform (h : Approx k x r M N a f) (hN : Modulus N) :
    TendstoUniformlyOn a f atTop (ball x r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hN _ (half_pos hε)] with n hn y hy
  rw [dist_comm]
  exact (h.close _ (half_pos hε) n hn y hy).trans_lt (half_lt_self hε)

private lemma Approx.cont (h : Approx k x r M N a f) (hN : Modulus N) :
    ∀ y ∈ ball x r, ContinuousAt f y := fun _ hy =>
  ((h.uniform hN).continuousOn (Eventually.of_forall (fun n y hy =>
    (h.cd n y hy).continuousAt.continuousWithinAt)).frequently).continuousAt
    (isOpen_ball.mem_nhds hy)

private lemma Approx.diff (h : Approx k x r M N a f) (n : ℕ) (y : E) (hy : y ∈ ball x r) :
    DifferentiableAt ℝ (a n) y :=
  (h.cd n y hy).differentiableAt (by simp)

private lemma Approx.gradLip (h : Approx (k + 1) x r M N a f) (n : ℕ) {y z : E}
    (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    ‖fderiv ℝ (a n) z - fderiv ℝ (a n) y‖ ≤ M * ‖z - y‖ := by
  refine (convex_ball ..).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ hy hz
  · intro w hw
    exact ((h.cd n w hw).fderiv_right le_rfl).differentiableAt (by simp)
  · exact fun w hw => (fderiv_le_jnorm (Nat.succ_pos k)).trans
      (jnorm_fderiv_le.trans (h.bound n w hw))

private lemma Approx.cauchy_aux (h : Approx (k + 1) x r M N a f) (hM : 0 < M)
    {ε t : ℝ} (he : 0 < ε) (ht : 0 < t) (htr : t ≤ r / 2) (htM : M * t ≤ ε / 4)
    {m n : ℕ} (hm : m ∈ N (t * ε / 8)) (hn : n ∈ N (t * ε / 8))
    {y : E} (hy : y ∈ ball x (r / 2)) :
    dist (fderiv ℝ (a m) y) (fderiv ℝ (a n) y) ≤ ε := by
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm he.le
  intro v hv
  let z := y + t • v
  have hzy : z - y = t • v := add_sub_cancel_left _ _
  have hlen : ‖z - y‖ = t := by rw [hzy, norm_smul, Real.norm_of_nonneg ht.le, hv, mul_one]
  have hz : z ∈ closedBall y t := by rw [mem_closedBall, dist_eq_norm, hlen]
  have hy' : y ∈ closedBall y t := mem_closedBall_self ht.le
  have sub : closedBall y t ⊆ ball x r :=
    closedBall_subset_ball' (by linarith only [htr, mem_ball.mp hy])
  have key (j : ℕ) (hj : j ∈ N (t * ε / 8)) :
      dist (fderiv ℝ (a j) y (z - y)) (f z - f y) ≤ t * ε / 2 := by
    refine (dist_triangle _ (a j z - a j y) _).trans ?_
    have hp := h.close _ (by positivity) j hj
    calc
      _ ≤ M * t * ‖z - y‖ + (t * ε / 8 + t * ε / 8) := by
        refine add_le_add ?_ ((dist_sub_sub_le ..).trans
          (add_le_add (hp z (sub hz)) (hp y (sub hy'))))
        rw [dist_comm, dist_eq_norm]
        refine (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le'
          (fun w hw => h.diff j w (sub hw)) ?_ hy' hz
        intro w hw
        have hwx := sub hw
        rw [mem_closedBall, dist_eq_norm] at hw
        exact (h.gradLip j (sub hy') hwx).trans (mul_le_mul_of_nonneg_left hw hM.le)
      _ ≤ _ := by rw [hlen]; linarith only [mul_le_mul_of_nonneg_right htM ht.le]
  apply le_of_mul_le_mul_left _ ht
  rw [← Real.norm_of_nonneg ht.le, ← norm_smul, ← map_smul, ← hzy,
    sub_apply, ← dist_eq_norm]
  exact (dist_triangle_right ..).trans ((add_le_add (key m hm) (key n hn)).trans
    (by rw [Real.norm_of_nonneg ht.le, add_halves]))

private noncomputable def step (r M : ℝ) (N : ℝ → Set ℕ) (ε : ℝ) : Set ℕ :=
  N (min (r / 2) (ε / 4 / M) * ε / 8)

private lemma Modulus.step (hN : Modulus N) (hr : 0 < r) (hM : 0 < M) :
    Modulus (step r M N) :=
  fun ε he => hN _ (by positivity)

private lemma Approx.cauchy (h : Approx (k + 1) x r M N a f) (hr : 0 < r) (hM : 0 < M)
    {ε : ℝ} (he : 0 < ε) {m n : ℕ} (hm : m ∈ step r M N ε) (hn : n ∈ step r M N ε)
    {y : E} (hy : y ∈ ball x (r / 2)) :
    dist (fderiv ℝ (a m) y) (fderiv ℝ (a n) y) ≤ ε := by
  unfold step at hm hn
  exact h.cauchy_aux hM he (by positivity) (min_le_left ..)
    ((le_div_iff₀' hM).mp (min_le_right ..)) hm hn hy

private lemma Approx.reduce [CompleteSpace F] (h : Approx (k + 1) x r M N a f)
    (hr : 0 < r) (hM : 0 < M) (hN : Modulus N) :
    (∀ y ∈ ball x (r / 2), DifferentiableAt ℝ f y) ∧
    Approx k x (r / 2) M (step r M N) (fun n => fderiv ℝ (a n)) (fderiv ℝ f) := by
  have hN' := hN.step hr hM
  let D n := fderiv ℝ (a n)
  let g y := limUnder atTop (fun n => D n y)
  have sub : ball x (r / 2) ⊆ ball x r := ball_subset_ball (half_lt_self hr).le
  have hu : TendstoUniformlyOn D g atTop (ball x (r / 2)) := by
    have hc : UniformCauchySeqOn D atTop (ball x (r / 2)) := by
      refine Metric.uniformCauchySeqOn_iff.mpr fun ε he => ?_
      obtain ⟨i, hi⟩ := mem_atTop_sets.mp (hN' _ (half_pos he))
      exact ⟨i, fun _ hm _ hn _ hy =>
        (h.cauchy hr hM (half_pos he) (hi _ hm) (hi _ hn) hy).trans_lt (half_lt_self he)⟩
    exact hc.tendstoUniformlyOn_of_tendsto (fun _ hy => (hc.cauchy_map hy).le_nhds_lim)
  have hd (y) (hy : y ∈ ball x (r / 2)) : HasFDerivAt f (g y) y :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hu
      (fun n z hz => (h.diff n z (sub hz)).hasFDerivAt)
      (fun _ hz => (h.uniform hN).tendsto_at (sub hz)) hy
  refine ⟨fun y hy => (hd y hy).differentiableAt, ?_, ?_, ?_⟩
  · exact fun n y hy => (h.cd n y (sub hy)).fderiv_right (by simp)
  · exact fun n y hy => jnorm_fderiv_le.trans (h.bound n y (sub hy))
  · intro ε he m hm y hy
    rw [(hd y hy).fderiv]
    refine le_of_tendsto (tendsto_const_nhds.dist (hu.tendsto_at hy)) ?_
    filter_upwards [hN' _ he] with _ hn
    exact h.cauchy hr hM he hm hn hy

variable {I : Type*} {l : Filter I}

private lemma values {b : I → ℕ → E → F} {g : I → E → F}
    (hr : 0 < r) (hN : Modulus N)
    (hf : Approx k x r M N a f) (hg : ∀ᶠ i in l, Approx k x r M N (b i) (g i))
    (ht : ∀ n, TendsCAt k l (fun i => b i n) (a n) x) :
    Tendsto (fun z => g z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨n, hn⟩ := Filter.nonempty_of_mem (hN _ he')
  filter_upwards [tendsto_fst.eventually hg, tendsto_snd (ball_mem_nhds x hr),
    Metric.tendsto_nhds.mp (ht n).tendsto _ he'] with z hi hy h
  refine (dist_triangle4 _ (b z.1 n z.2) (a n x) _).trans_lt ?_
  rw [dist_comm]
  linarith only [hi.close _ he' n hn _ hy, h, hf.close _ he' n hn _ (mem_ball_self hr)]

private def Goal (l : Filter I) (x : E) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) : Prop :=
  ∀ ⦃r M N⦄ {a : ℕ → E → F} {f} {b : I → ℕ → E → F} {g : I → E → F},
    0 < r → 0 < M → Modulus N →
    Approx k x r M N a f → (∀ᶠ i in l, Approx k x r M N (b i) (g i)) →
    (∀ n, TendsCAt k l (fun i => b i n) (a n) x) → TendsCAt k l g f x

private lemma zero : Goal l x F 0 := by
  intro r M N a f b g hr _ hN hf hg ht
  rw [Nat.cast_zero]
  refine .zero (values hr hN hf hg ht) ?_ ?_
  · filter_upwards [tendsto_fst.eventually hg, tendsto_snd (ball_mem_nhds x hr)]
      with _ hi hy using hi.cont hN _ hy
  · filter_upwards [ball_mem_nhds x hr] with _ hy using hf.cont hN _ hy

private lemma succ [CompleteSpace F] (ih : Goal l x (E →L[ℝ] F) k) :
    Goal l x F (k + 1) := by
  intro r M N a f b g hr hM hN hf hg ht
  have hb := ball_mem_nhds x (half_pos hr)
  rw [Nat.cast_add, Nat.cast_one]
  refine .succ (values hr hN hf hg ht) ?_ ?_ ?_
  · filter_upwards [tendsto_fst.eventually hg, tendsto_snd hb]
      with _ hi hy using (hi.reduce hr hM hN).1 _ hy
  · filter_upwards [hb] with _ hy using (hf.reduce hr hM hN).1 _ hy
  · exact ih (half_pos hr) hM (hN.step hr hM) (hf.reduce hr hM hN).2
      (hg.mono fun _ hi => (hi.reduce hr hM hN).2)
      (fun n => (ht n).fderiv_right (by simp))

private lemma main [CompleteSpace F] : Goal l x F k := by
  have aux (n : ℕ) (G : Type (max u v)) [NormedAddCommGroup G] [NormedSpace ℝ G]
      [CompleteSpace G] : Goal l x G n := by
    induction n generalizing G with
    | zero => exact zero
    | succ _ ih => exact succ (ih _)
  cases k with
  | zero => exact zero
  | succ _ => exact succ (aux _ _)

public section

/-- Estimates at one point, used for `TendsCAt.interpolate`. -/
structure Test (k : ℕ) (M : ℝ) (rate : ℕ → ℝ)
    (a : ℕ → E → F) (f : E → F) (y : E) : Prop where
  cd n : ContDiffAt ℝ (k + 1) (a n) y
  bound n : jnorm (k + 1) (a n) y ≤ M
  close n : dist (a n y) (f y) ≤ rate n

private lemma test_approx {rate} (h : ∀ y ∈ ball x r, Test k M rate a f y) :
    Approx k x r (max 1 M) (fun ε => {n | rate n < ε}) a f where
  cd n y hy := (h y hy).cd n
  bound n y hy := ((h y hy).bound n).trans (le_max_right ..)
  close _ _ n hn y hy := ((h y hy).close n).trans (le_of_lt hn)

/-- `TendsCAt` at the limit of approximations. At each finite stage (`a n, b i n`)
assume `TendsCAt` and additionally, uniformly in stage:

* local bounds through one extra derivative;
* convergence of values as stage increases (`rate n` bounds the distance to limit). -/
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.interpolate [CompleteSpace F]
    {b : I → ℕ → E → F} {g : I → E → F} {rate : ℕ → ℝ}
    (ht : ∀ n, TendsCAt k l (fun i => b i n) (a n) x)
    (hrate : Tendsto rate atTop (𝓝 0))
    (hf : ∀ᶠ y in 𝓝 x, Test k M rate a f y)
    (hg : ∀ᶠ z in l ×ˢ 𝓝 x, Test k M rate (b z.1) (g z.1) z.2) :
    TendsCAt k l g f x := by
  obtain ⟨_, hu, _, hv, huv⟩ := eventually_prod_iff.mp hg
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hf.and hv)
  refine main hr (show 0 < max 1 M by positivity) ?_
    (test_approx (fun _ hy => (h hy).1)) ?_ ht
  · exact fun _ he => hrate (gt_mem_nhds he)
  · exact hu.mono fun _ hi => test_approx (fun _ hy => huv hi (h hy).2)

end
end Interpolate

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
