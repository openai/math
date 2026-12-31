module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.PinDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Stable.SmoothStable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlow

/-!
# Exponential lemma (Ik1)

Under the abstract step-map hypotheses `PinSystem`, orbits converge
**to each other** exponentially in backwards time. Moreover, at each
sufficiently deep seam all states in the prescribed family lie on one
smooth two-dimensional graph (`PinSystem.graph`).

The exponential estimate uses achronality through the `achronal`
hypothesis: in differences of states the central component can't
dominate. Thus if the contracting component doesn't realize the norm,
the expanding one does. In that case, using linear approximation,
we obtain (`coneStep`):

* The full norm can't decrease in one step, since otherwise
  applying the bound for the inverse in the expanding component
  would show that component didn't initially realize the norm.
* On the other hand, the contracting component after one step is
  bounded by `r` times the initial norm, where `r < 1`.
* Thus, this condition would propagate as the index increases, a
  contradiction as differences must eventually be arbitrarily
  small by collapse.

So the contracting component always realizes the norm and we get
exponential contraction with factor `r` (`exponential`).

For the graph conclusion we use the weighted contraction argument
from `SmoothStable`. The fixed-point iteration there uses the one-step
operator in each component (with a boundary value in the contracting
component), rather than inverting a linear difference operator by
summing series. As in the manuscript, exponential weights both turn
the neutral linear action into an expanding one and absorb
subexponential growth of higher derivatives. More precisely, in
`Stable.weighted_graph` we:

* Rescale displacements from a fixed reference orbit, dividing by
  `r ^ n`. This divides the leading linear action by `r`, giving
  a hyperbolic map because we took `r` strictly larger than the
  linear contraction factor.
* Solve the orbit equations for these rescaled maps in the space
  of bounded sequences with the sup norm (see `Stable`). Varying
  the initial value in the contracting component we get the graph
  by projecting to the initial state.
* Obtain smoothness by the inverse function theorem and uniform
  derivative bounds for the rescaled maps: at second order or
  higher, after rescaling we gain at least one power of `r ^ n`.

Here we apply the theorem: `higher` obtains the derivative bounds it
needs from `PinSystem.slow`; `exponential` guarantees all the orbits
of interest are captured.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.PinSystem

set_option autoImplicit false

open Filter Metric
open scoped ContDiff Topology

open Extensions

variable {step : ℕ → QPX → QPX} {S : ℕ → Set QPX}

lemma tails {p : ℕ → Prop} (h : ∀ᶠ k in atTop, p k) :
    ∀ᶠ k in atTop, ∀ n, p (k + n) := by
  filter_upwards [eventually_forall_ge_atTop.mpr h] with k hk n
  exact hk _ (Nat.le_add_right ..)

structure Orbit (step : ℕ → QPX → QPX) (S : ℕ → Set QPX) (k : ℕ)
    (x : ℕ → QPX) : Prop where
  mem : ∀ n, x n ∈ S (k + n)
  advances : ∀ n, x (n + 1) = step (k + n) (x n)

lemma orbits (h : PinSystem step S) :
    ∀ᶠ k in atTop, ∀ u ∈ S k, ∃ x : ℕ → QPX, x 0 = u ∧ Orbit step S k x := by
  filter_upwards [tails h.stays] with k hk u hu
  let x := Nat.rec (motive := fun _ => QPX) u (fun n => step (k + n))
  refine ⟨x, rfl, ?_, fun _ => rfl⟩
  intro n
  induction n with
  | zero => exact hu
  | succ n ih => exact hk n ih

lemma limit (h : PinSystem step S) {k} {x} (hx : Orbit step S k x) :
    Tendsto x atTop (𝓝 0) := by
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.collapses U hU)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN _ (hn.trans (Nat.le_add_left ..)) (hx.mem n)

/-! ## Exponential estimate (Ik1.1) -/

variable {A : V 2 →L[ℝ] V 2} {B : V 3 ≃L[ℝ] V 3} {r : ℝ}

lemma p_le (v : QPX) : ‖v.2.1‖ ≤ ‖v‖ :=
  le_trans (le_max_left ..) (le_max_right ..)

def Cone (v : QPX) : Prop := ‖v.1‖ < ‖v‖

structure ConeStep (r : ℝ) (v w : QPX) : Prop where
  contracts_q : ‖w.1‖ ≤ r * ‖v‖
  expands : Cone v → ‖v‖ ≤ ‖w‖ ∧ Cone w

lemma coneStep {ε : ℝ} (hε : 0 ≤ ε) (hr : r < 1)
    (hA : ‖A‖ + ε ≤ r) (hB : ‖B.symm.toContinuousLinearMap‖ + ε ≤ r)
    {v w : QPX} (hc : ‖v.2.2‖ ≤ r * ‖v‖)
    (he : ‖w - (A v.1, B v.2.1, v.2.2)‖ ≤ ε * ‖v‖) :
    ConeStep r v w := by
  have heq := (norm_fst_le _).trans he
  have hep := (p_le _).trans he
  have hq : ‖w.1‖ ≤ r * ‖v‖ := calc
    _ ≤ ‖A v.1‖ + ‖w.1 - A v.1‖ := norm_le_insert' ..
    _ ≤ ‖A‖ * ‖v‖ + ε * ‖v‖ :=
      add_le_add (A.le_opNorm_of_le (norm_fst_le v)) heq
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  refine ⟨hq, fun hv => ?_⟩
  have hs : r * ‖v‖ < ‖v‖ := mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt hv) hr
  suffices hw : ‖v‖ ≤ ‖w‖ from ⟨hw, hq.trans_lt (hs.trans_le hw)⟩
  by_contra! hw
  have hb : ‖B v.2.1‖ ≤ ‖v‖ + ε * ‖v‖ :=
    (norm_le_insert w.2.1 (B v.2.1)).trans (add_le_add ((p_le _).trans hw.le) hep)
  set b := ‖B.symm.toContinuousLinearMap‖
  have hb1 : b ≤ 1 := (le_add_of_nonneg_right hε).trans (hB.trans hr.le)
  have hp : ‖v.2.1‖ ≤ r * ‖v‖ := calc
    _ = ‖B.symm (B v.2.1)‖ := by rw [B.symm_apply_apply]
    _ ≤ b * (‖v‖ + ε * ‖v‖) := B.symm.toContinuousLinearMap.le_opNorm_of_le hb
    _ ≤ (b + ε) * ‖v‖ := by
      rw [mul_add, add_mul]
      refine add_le_add le_rfl ?_
      exact mul_le_of_le_one_left (mul_nonneg hε (norm_nonneg _)) hb1
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  exact lt_irrefl ‖v‖ (max_lt hv (max_lt (hp.trans_lt hs) (hc.trans_lt hs)))

lemma cone_orbit (hr : 0 < r) {v : ℕ → QPX} (h0 : Tendsto v atTop (𝓝 0))
    (h : ∀ n, ConeStep r (v n) (v (n + 1))) :
    ∀ n, ‖v n‖ ≤ r ^ n * ‖v 0‖ := by
  have hq (n) : ‖v n‖ ≤ ‖(v n).1‖ := by
    refine not_lt.mp (fun hc => ?_)
    have hp : 0 < ‖v n‖ := (norm_nonneg _).trans_lt hc
    obtain ⟨m, hm, hmn⟩ :=
      ((h0.eventually (ball_mem_nhds _ hp)).and (eventually_ge_atTop n)).exists
    have hexp (i) (hi : n ≤ i) : ‖v n‖ ≤ ‖v i‖ ∧ Cone (v i) := by
      induction i, hi using Nat.le_induction with
      | base => exact ⟨le_rfl, hc⟩
      | succ i _ ih =>
        obtain ⟨hle, hc'⟩ := (h i).expands ih.2
        exact ⟨ih.1.trans hle, hc'⟩
    exact (mem_ball_zero_iff.mp hm).not_ge (hexp m hmn).1
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (hq _).trans ((h n).contracts_q.trans (mul_le_mul_of_nonneg_left ih hr.le))

lemma exponential (h : PinSystem step S) {f} (hf : TendsCAt 1 atTop step f 0)
    (hd : ∀ v, fderiv ℝ f 0 v = (A v.1, B v.2.1, v.2.2))
    (hr' : r < 1) (hA : ‖A‖ < r) (hB : ‖B.symm.toContinuousLinearMap‖ < r) :
    ∀ᶠ k in atTop, ∀ x y, Orbit step S k x → Orbit step S k y →
      ∀ n, ‖x n - y n‖ ≤ r ^ n * ‖x 0 - y 0‖ := by
  have hr := (norm_nonneg _).trans_lt hA
  have hε := lt_min (sub_pos.mpr hA) (sub_pos.mpr hB)
  obtain ⟨R, hR, ha⟩ := hf.approximatesLinear hε
  filter_upwards [tails ha, tails (h.collapses _ (closedBall_mem_nhds _ hR)),
    tails (h.achronal r hr)] with k hk hball hc x y hx hy
  have h0 := (limit h hx).sub (limit h hy)
  rw [sub_self] at h0
  refine cone_orbit hr h0 (fun n => ?_)
  apply coneStep (A := A) (B := B) hε.le hr'
    (le_sub_iff_add_le'.mp (min_le_left ..)) (le_sub_iff_add_le'.mp (min_le_right ..))
    (hc n _ (hx.mem n) _ (hy.mem n))
  rw [← hd, hx.advances n, hy.advances n]
  exact hk n _ (hball n (hy.mem n)) _ (hball n (hx.mem n))

/-! ## Higher derivatives

On a compact neighborhood where `SlowCAt` holds we eventually have smoothness.
Hence each higher derivative is bounded by compactness of individual slices.
For each fixed order, subexponential bounds then give bounds uniform in index
(after weighting); we enlarge the constant to cover a finite prefix.
-/

section

variable {X : Type*} [TopologicalSpace X]

lemma bound_all {K : Set X} (hK : IsCompact K)
    (g : ℕ → X → ℝ) (hg : ∀ n, ContinuousOn (g n) K)
    (hb : ∃ C, ∀ᶠ n in atTop, ∀ x ∈ K, g n x ≤ C) :
    ∃ C, ∀ n, ∀ x ∈ K, g n x ≤ C := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  let P (k : ℕ) := ∃ D, ∀ n ≥ k, ∀ x ∈ K, g n x ≤ D
  suffices h : P 0 from ⟨h.choose, fun n => h.choose_spec n (Nat.zero_le _)⟩
  refine Nat.decreasingInduction' (P := P) ?_ (Nat.zero_le N) ⟨C, hN⟩
  rintro k _ _ ⟨D, hD⟩
  obtain ⟨B, hB⟩ := hK.bddAbove_image (hg k)
  refine ⟨max B D, fun n hn x hx => ?_⟩
  rcases hn.eq_or_lt with rfl | h
  · exact le_max_of_le_left (hB (Set.mem_image_of_mem _ hx))
  · exact le_max_of_le_right (hD n h x hx)

lemma slow_bound {F : Type*} [SeminormedAddCommGroup F]
    {K : Set X} (hK : IsCompact K) {g : ℕ → X → F} {k : ℕ}
    (hg : ∀ n, ContinuousOn (g (k + n)) K)
    (hs : Slow (atTop ×ˢ 𝓝ˢ K) (fun z : ℕ × X => (z.1 : ℝ)) (fun z => g z.1 z.2))
    (hr : 0 < r) (hr' : r < 1) :
    ∃ C, ∀ n, ∀ x ∈ K, r ^ n * ‖g (k + n) x‖ ≤ C := by
  apply bound_all hK _ (fun n => continuousOn_const.mul (hg n).norm)
  obtain ⟨D, hD⟩ := Asymptotics.isBigO_iff.mp
    (slow_nat_iff.mp hs _ ((one_lt_inv₀ hr).mpr hr'))
  obtain ⟨_, ha, _, hb, hh⟩ := eventually_prod_iff.mp hD
  refine ⟨D * (r ^ k)⁻¹, ?_⟩
  filter_upwards [tails ha] with n hn x hx
  have hnk := hn k
  rw [add_comm] at hnk
  have h : ‖g (k + n) x‖ ≤ D * ‖r⁻¹ ^ (k + n)‖ :=
    hh hnk (subset_of_mem_nhdsSet hb hx)
  rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _), pow_add,
    ← mul_assoc, inv_pow, inv_pow, le_mul_inv_iff₀ (pow_pos hr _)] at h
  rw [mul_comm]
  exact h

end

lemma higher {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {f : ℕ → E → E}
    (h : ∀ x ∈ K, SlowCAt atTop (fun n : ℕ => (n : ℝ)) f x)
    (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ k in atTop, ∀ (y : ℕ → E) (R : ℝ), (∀ n, closedBall (y n) R ⊆ K) →
      Stable.Higher (fun n => f (k + n)) y r R := by
  have hs : ∀ᶠ k in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (f k) x :=
    hK.eventually_all (fun x hx => (h x hx).smooth)
  filter_upwards [tails hs] with k hk y R hy
  refine ⟨fun n x hx => hk n x (hy n hx), fun j _ => ?_⟩
  have hc (n) : ContinuousOn (iteratedFDeriv ℝ j (f (k + n))) K := fun x hx =>
    ((hk n x hx).continuousAt_iteratedFDeriv
      (WithTop.coe_le_coe.mpr le_top)).continuousWithinAt
  obtain ⟨C, hC⟩ := slow_bound hK (g := fun i => iteratedFDeriv ℝ j (f i)) hc
    (SlowCAt.compact hK h j) hr hr'
  exact ⟨C, fun n x hx => hC n x (hy n hx)⟩

/-! ## Smooth graph (Ik1.2) -/

lemma norm_prod (hB : ‖B.symm.toContinuousLinearMap‖ < 1) :
    ‖(B.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).symm.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  show max ‖B.symm v.1‖ ‖v.2‖ ≤ ‖v‖
  refine max_le ?_ (le_max_right ..)
  exact (B.symm.toContinuousLinearMap.le_opNorm_of_le (norm_fst_le v)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hB.le)

lemma radius (h : PinSystem step S) {K : Set QPX} (hK : K ∈ 𝓝 0) :
    ∃ R > 0, ∀ᶠ k in atTop, ∀ y ∈ S k,
      closedBall y R ⊆ K ∧ ∀ x ∈ S k, ‖x - y‖ < R := by
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp hK
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [h.collapses _ (ball_mem_nhds _ (half_pos (half_pos hr)))] with k hk y hy
  have hy' := mem_ball.mp (hk hy)
  refine ⟨(closedBall_subset_closedBall' (by linarith only [hy', hr])).trans hs, fun x hx => ?_⟩
  rw [← dist_eq_norm]
  refine (dist_triangle x 0 y).trans_lt ?_
  rw [dist_comm 0]
  linarith only [hy', mem_ball.mp (hk hx)]

/-- On every sufficiently deep seam, one smooth graph contains all the
states. No convergence rate of a reference orbit to zero is needed. -/
public theorem graph (h : PinSystem step S) :
    ∀ᶠ k in atTop, ∃ g : V 2 → V 3 × ℝ, ∃ Ω, IsOpen Ω ∧ ContDiffOn ℝ ∞ g Ω ∧
      ∀ y ∈ S k, y.1 ∈ Ω ∧ g y.1 = y.2 := by
  -- Fix the exponential rate r. Take the permissible linearization error δ
  -- from the weighted stable theorem.
  obtain ⟨f, hf, A, B, hA, hB, hd⟩ := h.model
  obtain ⟨r, hl, hr'⟩ := exists_between (max_lt hA hB)
  obtain ⟨ha, hb⟩ := max_lt_iff.mp hl
  have hr := (norm_nonneg _).trans_lt ha
  obtain ⟨δ, hδ, hw⟩ := Stable.weighted_graph A _ hr hr' ha (norm_prod hB)
  -- K is a compact neighborhood with both linear approximation and slow growth.
  obtain ⟨r₀, hr₀, happ⟩ := hf.approximatesLinear (show 0 < (δ : ℝ) from hδ)
  obtain ⟨K, ⟨hK0, hK⟩, hKs⟩ := (compact_basis_nhds _).mem_iff.mp
    (inter_mem (closedBall_mem_nhds _ hr₀) h.slow)
  obtain ⟨R, hR, hs⟩ := radius h hK0
  filter_upwards [orbits h, exponential h hf hd hr' ha hb, tails happ, tails hs,
    higher hK (f := step) (fun _ hx => (hKs hx).2) hr hr']
    with k horb he happ' hs' hhigh
  -- Choose a reference orbit, unless the conclusion is vacuous.
  rcases (S k).eq_empty_or_nonempty with hem | ⟨z, hz⟩
  · exact ⟨fun _ => 0, Set.univ, isOpen_univ, contDiffOn_const, by rw [hem]; simp⟩
  obtain ⟨y, -, hy⟩ := horb z hz
  have hin (n) := (hs' n _ (hy.mem n)).1
  obtain ⟨g, hg, hgraph⟩ := hw (fun n => step (k + n)) y R hR hy.advances (by
    intro n u hu v hv
    have hh := happ' n v (hKs (hin n hv)).1 u (hKs (hin n hu)).1
    rw [hd] at hh
    exact hh) (hhigh y R hin)
  -- All other orbits meet the weighted bound.
  refine ⟨g, _, isOpen_ball, hg, ?_⟩
  intro u hu
  obtain ⟨x, rfl, hx⟩ := horb u hu
  have hxy := (hs' 0 _ (hy.mem 0)).2 _ hu
  refine ⟨mem_ball_iff_norm.mpr ((norm_fst_le (x 0 - y 0)).trans_lt hxy), hgraph x ?_ hx.advances⟩
  intro n
  exact (he x y hx hy n).trans (mul_le_mul_of_nonneg_left hxy.le (pow_nonneg hr.le n))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.PinSystem
