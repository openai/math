module

public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Submultiplicative weights for graph bunching

Decay of a continuous submultiplicative weight along dynamics on a compact
space is uniform as soon as every orbit converges to a point where the
weight eventually contracts. Also the analogous local result on the basin
of an attracting point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS

set_option autoImplicit false

open Set Filter Topology

variable {X : Type*}

/-- Bootstrap an iterated eventual statement to a joint one by forward
invariance with a fixed stride. -/
public lemma stable {p : ℕ → X → Prop} {l : Filter X} {k : ℕ} (hk : 0 < k)
    (start : ∀ᶠ n in atTop, ∀ᶠ x in l, p n x)
    (step : ∀ᶠ z : ℕ × X in atTop ×ˢ l, p z.1 z.2 → p (z.1 + k) z.2) :
    ∀ᶠ z : ℕ × X in atTop ×ˢ l, p z.1 z.2 := by
  obtain ⟨u, hu, v, hv, s⟩ := eventually_prod_iff.mp step
  obtain ⟨n, hn⟩ := eventually_atTop.mp (start.and hu)
  have ev : ∀ᶠ x in l, ∀ i ∈ Ico n (n + k), p i x := by
    rw [(finite_Ico ..).eventually_all]
    exact fun i hi => (hn i hi.1).1
  refine eventually_prod_iff.mpr ⟨_, eventually_ge_atTop n, _, ev.and hv, ?_⟩
  intro i hi x hx
  change p i x
  induction i using Nat.strong_induction_on with | h i ih =>
  by_cases h : i < n + k
  · exact hx.1 _ ⟨hi, h⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ i by omega)
    have hj : n ≤ j := by omega
    exact s (hn j hj).2 hx.2 (ih j (by omega) hj)

lemma halving {w : ℕ → X → ℝ} {S : Set X} (hb : ∀ n, ∃ D, ∀ x ∈ S, w n x ≤ D)
    (N : ℕ)
    (step : ∀ n ≥ N, ∀ x ∈ S, ∃ m ∈ Ico (n - N) n, ∃ y ∈ S, w n x ≤ w m y / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ S, w n x < ε := by
  choose d hd using hb
  obtain ⟨D, hD⟩ := ((finite_Iio N).image d).bddAbove
  let B := max D 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right ..)
  have bound (n : ℕ) : ∀ x ∈ S, w n x ≤ B := by
    induction n using Nat.strong_induction_on with | h n ih =>
    intro x hx
    obtain hn | hn := lt_or_ge n N
    · exact (hd n x hx).trans ((hD (mem_image_of_mem d hn)).trans (le_max_left ..))
    · obtain ⟨m, hm, y, hy, h⟩ := step n hn x hx
      linarith only [ih m hm.2 y hy, h, hB]
  have decay (k : ℕ) : ∀ᶠ n in atTop, ∀ x ∈ S, w n x ≤ (1 / 2) ^ k * B := by
    induction k with
    | zero => simpa only [pow_zero, one_mul] using Eventually.of_forall (f := atTop) bound
    | succ k ih =>
      obtain ⟨M, hM⟩ := eventually_atTop.mp ih
      filter_upwards [eventually_ge_atTop (M + N)] with n hn x hx
      obtain ⟨m, ⟨hm, -⟩, y, hy, h⟩ := step n (by omega) x hx
      rw [pow_succ, mul_right_comm, mul_one_div]
      exact h.trans (by gcongr; exact hM m (by omega) y hy)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hB) (one_half_lt_one (α := ℝ))
  exact (decay k).mono fun _ hn x hx => (hn x hx).trans_lt ((lt_div_iff₀ hB).mp hk)

variable [TopologicalSpace X]

/-- Continuous nonnegative weight growing submultiplicatively
along orbits for `f`. No need to assume `f` continuous or even
a semigroup. -/
public structure Weight (K : Set X) (f : ℕ → X → X) (w : ℕ → X → ℝ) : Prop where
  compact : IsCompact K
  maps (n : ℕ) : MapsTo (f n) K K
  cont (n : ℕ) : ContinuousOn (w n) K
  nonneg (n : ℕ) : ∀ x ∈ K, 0 ≤ w n x
  submultiplicative (n m : ℕ) : ∀ x ∈ K, w (n + m) x ≤ w n x * w m (f n x)

namespace Weight

variable {K : Set X} {f : ℕ → X → X} {w : ℕ → X → ℝ}
  (h : Weight K f w)
include h

public lemma mul {v : ℕ → X → ℝ} (hv : Weight K f v) :
    Weight K f (fun n x => w n x * v n x) where
  compact := h.compact
  maps := h.maps
  cont n := (h.cont n).mul (hv.cont n)
  nonneg n x hx := mul_nonneg (h.nonneg n x hx) (hv.nonneg n x hx)
  submultiplicative n m x hx := by
    rw [mul_mul_mul_comm]
    exact mul_le_mul (h.submultiplicative n m x hx) (hv.submultiplicative n m x hx)
      (hv.nonneg _ x hx)
      (mul_nonneg (h.nonneg _ x hx) (h.nonneg _ _ (h.maps _ hx)))

public lemma pow (r : ℕ) : Weight K f (fun n x => w n x ^ r) where
  compact := h.compact
  maps := h.maps
  cont n := (h.cont n).pow r
  nonneg n x hx := pow_nonneg (h.nonneg n x hx) r
  submultiplicative n m x hx := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (h.nonneg _ x hx) (h.submultiplicative n m x hx) r

lemma bound {S : Set X} (hS : S ⊆ K) (n : ℕ) : ∃ D, ∀ x ∈ S, w n x ≤ D := by
  obtain ⟨D, hd⟩ := h.compact.bddAbove_image (h.cont n)
  exact ⟨D, fun _ hx => hd (mem_image_of_mem _ (hS hx))⟩

/-- Decay at points converging to a pole, also with varying initial
points if the attraction hypothesis holds for varying points. -/
public lemma tendsto {l : Filter X} (hl : ∀ᶠ x in l, x ∈ K)
    {a : X} (ha : a ∈ K)
    (hf : Tendsto (Function.uncurry f) (atTop ×ˢ l) (𝓝 a))
    (hw : ∃ k, 0 < k ∧ w k a < 1 / 2) :
    Tendsto (Function.uncurry w) (atTop ×ˢ l) (𝓝 0) := by
  obtain ⟨k, hk, hk'⟩ := hw
  have ev : ∀ᶠ z : ℕ × X in atTop ×ˢ l, w k (f z.1 z.2) < 1 / 2 := by
    have mem : ∀ᶠ z : ℕ × X in atTop ×ˢ l, f z.1 z.2 ∈ K :=
      (tendsto_snd.eventually hl).mono fun _ hx => h.maps _ hx
    exact ((h.cont k a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hf, mem⟩)).eventually
      (gt_mem_nhds hk')
  obtain ⟨_, hu, p, hp, he⟩ := eventually_prod_iff.mp ev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let S := {x ∈ K | p x}
  rw [tendsto_order]
  constructor
  · intro b hb
    exact (tendsto_snd.eventually hl).mono fun _ hx => hb.trans_le (h.nonneg _ _ hx)
  · intro ε hε
    have small : ∀ᶠ n in atTop, ∀ x ∈ S, w n x < ε := by
      refine halving (h.bound (fun _ hx => hx.1)) (N + k) ?_ hε
      intro n hn x hx
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ n by omega)
      refine ⟨m, ⟨by omega, by omega⟩, x, hx, (h.submultiplicative m k x hx.1).trans ?_⟩
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left (he (hN m (by omega)) hx.2).le (h.nonneg m x hx.1)
    exact eventually_prod_iff.mpr ⟨_, small, _, hl.and hp, fun hn _ hx => hn _ hx⟩

public lemma tendsto_point {x a : X} (hx : x ∈ K) (ha : a ∈ K)
    (hf : Tendsto (fun n => f n x) atTop (𝓝 a))
    (hw : ∃ k, 0 < k ∧ w k a < 1 / 2) :
    Tendsto (fun n => w n x) atTop (𝓝 0) := by
  have hf' : Tendsto (Function.uncurry f) (atTop ×ˢ pure x) (𝓝 a) := by
    rw [prod_pure, tendsto_map'_iff]; exact hf
  have hw' := h.tendsto (l := pure x) hx ha hf' hw
  rw [prod_pure, tendsto_map'_iff] at hw'
  exact hw'

/-- Eventual contraction at each point implies uniform decay. -/
public lemma uniform
    (hw : ∀ x ∈ K, ∃ k, 0 < k ∧ w k x < 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, w n x < ε := by
  -- Uniform upper bound on contracting step lengths.
  have ev : ∀ᶠ z : ℕ × X in atTop ×ˢ 𝓝ˢ K, z.2 ∈ K →
      ∃ k ∈ Ioc 0 z.1, w k z.2 < 1 / 2 := by
    apply h.compact.mem_prod_nhdsSet_of_forall
    intro x hx
    obtain ⟨k, hk, hk'⟩ := hw x hx
    have near := eventually_nhdsWithin_iff.mp ((h.cont k x hx).eventually (gt_mem_nhds hk'))
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop k), tendsto_snd.eventually near]
      with z hz hw' hz'
    exact ⟨k, ⟨hk, hz⟩, hw' hz'⟩
  obtain ⟨N, hN⟩ := ev.curry.exists
  refine halving (h.bound Subset.rfl) N ?_ hε
  intro n hn x hx
  obtain ⟨k, ⟨hk, hkN⟩, hk'⟩ := hN.self_of_nhdsSet x hx hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (hkN.trans hn)
  have hy := h.maps k hx
  refine ⟨m, ⟨by omega, by omega⟩, _, hy, (h.submultiplicative k m x hx).trans ?_⟩
  rw [← mul_one_div, mul_comm _ ((1 : ℝ) / 2)]
  exact mul_le_mul_of_nonneg_right hk'.le (h.nonneg m _ hy)

/-- Uniform decay from convergence to poles. -/
public lemma poles
    (hw : ∀ x ∈ K, ∃ a ∈ K, Tendsto (fun n => f n x) atTop (𝓝 a) ∧
      Tendsto (fun n => w n a) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, w n x < ε := by
  have small {a : X} (ha : Tendsto (fun n => w n a) atTop (𝓝 0)) : ∃ k, 0 < k ∧ w k a < 1 / 2 :=
    ((eventually_gt_atTop 0).and (ha.eventually (gt_mem_nhds (by positivity)))).exists
  refine h.uniform (fun x hx => ?_) hε
  obtain ⟨a, ha, hf, hd⟩ := hw x hx
  exact small (h.tendsto_point hx ha hf (small hd))

end Weight

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS
