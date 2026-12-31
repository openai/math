module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.NS
import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotically north-south dynamics

Discrete argument for angular dynamics, separated from the ODE.
`A n` sends generator labels to seam positions (both in `K`).
Assume asymptotic one-block estimates: pairwise contraction
forward on the complement of the source cap, and one-block
distance inequalities to both poles. We get:

* the exceptional generator by nesting and contraction;
* convergence to the respective poles;
* statistics of run lengths near the poles, by telescoping a
  potential (distance to sink or large constant minus distance to
  source).

See `Dichotomy` for hypotheses and `Dichotomy.statistics` for
the theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS

set_option autoImplicit false

open Set Filter Topology

variable {X : Type*} [MetricSpace X]

public structure Dichotomy (K : Set X) (src sink : X) (r : ℝ) (A : ℕ → X → X) :
    Prop where
  compact : IsCompact K
  src_mem : src ∈ K
  sink_mem : sink ∈ K
  pos : 0 < r
  apart : r < dist sink src
  bij (n : ℕ) : BijOn (A n) K K
  cont (n : ℕ) : ContinuousOn (A n) K
  contract : ∀ᶠ n in atTop, ∀ x ∈ K, ∀ y ∈ K,
    r ≤ dist (A (n + 1) x) src → r ≤ dist (A (n + 1) y) src →
    dist (A n x) (A n y) ≤ dist (A (n + 1) x) (A (n + 1) y) / 2
  toSink {ε : ℝ} : 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, r ≤ dist (A (n + 1) x) src →
    dist (A n x) sink ≤ dist (A (n + 1) x) sink / 4 + ε
  toSrc {ε : ℝ} : 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, dist (A n x) src < r →
    dist (A (n + 1) x) src ≤ dist (A n x) src / 4 + ε

namespace Dichotomy

/-! ## Nesting -/

variable {K : Set X} {src sink : X} {r : ℝ} {A : ℕ → X → X} (h : Dichotomy K src sink r A)

open Metric

noncomputable def depth (_h : Dichotomy K src sink r A) (x : X) : ℕ∞ :=
  ⨆ n : ℕ, ⨆ _ : r ≤ dist (A n x) src, ((n + 1 : ℕ) : ℕ∞)

lemma threshold : ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, n < h.depth x ↔ r ≤ dist (A n x) src := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.toSrc (half_pos h.pos))
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  rw [depth, lt_iSup_iff]
  refine ⟨?_, fun hn' => ⟨n, lt_iSup_iff.mpr ⟨hn', ENat.natCast_lt_natCast.mpr n.lt_succ_self⟩⟩⟩
  rintro ⟨m, hm⟩
  obtain ⟨hxm, hnm⟩ := lt_iSup_iff.mp hm
  by_contra! hxn
  refine hxm.not_gt ?_
  have : n ≤ m := Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hnm)
  clear hnm hxm hm
  induction m, this using Nat.le_induction with
  | base => exact hxn
  | succ m hnm ih => linarith only [hN m (hn.trans hnm) x hx ih, ih, h.pos]

include h in
lemma size {x y : X} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ diam K :=
  dist_le_diam_of_mem h.compact.isBounded hx hy

/-- If arbitrarily large depth can be achieved in a closed set,
some point there has infinite depth. -/
lemma trapped {S : Set X} (hS : IsClosed S)
    (hne : ∀ᶠ n : ℕ in atTop, ∃ x ∈ K, n < h.depth x ∧ x ∈ S) :
    ∃ x ∈ K, h.depth x = ⊤ ∧ x ∈ S := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.threshold.and hne)
  let F (n : ℕ) := (K ∩ {x | (↑(N + n) : ℕ∞) < h.depth x}) ∩ S
  have anti (n : ℕ) : F (n + 1) ⊆ F n :=
    fun _ hx => ⟨⟨hx.1.1, lt_trans (ENat.natCast_lt_natCast.mpr (by omega)) hx.1.2⟩, hx.2⟩
  have nonempty (n : ℕ) : (F n).Nonempty := by
    obtain ⟨x, hx, hd, hs⟩ := (hN _ (Nat.le_add_right N n)).2
    exact ⟨x, ⟨hx, hd⟩, hs⟩
  have closed (n : ℕ) : IsClosed (F n) := by
    apply IsClosed.inter _ hS
    have eq : K ∩ {x | (↑(N + n) : ℕ∞) < h.depth x} =
        K ∩ (A (N + n)) ⁻¹' {y | r ≤ dist y src} :=
      Set.ext fun x => and_congr_right ((hN _ (Nat.le_add_right N n)).1 x)
    rw [eq]
    exact (h.cont _).preimage_isClosed_of_isClosed h.compact.isClosed
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have compact : IsCompact (F 0) :=
    h.compact.of_isClosed_subset (closed _) fun _ hx => hx.1.1
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F anti nonempty compact closed
  rw [mem_iInter] at hx
  refine ⟨x, (hx 0).1.1, ENat.eq_top_iff_forall_gt.mpr fun n => ?_, (hx 0).2⟩
  exact lt_of_le_of_lt (ENat.natCast_le_natCast.mpr (Nat.le_add_left n N)) (hx n).1.2

lemma exists_star : ∃ x ∈ K, h.depth x = ⊤ := by
  have h0 : ∀ᶠ n : ℕ in atTop, ∃ x ∈ K, n < h.depth x ∧ x ∈ univ := by
    filter_upwards [h.threshold] with n hn
    obtain ⟨x, hx, e⟩ := (h.bij n).surjOn h.sink_mem
    exact ⟨x, hx, (hn x hx).mpr (e.symm ▸ h.apart.le), trivial⟩
  obtain ⟨x, hx, hd, -⟩ := h.trapped isClosed_univ h0
  exact ⟨x, hx, hd⟩

lemma stays {x : X} (hx : x ∈ K) (hd : h.depth x = ⊤) :
    ∀ᶠ n in atTop, r ≤ dist (A n x) src :=
  h.threshold.mono fun _ hn => (hn x hx).mp (hd.symm ▸ ENat.natCast_lt_top _)

/-! ## Contraction -/

lemma small_of_halving {ι : Type*} {d : ι → ℝ} {D : ℝ} {l : Filter ι}
    (start : ∀ i, d i ≤ D)
    (step : ∀ M : ℝ, 0 < M → (∀ᶠ i in l, d i ≤ M) → ∀ᶠ i in l, d i ≤ M / 2)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l, d i < ε := by
  let B := max D 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have iter (k : ℕ) : ∀ᶠ i in l, d i ≤ (1/2) ^ k * B := by
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact .of_forall fun i => (start i).trans (le_max_left ..)
    | succ k ih =>
      rw [pow_succ, mul_right_comm, mul_one_div]
      exact step _ (by positivity) ih
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hB) (one_half_lt_one (α := ℝ))
  exact (iter k).mono fun _ hi => hi.trans_lt ((lt_div_iff₀ hB).mp hk)

lemma unique {x y : X} (hx : x ∈ K) (hy : y ∈ K)
    (dx : h.depth x = ⊤) (dy : h.depth y = ⊤) : x = y := by
  let d (n) := dist (A n x) (A n y)
  have ev : ∀ᶠ n in atTop, d n ≤ d (n + 1) / 2 := by
    filter_upwards [h.contract, (tendsto_add_atTop_nat 1).eventually
      ((h.stays hx dx).and (h.stays hy dy))] with n hn hs
    exact hn x hx y hy hs.1 hs.2
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  have small (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in 𝓟 (Ici N), d n < ε := by
    refine small_of_halving (fun n => h.size ((h.bij n).mapsTo hx) ((h.bij n).mapsTo hy))
      (fun M _ => ?_) ε hε
    rw [eventually_principal, eventually_principal]
    intro hd n hn
    exact (hN n hn).trans (by gcongr; exact hd _ (Nat.le_succ_of_le hn))
  refine (h.bij N).injOn hx hy (dist_le_zero.mp ?_)
  by_contra! hpos
  exact lt_irrefl _ (eventually_principal.mp (small _ hpos) N self_mem_Ici)

lemma tendsto_sink {x : X} (hx : x ∈ K) (dx : h.depth x = ⊤) :
    Tendsto (fun n => A n x) atTop (𝓝 sink) := by
  rw [Metric.tendsto_nhds]
  refine small_of_halving (fun n => h.size ((h.bij n).mapsTo hx) h.sink_mem) ?_
  intro M hM hd
  filter_upwards [h.toSink (show 0 < M / 4 by positivity),
    (tendsto_add_atTop_nat 1).eventually ((h.stays hx dx).and hd)] with n hn hs
  linarith only [hn x hx hs.1, hs.2]

lemma leaves {x : X} (hx : x ∈ K) (dx : h.depth x ≠ ⊤) :
    ∀ᶠ n in atTop, dist (A n x) src < r := by
  filter_upwards [h.threshold, eventually_ge_atTop (h.depth x).toNat] with n hn hlarge
  rw [← not_le, ← hn x hx, not_lt]
  exact (ENat.natCast_toNat dx).symm.trans_le (ENat.natCast_le_natCast.mpr hlarge)

lemma tendsto_src {x : X} (hx : x ∈ K) (dx : h.depth x ≠ ⊤) :
    Tendsto (fun n => A n x) atTop (𝓝 src) := by
  rw [Metric.tendsto_nhds]
  refine small_of_halving (fun n => h.size ((h.bij n).mapsTo hx) h.src_mem) ?_
  intro M hM hd
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [h.toSrc (show 0 < M / 4 by positivity), h.leaves hx dx, hd]
    with n hn hs hd'
  linarith only [hn x hx hs, hd']

lemma shrinks {x : X} (hx : x ∈ K) (dx : h.depth x = ⊤)
    {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ n : ℕ, ∀ y ∈ K, n < h.depth y → y ∈ U := by
  by_contra! hbad
  have hn (n : ℕ) : ∃ y ∈ K, n < h.depth y ∧ y ∈ (interior U)ᶜ := by
    obtain ⟨y, hy, hdy, huy⟩ := hbad n
    exact ⟨y, hy, hdy, fun h => huy (interior_subset h)⟩
  obtain ⟨y, hy, hdy, huy⟩ := h.trapped isOpen_interior.isClosed_compl (.of_forall hn)
  obtain rfl := h.unique hx hy dx hdy
  exact huy (mem_interior_iff_mem_nhds.mpr hu)

/-! ## Sums along runs -/

noncomputable def goal (j : ℕ) (x : X) :=
  if j < h.depth x then sink else src

noncomputable def potential (j : ℕ) (x : X) :=
  if j < h.depth x then dist (A j x) sink
  else 3 * diam K - dist (A j x) src

lemma potential_bound (j : ℕ) {x : X} (hx : x ∈ K) :
    0 ≤ h.potential j x ∧ h.potential j x ≤ 3 * diam K := by
  have hx' := (h.bij j).mapsTo hx
  unfold potential
  split
  · exact ⟨dist_nonneg, by linarith only [h.size hx' h.sink_mem, diam_nonneg (s := K)]⟩
  · exact ⟨by linarith only [h.size hx' h.src_mem, diam_nonneg (s := K)],
      sub_le_self _ dist_nonneg⟩

/-- Potential grows by at least half the distance to the pole
selected by depth, up to a uniformly vanishing error. This pays
for observations, including the transition block. -/
lemma step {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ K,
      dist (A (j + 1) x) (h.goal j x) ≤ 2 * (h.potential (j + 1) x - h.potential j x) + ε := by
  have he : 0 < ε / 4 := by positivity
  filter_upwards [h.threshold, (tendsto_add_atTop_nat 1).eventually h.threshold,
    h.toSink he, h.toSrc he] with j hj hj' hsn hsc x hx
  have hx' := (h.bij j).mapsTo hx
  have hx'' := (h.bij (j + 1)).mapsTo hx
  unfold goal potential
  by_cases hc : (j : ℕ∞) < h.depth x
  · rw [ite_eq_left hc, ite_eq_left hc]
    split
    · rename_i hc'
      linarith only [hsn x hx ((hj' x hx).mp hc'), dist_nonneg (x := A (j + 1) x) (y := sink), hε]
    · linarith only [h.size hx'' h.src_mem, h.size hx' h.sink_mem, h.size hx'' h.sink_mem,
        diam_nonneg (s := K), hε]
  · have hc' : ¬ (↑(j + 1 : ℕ) : ℕ∞) < h.depth x :=
      fun hh => hc ((ENat.natCast_lt_natCast.mpr j.lt_succ_self).trans hh)
    rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc']
    have hxj : dist (A j x) src < r := by
      rw [← not_le, ← hj x hx]; exact hc
    linarith only [hsc x hx hxj, dist_nonneg (x := A j x) (y := src), hε]

omit [MetricSpace X] in
/-- A sum estimate from a potential, allowing an initial bounded remainder. -/
lemma sum_estimate {f p : ℕ → X → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hb : ∃ B, ∀ j, ∀ x ∈ K, f j x ≤ B)
    (hp : ∃ P, ∀ j, ∀ x ∈ K, 0 ≤ p j x ∧ p j x ≤ P)
    (hs : ∀ᶠ j in atTop, ∀ x ∈ K, f j x ≤ (p (j + 1) x - p j x) + ε) :
    ∃ C, 0 < C ∧ ∀ m n : ℕ, ∀ x ∈ K,
      ∑ j ∈ Finset.Ico m n, f j x ≤ C + ε * ↑(n - m) := by
  obtain ⟨B, hb⟩ := hb
  obtain ⟨P, hp⟩ := hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  let L := max (B + P) 0
  have hl : 0 ≤ L := le_max_right ..
  let C := max (P + N * L) 1
  have hc : 0 < C := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨C, hc, fun m n x hx => ?_⟩
  obtain hmn | hnm := le_total m n
  swap
  · rw [Finset.Ico_eq_empty_of_le hnm, Finset.sum_empty]
    positivity
  let q (j) := p j x + ↑(min N j) * L
  have qstep (j) : f j x ≤ (q (j + 1) - q j) + ε := by
    unfold q
    by_cases hj : N ≤ j
    · rw [min_eq_left hj, min_eq_left (Nat.le_succ_of_le hj), add_sub_add_right_eq_sub]
      exact hN _ hj x hx
    · have hj' : j < N := not_le.mp hj
      rw [min_eq_right hj'.le, min_eq_right (Nat.succ_le_of_lt hj'), Nat.cast_succ]
      linarith only [hb j x hx, (hp j x hx).2, (hp (j + 1) x hx).1, hε,
        show B + P ≤ L from le_max_left ..]
  refine (Finset.sum_le_sum (fun j _ => qstep j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_Ico_sub _ hmn, Finset.sum_const,
    Nat.card_Ico, nsmul_eq_mul, mul_comm _ ε]
  have qm : 0 ≤ q m := add_nonneg (hp _ x hx).1 (by positivity)
  have qn : q n ≤ P + N * L := add_le_add (hp _ x hx).2
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) hl)
  gcongr
  exact (sub_le_self _ qm).trans (qn.trans (le_max_left ..))

lemma near_limit {b : ℕ → X → ℝ} {a : X} {s : ℝ}
    (hb : Tendsto (Function.uncurry b) (atTop ×ˢ 𝓝[K] a) (𝓝 s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ x ∈ K, dist x a < r → |b n x - s| < ε := by
  obtain ⟨_, hp, _, hq, hh⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp hb ε hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hq
  refine ⟨r, hr, hp.mono fun n hn x hx d => ?_⟩
  rw [← Real.dist_eq]
  exact hh hn (hball ⟨d, hx⟩)

lemma sum_error {b : ℕ → X → ℝ} {s t ε : ℝ} (hb : Observable K src sink b s t)
    (hε : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ m n : ℕ, ∀ x ∈ K,
      ∑ j ∈ Finset.Ico m n,
        |b j (A (j + 1) x) - (if j < h.depth x then t else s)| ≤ C + ε * ↑(n - m) := by
  let f (j) (x) := |b j (A (j + 1) x) - (if j < h.depth x then t else s)|
  obtain ⟨B, hB⟩ := hb.bounded
  let D := max (B + max |s| |t|) 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right ..)
  have bound (j) (x) (hx : x ∈ K) : f j x ≤ D := by
    refine (abs_sub _ _).trans (le_trans ?_ (le_max_left ..))
    refine add_le_add (hB j _ ((h.bij _).mapsTo hx)) ?_
    split
    · exact le_max_right ..
    · exact le_max_left ..
  obtain ⟨r₁, hr₁, h₁⟩ := near_limit hb.src (half_pos hε)
  obtain ⟨r₂, hr₂, h₂⟩ := near_limit hb.sink (half_pos hε)
  let δ := min r₁ r₂
  have hδ : 0 < δ := lt_min hr₁ hr₂
  let L := D / δ
  have hl : 0 < L := div_pos hD hδ
  have hl' : 0 ≤ L * 2 := by positivity
  refine sum_estimate (f := f) (p := fun j x => L * 2 * h.potential j x) hε.le ⟨D, bound⟩
    ⟨L * 2 * (3 * diam K), fun j x hx => ⟨mul_nonneg hl' (h.potential_bound j hx).1,
      mul_le_mul_of_nonneg_left (h.potential_bound j hx).2 hl'⟩⟩ ?_
  filter_upwards [h₁, h₂, h.step (show 0 < ε / 2 / L by positivity)] with j h₁' h₂' step x hx
  set d := dist (A (j + 1) x) (h.goal j x)
  have hfd : f j x ≤ L * d + ε / 2 := by
    obtain hnear | hfar := lt_or_ge d δ
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hl.le dist_nonneg))
      have hx' := (h.bij (j + 1)).mapsTo hx
      unfold d goal at hnear
      unfold f
      by_cases hj : (j : ℕ∞) < h.depth x
      · rw [ite_eq_left hj] at hnear ⊢
        exact (h₂' _ hx' (hnear.trans_le (min_le_right ..))).le
      · rw [ite_eq_right hj] at hnear ⊢
        exact (h₁' _ hx' (hnear.trans_le (min_le_left ..))).le
    · refine (bound j x hx).trans (le_trans ?_ (le_add_of_nonneg_right (half_pos hε).le))
      calc D = L * δ := (div_mul_cancel₀ D hδ.ne').symm
           _ ≤ L * d := mul_le_mul_of_nonneg_left hfar hl.le
  have hs : L * d ≤ L * (2 * (h.potential (j + 1) x - h.potential j x) + ε / 2 / L) :=
    mul_le_mul_of_nonneg_left (step x hx) hl.le
  rw [mul_add, mul_div_cancel₀ _ hl.ne'] at hs
  linarith only [hs, hfd]

/-- Exceptional generator, asymptotic angular dichotomy, and statistics
of dwell times. -/
public theorem statistics (h : Dichotomy K src sink r A) :
    ∃ depth star, Stats K src sink r A depth star := by
  obtain ⟨star, hs, ds⟩ := h.exists_star
  exact ⟨h.depth, star, {
    star_mem := hs
    tendsto_star := h.tendsto_sink hs ds
    ordinary hx hne := h.tendsto_src hx (fun dx => hne (h.unique hx hs dx ds))
    depth_eq_top hx := ⟨fun dx => h.unique hx hs dx ds, fun e => e.symm ▸ ds⟩
    threshold := h.threshold
    shrinks := h.shrinks hs ds
    sum_error hb _ hε := h.sum_error hb hε
  }⟩

end Dichotomy

/-- Transfer the limiting estimates to an ancient family by
uniform and Lipschitz approximation of its block maps. -/
public lemma Model.transfer {K : Set X} {src sink : X} {r : ℝ} {F : X → X}
    {A : ℕ → X → X} {G : ℕ → X → X} (h : Model K src sink r F)
    (hK : IsCompact K)
    (hbij : ∀ n, BijOn (A n) K K)
    (hcont : ∀ n, ContinuousOn (A n) K)
    (step : ∀ n, ∀ x ∈ K, G n (A (n + 1) x) = A n x)
    (hu : TendstoUniformlyOn G F atTop K)
    (hlip : ∀ᶠ n in atTop, ∀ x ∈ K, ∀ y ∈ K,
      dist (G n x) (G n y) ≤ dist (F x) (F y) + dist x y / 4) :
    Dichotomy K src sink r A where
  compact := hK
  src_mem := h.src_mem
  sink_mem := h.sink_mem
  pos := h.pos
  apart := h.apart
  bij := hbij
  cont := hcont
  contract := hlip.mono fun n hn x hx y hy hx' hy' => by
    rw [← step n x hx, ← step n y hy]
    have hx'' := (hbij (n + 1)).mapsTo hx
    have hy'' := (hbij (n + 1)).mapsTo hy
    refine (hn _ hx'' _ hy'').trans ?_
    linarith only [h.sink_contract hx'' hy'' hx' hy']
  toSink {ε} hε := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn x hx hx'
    have hx'' := (hbij (n + 1)).mapsTo hx
    have hw := h.sink_contract hx'' h.sink_mem hx' h.apart.le
    rw [h.sink_fixed] at hw
    have hd := hn _ hx''
    rw [step n x hx, dist_comm] at hd
    rw [add_comm]
    exact (dist_triangle _ _ _).trans (add_le_add hd.le hw)
  toSrc {ε} hε := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (min r ε) (lt_min h.pos hε)]
      with n hn x hx hx'
    have hx'' := (hbij (n + 1)).mapsTo hx
    have hd := hn _ hx''
    rw [step n x hx, lt_min_iff] at hd
    have tr := dist_triangle (F (A (n + 1) x)) (A n x) src
    refine (h.src_contract hx'' (by linarith only [tr, hd.1, hx'])).trans ?_
    linarith only [tr, hd.2, hε]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS
