module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.WaveEscapeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Periodic escape functions from qualitative escape

Proof idea: given a reward rate strictly negative on the target,
at state x take the sup of the accumulated reward over all possible
paths starting at x. This yields an escape function: along every path
its change is bounded above by minus the reward accumulated on that path.

Why is the sup finite? Otherwise take paths with reward tending to
positive infinity. Translate each one to the time of a reward minimum
(on all but a short initial segment). By compactness one obtains a
two-sided infinite path with accumulated reward staying nonnegative
on a forward ray. But the qualitative hypothesis forces it to tend
to the target, contradicting the resulting eventually strictly negative
reward rate. This argument works even for paths with a little slack
in their state/velocity constraints, allowing us also to smooth the
escape function.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

open Set Filter
open scoped Topology

noncomputable section

section
namespace Escape

abbrev X := V 4
/-- State space extended by accumulated reward. -/
abbrev Z := X × ℝ

/-- The data of an escape problem. -/
structure Problem where
  R : Region
  causal : X → X → Prop
  penalty : X → ℝ
  ε : ℝ
  B : ℝ
  w : WeakEscape R causal penalty
  hε : 0 < ε

namespace Problem

variable (P : Problem)

/-- Allowed velocities. -/
def vel (x : X) : Set X := {v | v 0 = 1 ∧ P.causal x v}

/-- Reward rate. -/
def rate (x : X) : ℝ := P.B * P.penalty x - P.ε

theorem rate_cont : Continuous P.rate := by
  unfold rate
  have := P.w.cont
  fun_prop

theorem rate_per : Function.Periodic P.rate P.R.step := by
  intro x
  unfold rate
  rw [P.w.per]

theorem speed_exists : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ P.R.K, ∀ v ∈ P.vel x, ‖(v, P.rate x)‖ ≤ C := by
  obtain ⟨B, hv⟩ := P.w.bounded
  have hc := P.R.image_compact P.rate_per P.rate_cont.continuousOn
  obtain ⟨A, hr⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  exact ⟨max 1 (max B A), zero_lt_one.trans_le (le_max_left ..), fun x hx v h =>
    (max_le_max (hv x hx v h.1 h.2) (hr _ ⟨x, hx, rfl⟩)).trans (le_max_right ..)⟩

def C : ℝ := P.speed_exists.choose
theorem pos : 0 < P.C := P.speed_exists.choose_spec.left
theorem speed {x : X} (hx : x ∈ P.R.K) {v : X} (hv : v ∈ P.vel x) :
    ‖(v, P.rate x)‖ ≤ P.C := P.speed_exists.choose_spec.right x hx v hv

/-! ## Relaxed paths

We specify admissibility entirely in terms of bounds on the
increments on all subintervals. Each bound is local to a ball (big
enough to contain every path from the given starting point for the
duration of the step, plus the slack). The increment per unit time,
tested against any linear functional, must not exceed the supremum
of the same functional on extended velocities in that ball.
-/

structure Step (δ d : ℝ) (p q : Z) : Prop where
  lip : dist p q ≤ P.C * d
  test (x : X) (r : ℝ) (l : Z →L[ℝ] ℝ) (b : ℝ) :
    (∀ y ∈ P.R.K, dist y x < r → ∀ v ∈ P.vel y, l (v, P.rate y) ≤ b) →
    dist p.1 x + P.C * d + δ < r →
    l (q - p) ≤ d * b

def Path (δ : ℝ) (p : ℝ → Z) (I : Set ℝ) : Prop :=
  ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → P.Step δ (t - s) (p s) (p t)

variable {P}
variable {δ : ℝ}

theorem Step.zero (p : Z) : P.Step δ 0 p p := by
  constructor
  · simp
  · intros; simp

theorem Step.trans {d d' : ℝ} {p q u : Z} (h : P.Step δ d p q) (h' : P.Step δ d' q u) :
    P.Step δ (d + d') p u := by
  constructor
  · rw [mul_add]
    exact (dist_triangle ..).trans (add_le_add h.lip h'.lip)
  · intro x r l b hmax hin
    have h₁ : dist p.1 x + P.C * d + δ < r := by
      linarith only [hin, dist_nonneg.trans h'.lip]
    have h₂ : dist q.1 x + P.C * d' + δ < r := by
      have : dist q.1 p.1 ≤ P.C * d := by
        rw [dist_comm]
        exact (le_max_left ..).trans h.lip
      linarith only [hin, this, dist_triangle q.1 p.1 x]
    rw [← sub_add_sub_cancel u q, add_comm (u - q), map_add, add_mul]
    exact add_le_add (h.test _ _ _ _ hmax h₁) (h'.test _ _ _ _ hmax h₂)

theorem Step.shift {d : ℝ} {p q : Z} (h : P.Step δ d p q) (n : ℤ) (c : ℝ) :
    P.Step δ d (p + (n • P.R.step, c)) (q + (n • P.R.step, c)) := by
  constructor
  · simpa using h.lip
  · intro x r l b hmax hin
    rw [add_sub_add_right_eq_sub]
    apply h.test (x - n • P.R.step) r
    · intro y hy hyd v hv
      rw [← P.rate_per.zsmul n y]
      exact hmax _ (show 0 ≤ P.R.rho _ by rw [P.R.periodic.zsmul n]; exact hy)
        (by rwa [← dist_sub_eq_dist_add_right]) v ⟨hv.1, (P.w.periodic.zsmul n y).symm ▸ hv.2⟩
    · rwa [dist_sub_eq_dist_add_right]

theorem Path.lip {p : ℝ → Z} {I : Set ℝ} (h : P.Path δ p I) :
    LipschitzOnWith ⟨P.C, P.pos.le⟩ p I := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact (h hs ht hst).lip
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts), dist_comm]
    exact (h ht hs hts).lip

/-- A nontrivial step forces the starting point to be close to the region. -/
theorem Step.near {d r : ℝ} {p q : Z} (h : P.Step δ d p q) (hd : 0 < d)
    (hr : P.C * d + δ < r) : ∃ x ∈ P.R.K, dist x p.1 < r := by
  by_contra! bad
  have := h.test p.1 r 0 (-1)
    (fun _ hx hh => False.elim <| not_le.mpr hh <| bad _ hx) (by simpa)
  simp [hd.not_ge] at this

/-- Step constraints pass to limits. -/
theorem Step.limit {ι : Type} {F : Filter ι} [F.NeBot]
    {δ : ι → ℝ} {δ₀ : ℝ} {p q : ι → Z} {p₀ q₀ : Z} {d : ℝ}
    (hδ : Tendsto δ F (𝓝 δ₀)) (hp : Tendsto p F (𝓝 p₀)) (hq : Tendsto q F (𝓝 q₀))
    (h : ∀ᶠ i in F, P.Step (δ i) d (p i) (q i)) :
    P.Step δ₀ d p₀ q₀ := by
  constructor
  · exact le_of_tendsto (hp.dist hq) (h.mono fun _ hi => hi.lip)
  · intro x r l b hmax hin
    apply le_of_tendsto ((l.continuous.tendsto _).comp (hq.sub hp))
    filter_upwards [h, ((((hp.fst_nhds.dist tendsto_const_nhds).add_const _).add hδ).eventually
      (gt_mem_nhds hin))] with i hi hi'
    exact hi.test _ _ _ _ hmax hi'

/-! ## Why an infinite exact path must lose reward -/

variable {p : ℝ → Z}

theorem Path.mem (h : P.Path 0 p univ) (s : ℝ) : (p s).1 ∈ P.R.K := by
  rw [← P.R.isClosed_K.closure_eq, Metric.mem_closure_iff]
  intro r hr
  obtain ⟨d, hd, hdr⟩ := exists_between (div_pos hr P.pos)
  have step := h (mem_univ s) (mem_univ _) (le_add_of_nonneg_right hd.le)
  rw [add_sub_cancel_left] at step
  obtain ⟨x, hx, hx'⟩ := step.near hd (by rw [add_zero]; exact (lt_div_iff₀' P.pos).mp hdr)
  exact ⟨x, hx, by rwa [dist_comm]⟩

/-- Right test inequality from the strict bound just at the point. -/
theorem Path.right (h : P.Path 0 p univ) (s : ℝ)
    (l : Z →L[ℝ] ℝ) (b : ℝ)
    (hb : ∀ v ∈ P.vel (p s).1, l (v, P.rate (p s).1) < b) :
    ∀ᶠ t in 𝓝[>] s, l (p t - p s) ≤ (t - s) * b := by
  -- Strict bounds persist locally by closed graph and bounded velocities.
  have hopen := P.w.closed.isOpen_compl.union
    (isOpen_lt (l.continuous.comp (continuous_snd.prodMk (P.rate_cont.comp continuous_fst)))
      (continuous_const (y := b)))
  obtain ⟨U, V, hU, -, hU', hV, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (p s).1)) (isCompact_closedBall 0 P.C) hopen (by
      rintro ⟨x, v⟩ ⟨rfl, -⟩
      exact or_iff_not_imp_left.mpr fun hv => hb _ (not_not.mp hv).2)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hU' rfl))
  have lt : ∀ᶠ t in 𝓝[>] s, P.C * (t - s) < r :=
    ((tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const s)))
      |>.eventually (gt_mem_nhds (by simpa)))
  filter_upwards [self_mem_nhdsWithin, lt] with t hst ht
  change s < t at hst
  refine (h (mem_univ s) (mem_univ t) hst.le).test (p s).1 r l b ?_ (by simpa)
  intro y hy hyr v hv
  have hvc : v ∈ Metric.closedBall (0 : X) P.C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_max_left ..).trans (P.speed hy hv)
  rcases hUV (a := (y, v)) ⟨hrU hyr, hV hvc⟩ with hbad | hlt
  · exact (hbad ⟨hy, hv⟩).elim
  · exact le_of_lt hlt

/-- Right test inequalities force the exact velocity constraint. -/
theorem Path.deriv (h : P.Path 0 p univ) (s : ℝ)
    (v : X) (hv : HasDerivAt (fun t => (p t).1) v s) : v ∈ P.vel (p s).1 := by
  have hx := h.mem s
  have hc : IsClosed (P.vel (p s).1) := by
    simpa [preimage_ofPred_eq, hx, vel] using
      P.w.closed.preimage (continuous_const (y := (p s).1) |>.prodMk continuous_id')
  by_contra hnv
  obtain ⟨l, b, hb, hv'⟩ :=
    geometric_hahn_banach_closed_point (P.w.convex _ hx) hc hnv
  apply not_le.mpr hv'
  have lim := (hasDerivAt_iff_tendsto_slope_left_right.mp hv).2
  apply le_of_tendsto ((l.continuous.tendsto _).comp lim)
  filter_upwards [h.right s (l.comp (.fst ℝ X ℝ)) b hb, self_mem_nhdsWithin] with t ht hst
  rw [Function.comp_apply, slope_def_module, map_smul, smul_eq_mul, inv_mul_le_iff₀
    (sub_pos.mpr hst)]
  exact ht

/-- Apply qualitative attraction to the path in state space (forgetting
reward). Then the right test forces accumulated reward to go negative:
otherwise, adding a small positive linear function, a minimum would be attained
on the tail, contradicting the test at that point. -/
theorem Path.loses (h : P.Path 0 p univ) : ¬ (∀ s ≥ 0, 0 ≤ (p s).2) := by
  intro hn
  have lim : Tendsto (fun s => P.rate (p s).1) atTop (𝓝 (-P.ε)) := by
    have lip := LipschitzWith.prod_fst.comp_lipschitzOnWith h.lip
    have := P.w.attract _ ⟨_, lipschitzOnWith_univ.mp lip⟩ h.mem h.deriv
    simpa [rate] using ((this.const_mul P.B).sub_const P.ε)
  obtain ⟨a, ha⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop 0).and <| lim.eventually
      (gt_mem_nhds (show -P.ε < -(P.ε / 2) from neg_lt_neg (half_lt_self P.hε)))
  let f (s : ℝ) := (p s).2 + s * (P.ε / 4)
  have hε4 : 0 < P.ε / 4 := div_pos P.hε (by norm_num)
  -- Choose b large so f(b) > f(a).
  obtain ⟨b, hb⟩ := exists_gt (max a (f a / (P.ε / 4)))
  obtain ⟨hab, hb⟩ := max_lt_iff.mp hb
  have fc : ContinuousOn f (Icc a b) :=
    (h.lip.continuousOn.snd.mono (subset_univ _)).add
      (continuousOn_id.mul continuousOn_const)
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) fc
  have hsb : s < b := hs.2.lt_of_ne <| by
    rintro rfl
    exact not_lt_of_ge (hmin (left_mem_Icc.mpr hab.le)) <|
      ((div_lt_iff₀ hε4).mp hb).trans_le <|
      le_add_of_nonneg_left (hn _ (ha _ hs.1).1)
  have ht := h.right s (.snd ℝ X ℝ) _ (fun _ _ => (ha s hs.1).2)
  obtain ⟨t, ht', hst, htb⟩ := (ht.and (Ioo_mem_nhdsGT hsb)).exists
  apply not_lt_of_ge (show f s ≤ f t from hmin ⟨hs.1.trans hst.le, htb.le⟩)
  change (p t).2 - (p s).2 ≤ _ at ht'
  dsimp [f]
  linarith only [ht', mul_pos (sub_pos.mpr hst) P.hε]

/-! ## A uniform bound on obtainable reward -/

/-- Normalizing a hypothetical sequence of paths with unbounded reward.
Recenter at a minimum of accumulated reward (on all but an
initial segment). Both parts can be made long, and the new midpoint
can be placed in a fixed bounded set by translation. -/
theorem normalized (P : Problem) :
    ∃ D : ℝ, ∀ δ ≤ 1,
      (∀ M : ℝ, ∃ a b : ℝ, a ≤ b ∧ ∃ p, P.Path δ p (Icc a b) ∧ M < (p b).2 - (p a).2) →
      ∀ T ≥ 1, ∃ q, P.Path δ q (Icc (-T) T) ∧ ‖q 0‖ ≤ D ∧ ∀ s ∈ Icc 0 T, 0 ≤ (q s).2 := by
  obtain ⟨D, hD⟩ := P.R.cell_compact.exists_bound_of_continuousOn continuousOn_id
  refine ⟨max (P.C + 2 + D) 0, ?_⟩
  intro δ hδ unbounded T hT
  obtain ⟨a, b, hab, p, hp, hgain⟩ := unbounded (2 * (P.C * T))
  have lip {s t} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      (p t).2 - (p s).2 ≤ P.C * (t - s) :=
    (Real.sub_le_dist ..).trans <| by
      rw [dist_comm]
      exact (le_max_right ..).trans (hp hs ht hst).lip
  have h0 : 0 ≤ T := zero_le_one.trans hT
  have hT' : a ≤ a + T := le_add_of_nonneg_right h0
  have hab' : a + T ≤ b := by
    rw [add_comm, ← le_sub_iff_add_le]
    apply le_of_mul_le_mul_left _ P.pos
    linarith only [lip (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab,
      hgain, mul_nonneg P.pos.le h0]
  obtain ⟨u, hu, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab')
      (hp.lip.continuousOn.snd.mono (Icc_subset_Icc hT' le_rfl))
  have hu' : u ∈ Icc a b := ⟨hT'.trans hu.1, hu.2⟩
  have hub : u + T ≤ b := by
    have h₁ : (p u).2 ≤ (p (a + T)).2 := hmin (left_mem_Icc.mpr hab')
    rw [add_comm, ← le_sub_iff_add_le]
    apply le_of_mul_le_mul_left _ P.pos
    linarith only [lip (left_mem_Icc.mpr hab) ⟨hT', hab'⟩ hT',
      lip hu' (right_mem_Icc.mpr hab) hu.2, h₁, hgain]
  have inI {s : ℝ} (hs : s ∈ Icc (-T) T) : u + s ∈ Icc a b :=
    ⟨by linarith only [hs.1, hu.1], (add_le_add_right hs.2 u).trans hub⟩
  have step := hp hu' (inI ⟨by linarith only [h0], hT⟩) (le_add_of_nonneg_right zero_le_one)
  rw [add_sub_cancel_left] at step
  obtain ⟨x, hx, hnear⟩ := step.near (r := P.C + 2) zero_lt_one (by linarith only [hδ])
  obtain ⟨n, hn⟩ := P.R.exists_add_zsmul_mem_cell hx
  refine ⟨fun s => p (u + s) + (n • P.R.step, -(p u).2), ?_, ?_, ?_⟩
  · intro s hs t ht hst
    simpa using (hp (inI hs) (inI ht) (add_le_add_right hst u)).shift n (-(p u).2)
  · simp only [add_zero, Prod.norm_def, Prod.snd_add, Prod.fst_add, add_neg_cancel, norm_zero]
    refine max_le_max ?_ le_rfl
    apply (norm_le_norm_add_norm_sub (x + n • P.R.step) _).trans
    rw [add_sub_add_right_eq_sub, ← dist_eq_norm]
    rw [add_comm _ D]
    exact add_le_add (hD _ hn) hnear.le
  · intro s hs
    have h : u + s ∈ Icc (a + T) b :=
      ⟨hu.1.trans (le_add_of_nonneg_right hs.1), (add_le_add_right hs.2 u).trans hub⟩
    simpa [← sub_eq_add_neg] using hmin h

/-- At some strictly positive slack the total reward is uniformly bounded above. -/
theorem bounded (P : Problem) :
    ∃ δ > 0, ∃ M : ℝ, ∀ ⦃a b⦄, a ≤ b → ∀ ⦃p⦄, P.Path δ p (Icc a b) →
      (p b).2 - (p a).2 ≤ M := by
  by_contra! bad
  obtain ⟨D, hD⟩ := P.normalized
  have hone (i : ℕ) : 1 ≤ (i : ℝ) + 1 := by simp
  choose p path start reward using fun i : ℕ =>
    hD _ (one_div_le_one_div_of_le zero_lt_one (hone i) |>.trans (by simp)) (bad _ (by positivity))
      _ (hone i)
  -- Pass to an ultralimit, pointwise.
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have win (s : ℝ) : ∀ᶠ (i : ℕ) in U, s ∈ Icc (-((i : ℝ) + 1)) ((i : ℝ) + 1) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left (Ultrafilter.of_le _)
      |>.eventually (eventually_ge_atTop |s|)).mono fun _ hi =>
      abs_le.mp (hi.trans (le_add_of_nonneg_right zero_le_one))
  have ex (s : ℝ) : ∃ z, Tendsto (fun i => p i s) U (𝓝 z) := by
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : Z) (D + P.C * dist s 0)).ultrafilter_le_nhds'
      (U.map fun i => p i s) (show ∀ᶠ i in U, p i s ∈ _ by
        filter_upwards [win s, win 0] with i hi hi0
        have := (path i).lip.dist_le_mul s hi 0 hi0
        rw [Metric.mem_closedBall]
        exact (dist_triangle _ (p i 0) _).trans
          (by rw [dist_zero_right, add_comm D]; exact add_le_add this (start i)))
    exact ⟨z, hz⟩
  choose q hq using ex
  have h : P.Path 0 q univ := by
    intro s hs t ht hst
    exact Step.limit (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _))
      (hq s) (hq t)
      (((win s).and (win t)).mono fun i hi => path i hi.1 hi.2 hst)
  exact h.loses fun s hs =>
    ge_of_tendsto (hq s).snd_nhds ((win s).mono fun i hi => reward i s ⟨hs, hi.2⟩)

/-! ## Straight segments and concatenation -/

variable {a b c : ℝ}

theorem straight {x : X} (hx : x ∈ P.R.K) {v : X} (hv : v ∈ P.vel x)
    (line : ∀ s ∈ Icc a b, p s = p a + (s - a) • (v, P.rate x))
    (near : dist x (p a).1 + P.C * (b - a) ≤ δ) :
    P.Path δ p (Icc a b) := by
  have sub {s t} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      p t - p s = (t - s) • (v, P.rate x) := by
    rw [line t ht, line s hs, add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right]
  have lip {s t} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      dist (p s) (p t) ≤ P.C * (t - s) := by
    rw [dist_comm, dist_eq_norm, sub hs ht, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hst), mul_comm P.C]
    exact mul_le_mul_of_nonneg_left (P.speed hx hv) (sub_nonneg.mpr hst)
  intro s hs t ht hst
  refine ⟨lip hs ht hst, ?_⟩
  intro y r l B hmax hin
  have hdist : dist (p a).1 (p s).1 ≤ P.C * (b - a) :=
    (le_max_left ..).trans <| (lip (left_mem_Icc.mpr (hs.1.trans hs.2)) hs hs.1).trans <|
      mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 _) P.pos.le
  have hxy : dist x y < r := by
    linarith only [hdist, near, hin, mul_nonneg P.pos.le (sub_nonneg.mpr hst),
      dist_triangle x (p a).1 (p s).1, dist_triangle x (p s).1 y]
  rw [sub hs ht, map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hmax _ hx hxy _ hv) (sub_nonneg.mpr hst)

theorem Path.glue (left : P.Path δ p (Icc a b)) (right : P.Path δ p (Icc b c)) :
    P.Path δ p (Icc a c) := by
  intro s hs t ht hst
  rcases le_total b s with hbs | hsb
  · exact right ⟨hbs, hs.2⟩ ⟨hbs.trans hst, ht.2⟩ hst
  rcases le_total t b with htb | hbt
  · exact left ⟨hs.1, hsb⟩ ⟨ht.1, htb⟩ hst
  rw [show t - s = b - s + (t - b) by abel]
  exact (left ⟨hs.1, hsb⟩ ⟨hs.1.trans hsb, le_rfl⟩ hsb).trans
    (right ⟨le_rfl, hbt.trans ht.2⟩ ⟨hbt, ht.2⟩ hbt)

/-! ## The rough escape function -/

variable (P)

/-- Achievable rewards, starting within δ/3 of x. Such an open
tolerance is just to simplify measurability. -/
def rewards (δ : ℝ) (x : X) : Set ℝ :=
  {r | ∃ a b, a ≤ b ∧ ∃ p, P.Path δ p (Icc a b) ∧ dist x (p a).1 < δ / 3 ∧ r = (p b).2 - (p a).2}

def value (δ : ℝ) (x : X) : ℝ := sSup (P.rewards δ x)

theorem rewards_zero (hδ : 0 < δ) (x : X) : 0 ∈ P.rewards δ x := by
  refine ⟨0, 0, le_rfl, fun _ => (x, 0), ?_, by simpa, by simp⟩
  intro s hs t ht _
  rw [hs.2.antisymm hs.1, ht.2.antisymm ht.1, sub_self]
  exact Step.zero _

theorem rewards_shift (x : X) (n : ℤ) :
    P.rewards δ x ⊆ P.rewards δ (x + n • P.R.step) := by
  rintro _ ⟨a, b, hab, p, hp, hx, rfl⟩
  refine ⟨a, b, hab, fun t => p t + (n • P.R.step, 0), ?_, by simpa, by simp⟩
  exact fun _ hs _ ht hst => (hp hs ht hst).shift ..

theorem value_per : Function.Periodic (P.value δ) P.R.step := by
  intro x
  apply congrArg sSup
  exact Subset.antisymm (by simpa using P.rewards_shift (x + P.R.step) (-1))
    (by simpa using P.rewards_shift x 1)

theorem value_lsc (hδ : 0 < δ) (hb : ∀ x, BddAbove (P.rewards δ x)) :
    LowerSemicontinuous (P.value δ) := by
  intro x r hr
  obtain ⟨_, ⟨a, b, hab, p, hp, hx, rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup ⟨_, P.rewards_zero hδ x⟩ hr
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hx)] with y hy
  exact hlt.trans_le (le_csSup (hb y) ⟨a, b, hab, p, hp, hy, rfl⟩)

/-- The Bellman inequality. Because of slack, we can test with velocities
valid at *nearby* points. -/
theorem value_step (hδ : 0 < δ) (hb : ∀ x, BddAbove (P.rewards δ x))
    {x : X} (hx : x ∈ P.R.K) {v : X} (hv : v ∈ P.vel x) {y : X} (hy : dist x y < δ / 3)
    {d : ℝ} (hd : 0 ≤ d) (hsmall : P.C * d < δ / 3) :
    P.value δ (y + d • v) ≤ P.value δ y - d * P.rate x := by
  apply csSup_le ⟨_, P.rewards_zero hδ _⟩
  rintro _ ⟨a, b, hab, p, hp, hnear, rfl⟩
  -- Prepend a straight segment.
  let w := (v, P.rate x)
  let q (s : ℝ) := if a ≤ s then p s else p a + (s - a) • w
  have hq {s} (h : s ≤ a) : q s = p a + (s - a) • w := by
    rcases h.eq_or_lt with rfl | hlt
    · simp [q]
    · exact ite_eq_right hlt.not_ge
  have start : q (a - d) = p a - d • w := by rw [hq (sub_le_self _ hd)]; simp [sub_eq_add_neg]
  have hyq : dist y (q (a - d)).1 < δ / 3 := by simpa [start, w] using hnear
  rw [le_sub_iff_add_le]
  refine le_csSup (hb y) ⟨a - d, b, (sub_le_self a hd).trans hab, q, ?_, hyq, ?_⟩
  · apply Path.glue (b := a)
    · apply straight hx hv
      · intro s hs
        rw [hq hs.2, start, show s - (a - d) = d + (s - a) by abel, add_smul, ← add_assoc,
          sub_add_cancel]
      · rw [sub_sub_cancel]
        linarith only [dist_triangle x y (q (a - d)).1, hyq, hy, hsmall]
    · intro s hs t ht hst
      simpa only [q, ite_eq_left hs.1, ite_eq_left ht.1] using hp hs ht hst
  · rw [start, show q b = p b from ite_eq_left hab]
    change (p b).2 - (p a).2 + d * P.rate x = (p b).2 - ((p a).2 - d * P.rate x)
    abel

/-! ## Smoothing -/

open MeasureTheory
open scoped Convolution

-- Smooth a rough periodic function, preserving inequalities between translates.

theorem smooth (f : X → ℝ) (s : X)
    (per : Function.Periodic f s) (hf : LocallyIntegrable f Measure.addHaar)
    {r : ℝ} (hr : 0 < r) :
    ∃ g, Function.Periodic g s ∧ ContDiff ℝ 1 g ∧
      ∀ (x v : X) (b : ℝ), (∀ y, dist x y < r → f (y + v) ≤ f y - b) →
        g (x + v) ≤ g x - b := by
  let φ : ContDiffBump (0 : X) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let μ : Measure X := Measure.addHaar
  let L := ContinuousLinearMap.mul ℝ ℝ
  refine ⟨φ.normed μ ⋆[L, μ] f, ?_,
    φ.hasCompactSupport_normed.contDiff_convolution_left (n := 1) _ φ.contDiff_normed hf, ?_⟩
  · intro x
    rw [convolution_def, convolution_def]
    exact integral_congr_ae (Eventually.of_forall fun t => by
      dsimp only
      rw [show x + s - t = x - t + s by abel, per])
  · intro x v b hb
    have hi (x : X) : Integrable (fun t => φ.normed μ t * f (x - t)) μ :=
      φ.hasCompactSupport_normed.convolutionExists_left L φ.continuous_normed hf x
    change (∫ t, φ.normed μ t * f (x + v - t) ∂μ) ≤ (∫ t, φ.normed μ t * f (x - t) ∂μ) - b
    rw [← φ.integral_normed_smul μ b, ← integral_sub (hi x) (φ.integrable_normed.smul_const b)]
    apply integral_mono (hi _) ((hi _).sub (φ.integrable_normed.smul_const _))
    intro t
    dsimp only [Pi.sub_apply]
    rw [smul_eq_mul, ← mul_sub, show x + v - t = x - t + v by abel]
    by_cases ht : φ.normed μ t = 0
    · simp [ht]
    · have := φ.support_normed_eq.subset (Function.mem_support.mpr ht)
      have : dist x (x - t) < r := by simpa [Metric.mem_ball, φ] using this
      exact mul_le_mul_of_nonneg_left (hb _ this) (φ.nonneg_normed t)

theorem solve_unit :
    ∃ g, Function.Periodic g P.R.step ∧ ContDiff ℝ 1 g ∧
      ∀ x ∈ P.R.K, ∀ v ∈ P.vel x, fderiv ℝ g x v ≤ -P.rate x := by
  obtain ⟨δ, hδ, M, hM⟩ := P.bounded
  have bound (x) : M ∈ upperBounds (P.rewards δ x) := by
    rintro _ ⟨a, b, hab, p, hp, -, rfl⟩
    exact hM hab hp
  have hb (x) : BddAbove (P.rewards δ x) := ⟨M, bound x⟩
  have hf : LocallyIntegrable (P.value δ) Measure.addHaar := by
    apply (continuous_const (y := M)).locallyIntegrable.mono
      (P.value_lsc hδ hb).measurable.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    have h₀ := P.rewards_zero hδ x
    have : 0 ≤ P.value δ x := le_csSup (hb x) h₀
    rw [Real.norm_eq_abs, abs_of_nonneg this]
    exact (csSup_le ⟨_, h₀⟩ (bound x)).trans (Real.le_norm_self _)
  have hr : 0 < δ / 3 := by positivity
  obtain ⟨g, per, hg, h⟩ := smooth _ _ P.value_per hf hr
  refine ⟨g, per, hg, ?_⟩
  intro x hx v hv
  have der : HasDerivAt (fun d : ℝ => g (x + d • v)) (fderiv ℝ g x v) 0 := by
    have dv := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    simpa using! (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ dv
  apply le_of_tendsto der.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr P.pos)] with d hd
  have step := h x (d • v) (d * P.rate x) fun y hy =>
    P.value_step hδ hb hx hv hy hd.1.le ((lt_div_iff₀' P.pos).mp hd.2)
  rw [smul_eq_mul, zero_add, zero_smul, add_zero, inv_mul_le_iff₀ hd.1]
  linarith only [step]

end Problem
end Escape
end

open Extensions

/-- Qualitative attraction implies existence of periodic escape functions. -/
public theorem WeakEscape.escape {R : Region} {causal : V 4 → V 4 → Prop} {penalty : V 4 → ℝ}
    (w : WeakEscape R causal penalty) : EscapeFor R causal penalty := by
  intro ε hε B
  let P : Escape.Problem := ⟨R, causal, penalty, ε, B, w, hε⟩
  obtain ⟨g, per, hg, h⟩ := P.solve_unit
  refine ⟨g, per, hg, ?_⟩
  intro x hx v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  have ht := w.time_pos x hx v hv hv0
  have hn := w.smul x hx v hv _ (inv_pos.mpr ht)
  have := h x hx _ ⟨by simp [ht.ne'], hn⟩
  rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ ht] at this
  rw [mul_comm, ← neg_sub]
  exact this

public theorem makeWaveEscapeAPI : WaveEscapeAPI := by
  constructor
  intro R g d cg pg hg cd pd att
  have hs (x) (hx : x ∈ R.K) : Sliced (g x)⁻¹ := by
    obtain ⟨lor, neg⟩ := hg x hx
    exact ⟨lor.inv, by rw [lor.inv_inv]; exact neg⟩
  have ci : ContinuousOn (fun x => (g x)⁻¹) R.K :=
    cg.matrix_inv (fun x hx => (hg x hx).1.det_ne)
  apply WeakEscape.escape
  refine ⟨pg.comp (fun m => (waveCone m).causal), cd, pd, fun x hx _ => (hs x hx).causal_pos,
    fun _ _ _ hv _ h => hv.smul h.le, ?_, ?_, ?_, att⟩
  · obtain ⟨C, -, hC⟩ := exists_uniform_speed (R.image_compact (pg.comp (·⁻¹)) ci)
      (by rintro _ ⟨x, hx, rfl⟩; exact hs x hx)
    refine ⟨C, fun x hx v hv hv' => ?_⟩
    simpa only [hv, abs_one, mul_one] using
      subset_of_mem_nhdsSet hC ⟨x, hx, rfl⟩ v hv'.1
  · have S : IsClosed {p : V 4 × V 4 | p.1 ∈ R.K ∧ p.2 0 = 1} :=
      (R.isClosed_K.preimage continuous_fst).inter
        (isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const)
    simp only [← and_assoc]
    exact ContinuousOn.preimage_isClosed_of_isClosed
      (((ci.cone_ofSlice hs).comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
        continuous_snd.continuousOn) S Cone.isClosed_causal
  · rintro x hx v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ a b ha hb he
    refine ⟨?_, (hs x hx).good.convex_causal hv' hw' ha hb he⟩
    simpa [hv, hw] using he

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gate.makeWaveEscapeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
