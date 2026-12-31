module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Holomorphy (PRS I, for constructing the meromorphic shooting system)

Complex normed space lemmas about maps on open sets, using `DifferentiableOn ℂ`
as the sole notion of holomorphy. We need Banach spaces of parameters and
Banach targets like `C(K, G)` and `E →L[ℂ] G`. Also integrals with integrable
domination on the *function* (not its derivative).

Idea: use a **closed inequality involving three increments**, with no derivatives
appearing. It holds for bounded holomorphic maps on balls by Schwarz, yet is
strong enough to recover the existence of a bounded complex-linear derivative.
This one estimate propagates through:
* locally bounded pointwise limits;
* integration;
* norm-testing families of linear maps.
One can combine the first and last to see that the derivative is holomorphic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Holo

set_option autoImplicit false

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

-- Prefer normed paths here for performance.

attribute [local instance 1001]
  NormedAddCommGroup.toAddCommGroup NormedAddCommGroup.toSeminormedAddCommGroup
  NormedSpace.toModule

universe u v

variable {E : Type u} {F : Type v} {G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {f : E → F} {x : E} {s : Set E} {r M : ℝ}

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
private theorem maps (hr : 0 < r) (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ M) :
    MapsTo f (ball x r) (closedBall (f x) (2 * M)) := by
  intro y hy
  rw [mem_closedBall, dist_eq_norm, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hb y hy) (hb x (mem_ball_self hr)))

theorem norm_fderiv_le (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ M) : ‖fderiv ℂ f x‖ ≤ 2 * M / r :=
  Complex.norm_fderiv_le_div_of_mapsTo_ball hd (maps hr hb) hr

theorem schwarz (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ M) {y : E} (hy : y ∈ ball x r) :
    ‖f y - f x‖ ≤ 2 * M / r * ‖y - x‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact Complex.dist_le_div_mul_dist_of_mapsTo_ball hd (maps hr hb) hy

theorem remainder_le (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ M) {y : E} (hy : y ∈ ball x r) :
    ‖f y - f x - fderiv ℂ f x (y - x)‖ ≤ 4 * M * (‖y - x‖ / r) ^ 2 := by
  let A := fderiv ℂ f x
  let g (z : E) := f z - f x - A (z - x)
  have h0 : g x = 0 := by simp [g]
  suffices dist (g y) (g x) ≤ 4 * M * (dist y x / r) ^ (1 + 1 : ℕ) by
    rwa [h0, dist_zero_right, dist_eq_norm] at this
  refine Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO ?_ ?_ ?_ hy
  · exact (hd.sub_const _).sub
      (A.differentiable.comp_differentiableOn (differentiableOn_id.sub_const x))
  · intro z hz
    rw [mem_closedBall, h0, dist_zero_right]
    calc
      ‖g z‖ ≤ ‖f z - f x‖ + ‖A (z - x)‖ := norm_sub_le ..
      _ ≤ 2 * M + ‖A‖ * r := by
        apply add_le_add
        · exact mem_closedBall_iff_norm.mp (maps hr hb hz)
        exact A.le_opNorm_of_le (mem_ball_iff_norm.mp hz).le
      _ ≤ 2 * M + 2 * M := add_le_add_right ((le_div_iff₀ hr).mp (norm_fderiv_le hr hd hb)) _
      _ = _ := by ring
  · simp only [h0, sub_zero, pow_one]
    exact ((hd.differentiableAt (ball_mem_nhds x hr)).hasFDerivAt.isLittleO).norm_right

/-! ## The closed triple-increment criterion -/

private def step (f : E → F) (x v : E) (t : ℂ) :=
  t⁻¹ • (f (x + t • v) - f x)

private def OK (x : E) (r : ℝ) (v : E) (t : ℂ) :=
  t ≠ 0 ∧ x + t • v ∈ ball x r

private def err (r : ℝ) (v : E) (t : ℂ) :=
  4 * ‖t‖ * (‖v‖ / r) ^ 2

private theorem step_est (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ M) {v : E} {t : ℂ} (ht : OK x r v t) :
    ‖step f x v t - fderiv ℂ f x v‖ ≤ M * err r v t := by
  have h := remainder_le hr hd hb ht.2
  rw [add_sub_cancel_left, map_smul, norm_smul] at h
  rw [← mul_le_mul_iff_right₀ (norm_pos_iff.mpr ht.1), ← norm_smul, step,
    smul_sub, smul_inv_smul₀ ht.1]
  exact h.trans_eq (by unfold err; ring)

private def cost (r : ℝ) (v w p : E) (c t u z : ℂ) :=
  err r v t + ‖c‖ * err r w u + err r p z + 2 / r * ‖v + c • w - p‖

-- If `f` has a derivative of norm ≤ 2M/r, and each directional slope is close to
-- this derivative in the sense of `step_est`, we can test that assertion on
-- linear combinations of three slopes and get this closed condition.

private def Triple (f : E → F) (x : E) (r M : ℝ) : Prop :=
  ∀ ⦃v w p : E⦄ ⦃t u z : ℂ⦄ (c : ℂ), OK x r v t → OK x r w u → OK x r p z →
    ‖step f x v t + c • step f x w u - step f x p z‖ ≤ M * cost r v w p c t u z

private theorem triple (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ M) : Triple f x r M := by
  intro v w p t u z c hv hw hp
  let A := fderiv ℂ f x
  let d (v : E) (t : ℂ) := step f x v t - A v
  rw [show step f x v t + c • step f x w u - step f x p z =
          d v t + c • d w u - d p z + A (v + c • w - p) from by
        rw [map_sub, map_add, map_smul]; unfold d; rw [smul_sub]; abel]
  have hadd {x y : F} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
      ‖x + y‖ ≤ a + b := (norm_add_le ..).trans (add_le_add hx hy)
  unfold cost
  rw [mul_add, mul_add, mul_add, sub_eq_add_neg _ (d p z)]
  refine hadd (hadd (hadd (step_est hr hd hb hv) ?_) ?_) ?_
  · rw [norm_smul, mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (step_est hr hd hb hw) (norm_nonneg _)
  · rw [norm_neg]; exact step_est hr hd hb hp
  · rw [← mul_assoc, ← mul_div_assoc, mul_comm M]
    exact A.le_of_opNorm_le (norm_fderiv_le hr hd hb) _

private theorem punct : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_id'.mpr nhdsWithin_le_nhds

private theorem evOK (x : E) (hr : 0 < r) (v : E) :
    ∀ᶠ t in 𝓝[≠] 0, OK x r v t := by
  have : Tendsto (fun t : ℂ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
    simpa using punct.smul_const v |>.const_add x
  exact .and self_mem_nhdsWithin (this (ball_mem_nhds x hr))

omit [NormedSpace ℂ E] in
private theorem err_lim (r : ℝ) (v : E) :
    Tendsto (err r v) (𝓝[≠] 0) (𝓝 0) := by
  unfold err
  simpa using punct.norm.const_mul 4
    |>.mul_const ((‖v‖ / r) ^ 2)

private theorem pair (h : Triple f x r M) {v : E} {t u : ℂ}
    (ht : OK x r v t) (hu : OK x r v u) :
    ‖step f x v t - step f x v u‖ ≤ M * (err r v t + err r v u) := by
  simpa [cost] using h 0 ht ht hu

variable [CompleteSpace F]

private theorem limit_step (hr : 0 < r) (h : Triple f x r M) (v : E) :
    ∃ y, Tendsto (step f x v) (𝓝[≠] 0) (𝓝 y) := by
  rw [← cauchy_map_iff_exists_tendsto, cauchy_map_iff, tendsto_uniformity_iff_dist_tendsto_zero]
  have b : Tendsto (fun p : ℂ × ℂ => M * (err r v p.1 + err r v p.2))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 0) := by
    have e := err_lim r v
    simpa only [comp_apply, add_zero, mul_zero] using
      ((e.comp tendsto_fst).add (e.comp tendsto_snd)).const_mul M
  refine ⟨inferInstance, squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ b⟩
  filter_upwards [tendsto_fst.eventually (evOK x hr v), tendsto_snd.eventually (evOK x hr v)]
    with p hp hq
  rw [dist_eq_norm]
  exact pair h hp hq

-- By now the slopes are Cauchy for each direction. On sending all increments
-- to zero we get linearity and boundedness of the limit; sending just one to zero
-- gives back a quadratic remainder estimate.

private theorem of_triple (hr : 0 < r) (h : Triple f x r M) : DifferentiableAt ℂ f x := by
  choose A hA using limit_step hr h
  have bound (v w p : E) (c : ℂ) :
      ‖A v + c • A w - A p‖ ≤ M * (2 / r * ‖v + c • w - p‖) := by
    have he : Tendsto (fun t => cost r v w p c t t t) (𝓝[≠] 0)
        (𝓝 (2 / r * ‖v + c • w - p‖)) := by
      unfold cost
      simpa only [mul_zero, add_zero, zero_add] using
        (err_lim r v).add ((err_lim r w).const_mul ‖c‖) |>.add (err_lim r p)
          |>.add_const (2 / r * ‖v + c • w - p‖)
    refine le_of_tendsto_of_tendsto
      (((hA v).add ((hA w).const_smul c)).sub (hA p)).norm (he.const_mul M) ?_
    filter_upwards [evOK x hr v, evOK x hr w, evOK x hr p] with t hv hw hp
    exact h c hv hw hp
  have lin (v w : E) (c : ℂ) : A (v + c • w) = A v + c • A w := by
    symm
    simpa [sub_eq_zero] using bound v w (v + c • w) c
  have Z : A 0 = 0 := by
    simpa using lin 0 0 1
  let L : E →ₗ[ℂ] F :=
    { toFun := A
      map_add' := fun v w => by simpa using lin v w 1
      map_smul' := fun c w => by simpa [Z] using lin 0 w c }
  have hL (v : E) : ‖A v‖ ≤ M * (2 / r) * ‖v‖ := by
    simpa [Z, mul_assoc] using bound v 0 0 0
  refine ⟨L.mkContinuous _ hL, hasFDerivAt_iff_isLittleO_nhds_zero.mpr
    (Asymptotics.isLittleO_iff.mpr ?_)⟩
  intro c hc
  have e : Tendsto (fun v : E => M * 4 / r ^ 2 * ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : E)).const_mul (M * 4 / r ^ 2)
  filter_upwards [ball_mem_nhds (0 : E) hr, e (gt_mem_nhds hc)] with v hv hv'
  have ok : OK x r v 1 := ⟨one_ne_zero, by simpa [mem_ball_iff_norm] using hv⟩
  have bd : ‖step f x v 1 - A v‖ ≤ M * (err r v 1 + 0) :=
    le_of_tendsto_of_tendsto ((hA v).const_sub (step f x v 1)).norm
      (((err_lim r v).const_add _).const_mul M)
      ((evOK x hr v).mono fun _ hu => pair h ok hu)
  rw [step, inv_one, one_smul, one_smul, add_zero, err, norm_one] at bd
  refine bd.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_of_lt hv') (norm_nonneg v)))
  apply le_of_eq; ring

/-! ## Testing against a norming family -/

variable {ι : Type*}

omit [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F] in
theorem bound_of_continuousAt (h : ContinuousAt f x) :
    ∃ B, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ B :=
  ⟨‖f x‖ + 1, h.norm (ge_mem_nhds (lt_add_one _))⟩

/-- Obtain holomorphy from a norming family. -/
theorem of_test (T : ι → F →L[ℂ] G)
    (ht : ∀ i y, ‖T i y‖ ≤ ‖y‖)
    (hn : ∀ y, ∀ C : ℝ, 0 ≤ C → (∀ i, ‖T i y‖ ≤ C) → ‖y‖ ≤ C)
    (hs : IsOpen s)
    (hb : ∀ x ∈ s, ∃ B, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ B)
    (hd : ∀ i, DifferentiableOn ℂ (fun x => T i (f x)) s) :
    DifferentiableOn ℂ f s := by
  intro x hx
  obtain ⟨M, hM⟩ := hb x hx
  have M0 : 0 ≤ M := (norm_nonneg _).trans hM.self_of_nhds
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hs.mem_nhds hx) hM)
  refine (of_triple (M := M) hr ?_).differentiableWithinAt
  intro v w p t u z c hv hw hp
  have e (v : E) (t : ℂ) : 0 ≤ err r v t :=
    mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (sq_nonneg _)
  have k : 0 ≤ 2 / r := div_nonneg (by norm_num) hr.le
  have pos : 0 ≤ cost r v w p c t u z :=
    add_nonneg (add_nonneg (add_nonneg (e ..) (mul_nonneg (norm_nonneg _) (e ..))) (e ..))
      (mul_nonneg k (norm_nonneg _))
  refine hn _ _ (mul_nonneg M0 pos) (fun i => ?_)
  have h : Triple (fun x => T i (f x)) x r M :=
    triple hr ((hd i).mono (hball.trans inter_subset_left))
      (fun _ hy => (ht _ _).trans (hball hy).2)
  unfold step
  simp only [map_sub, map_add, map_smul]
  exact h c hv hw hp

theorem of_clm {f : E → G →L[ℂ] F} (hs : IsOpen s)
    (hb : ∀ x ∈ s, ∃ B, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ B)
    (hd : ∀ v, DifferentiableOn ℂ (fun x => f x v) s) :
    DifferentiableOn ℂ f s := by
  refine of_test (fun v : {v : G // ‖v‖ = 1} => ContinuousLinearMap.apply ℂ F v.val)
    ?_ ?_ hs hb (fun v => hd v.val)
  · intro v L
    exact (L.le_opNorm v.val).trans_eq (by rw [v.property, mul_one])
  · intro L C hC h
    exact ContinuousLinearMap.opNorm_le_of_unit_norm hC fun x hx => h ⟨x, hx⟩

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem of_continuousMap {f : E → C(K, F)} (hs : IsOpen s)
    (hb : ∀ x ∈ s, ∃ B, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ B)
    (hd : ∀ k, DifferentiableOn ℂ (fun x => f x k) s) :
    DifferentiableOn ℂ f s :=
  of_test (ContinuousMap.evalCLM ℂ) (fun k g => g.norm_coe_le_norm k)
    (fun g _ h => (g.norm_le h).mpr) hs hb hd

theorem of_uncurry {f : E → C(K, F)} (hs : IsOpen s)
    (hc : ContinuousOn (fun p : E × K => f p.1 p.2) (s ×ˢ univ))
    (hd : ∀ k, DifferentiableOn ℂ (fun x => f x k) s) :
    DifferentiableOn ℂ f s :=
  of_continuousMap hs
    (fun _ hx => bound_of_continuousAt <|
      (ContinuousMap.continuousOn_of_continuousOn_uncurry f hc).continuousAt (hs.mem_nhds hx))
    hd

theorem mkD {f : E → K → F} {d : C(K, F)} (hs : IsOpen s)
    (hc : ContinuousOn (uncurry f) (s ×ˢ univ))
    (hd : ∀ k, DifferentiableOn ℂ (fun x => f x k) s) :
    DifferentiableOn ℂ (fun x => ContinuousMap.mkD (f x) d) s := by
  have eq (x) (hx : x ∈ s) (k) : ContinuousMap.mkD (f x) d k = f x k :=
    ContinuousMap.mkD_apply_of_continuous <|
      hc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hx, trivial⟩)
  exact of_uncurry hs (hc.congr fun _ h => eq _ h.1 _) (fun _ => (hd _).congr fun x hx => eq x hx _)

/-- Operator-valued holomorphy with no continuity or bounds assumption. -/
theorem of_clm_banach [CompleteSpace G] {f : E → G →L[ℂ] F} (hs : IsOpen s)
    (hd : ∀ v, DifferentiableOn ℂ (fun x => f x v) s) : DifferentiableOn ℂ f s := by
  refine of_clm hs (fun x hx => ?_) hd
  by_contra h
  have bad (n : ℕ) : ∃ y ∈ ball x (1 / ((n : ℝ) + 1)), (n : ℝ) < ‖f y‖ := by
    by_contra! good
    exact h ⟨n, (eventually_mem_set.mpr (ball_mem_nhds _ (by positivity))).mono good⟩
  choose y hy hbad using bad
  have conv : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.mp (hy n)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have point (v : G) : ∃ C, ∀ n, ‖f (y n) v‖ ≤ C := by
    obtain ⟨C, hC⟩ := (((hd v).continuousOn.continuousAt (hs.mem_nhds hx)).tendsto.comp
      conv).norm.bddAbove_range
    exact ⟨C, fun n => hC (mem_range_self n)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n => f (y n)) point
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact hn.not_ge ((hbad n).le.trans (hC n))

/-! ## Limits -/

variable {g : ι → E → F} {l : Filter ι} [l.NeBot]

theorem at_of_tendsto (hr : 0 < r)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (g i) (ball x r))
    (hb : ∀ᶠ i in l, ∀ y ∈ ball x r, ‖g i y‖ ≤ M)
    (ht : ∀ y ∈ ball x r, Tendsto (fun i => g i y) l (𝓝 (f y))) :
    DifferentiableAt ℂ f x := by
  apply of_triple (M := M) hr
  have h {v : E} {t : ℂ} (hv : OK x r v t) :
      Tendsto (fun i => step (g i) x v t) l (𝓝 (step f x v t)) :=
    ((ht _ hv.2).sub (ht _ (mem_ball_self hr))).const_smul _
  intro v w p t u z c hv hw hp
  refine le_of_tendsto (((h hv).add ((h hw).const_smul c)).sub (h hp)).norm ?_
  filter_upwards [hd, hb] with i di bi
  exact triple hr di bi c hv hw hp

theorem of_tendstoLocallyUniformlyOn (hs : IsOpen s)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (g i) s)
    (ht : TendstoLocallyUniformlyOn g f l s) : DifferentiableOn ℂ f s := by
  have fc : ContinuousOn f s := ht.continuousOn (hd.mono (fun _ h => h.continuousOn)).frequently
  intro x hx
  obtain ⟨M, hb⟩ := bound_of_continuousAt (fc.continuousAt (hs.mem_nhds hx))
  obtain ⟨t, tn, conv⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp ht 1 one_pos x hx
  rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)] at tn
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (inter_mem (hs.mem_nhds hx) (inter_mem hb tn))
  refine (at_of_tendsto (M := M + 1) hr
    (hd.mono fun _ di => di.mono (h.trans inter_subset_left)) ?_
    (fun _ hy => ht.tendsto_at (h hy).1)).differentiableWithinAt
  filter_upwards [conv] with i hi y hy
  refine (norm_le_insert (f y) _).trans (add_le_add (h hy).2.1 ?_)
  rw [← dist_eq_norm]
  exact (hi _ (h hy).2.2).le

/-! ## Higher derivatives -/

omit [CompleteSpace F] in
private theorem exists_ball (hs : IsOpen s) (hd : DifferentiableOn ℂ f s) (hx : x ∈ s) :
    ∃ M, ∃ r > (0 : ℝ), ∀ y ∈ ball x r,
      ball y r ⊆ s ∧ ∀ z ∈ ball y r, ‖f z‖ ≤ M := by
  obtain ⟨M, hb⟩ := bound_of_continuousAt (hd.continuousOn.continuousAt (hs.mem_nhds hx))
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (inter_mem (hs.mem_nhds hx) hb)
  refine ⟨M, r / 2, half_pos hr, fun y hy => ?_⟩
  have sub : ball y (r / 2) ⊆ ball x r :=
    ball_subset_ball' ((add_le_add_right (mem_ball.mp hy).le _).trans_eq (add_halves r))
  exact ⟨fun _ hz => (h (sub hz)).1, fun _ hz => (h (sub hz)).2⟩

/-- The derivative is holomorphic: testing after applying to a vector
and using convergence of difference quotients. -/
theorem diff_fderiv (hs : IsOpen s) (hd : DifferentiableOn ℂ f s) :
    DifferentiableOn ℂ (fderiv ℂ f) s := by
  apply of_clm hs
  · intro x hx
    obtain ⟨M, r, hr, h⟩ := exists_ball hs hd hx
    refine ⟨2 * M / r, ?_⟩
    filter_upwards [ball_mem_nhds x hr] with y hy
    exact norm_fderiv_le hr (hd.mono (h y hy).1) (h y hy).2
  intro v x hx
  obtain ⟨M, r, hr, h⟩ := exists_ball hs hd hx
  have ok : ∀ᶠ t in 𝓝[≠] 0, ∀ y : E, OK y r v t := by
    filter_upwards [evOK x hr v] with t ht y
    simpa only [OK, mem_ball_iff_norm, add_sub_cancel_left] using ht
  refine (at_of_tendsto (g := fun t y => step f y v t) (l := 𝓝[≠] 0)
    (M := 2 * M / r * ‖v‖) hr ?_ ?_ ?_).differentiableWithinAt
  · filter_upwards [ok] with t ht
    unfold step
    exact ((hd.comp (differentiableOn_id.add_const _) (fun _ hy => (h _ hy).1 (ht _).2)).sub
      (hd.mono (h x (mem_ball_self hr)).1)).const_smul _
  · filter_upwards [ok] with t ht y hy
    have b := schwarz hr (hd.mono (h y hy).1) (h y hy).2 (ht y).2
    rw [add_sub_cancel_left, norm_smul, mul_left_comm] at b
    rwa [step, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (ht y).1)]
  · intro y hy
    rw [tendsto_iff_dist_tendsto_zero]
    have e := (err_lim r v).const_mul M
    rw [mul_zero] at e
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ e
    filter_upwards [ok] with t ht
    rw [dist_eq_norm]; exact step_est hr (hd.mono (h y hy).1) (h y hy).2 (ht y)

omit [CompleteSpace F] in
private theorem smooth_succ {n : ℕ} (hs : IsOpen s) (hd : DifferentiableOn ℂ f s)
    (h : ContDiffOn ℂ n (fderiv ℂ f) s) : ContDiffOn ℂ (n + 1 : ℕ) f s := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hs]
  exact ⟨hd, by simp, h⟩

private theorem smooth_aux
    {E : Type u} {F : Type (max u v)} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {s : Set E}
    (hs : IsOpen s) (hd : DifferentiableOn ℂ f s) (n : ℕ) :
    ContDiffOn ℂ n f s := by
  induction n generalizing F with
  | zero => rw [Nat.cast_zero, contDiffOn_zero]; exact hd.continuousOn
  | succ n ih => exact smooth_succ hs hd (ih (diff_fderiv hs hd))

theorem smooth (hs : IsOpen s) (hd : DifferentiableOn ℂ f s) :
    ContDiffOn ℂ ∞ f s := by
  apply contDiffOn_infty.mpr
  rintro (_|n)
  · rw [Nat.cast_zero, contDiffOn_zero]; exact hd.continuousOn
  · exact smooth_succ hs hd (smooth_aux.{u, v} hs (diff_fderiv hs hd) n)

theorem strict (hs : IsOpen s) (hd : DifferentiableOn ℂ f s) (hx : x ∈ s) :
    HasStrictFDerivAt f (fderiv ℂ f x) x :=
  ((smooth hs hd).contDiffAt (hs.mem_nhds hx)).hasStrictFDerivAt (by simp)

/-! ## Integration -/

variable [NormedSpace ℝ F] {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : E → α → F}

theorem at_integral (hs : s ∈ 𝓝 x)
    (hm : ∀ y ∈ s, AEStronglyMeasurable (g y) μ)
    (hd : ∀ᵐ i ∂μ, DifferentiableOn ℂ (fun y => g y i) s)
    {B : α → ℝ} (hB : Integrable B μ) (hb : ∀ᵐ i ∂μ, ∀ y ∈ s, ‖g y i‖ ≤ B i) :
    DifferentiableAt ℂ (fun y => ∫ i, g y i ∂μ) x := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hs
  apply of_triple (M := ∫ i, B i ∂μ) hr
  intro v w p t u z c hv hw hp
  let S (v : E) (t : ℂ) (i : α) := step (fun y => g y i) x v t
  have hi {y : E} (hy : y ∈ ball x r) : Integrable (g y) μ :=
    hB.mono' (hm _ (h hy)) (hb.mono fun _ bi => bi _ (h hy))
  have hi₀ := hi (mem_ball_self hr)
  have iS {v : E} {t : ℂ} (ok : OK x r v t) : Integrable (S v t) μ :=
    ((hi ok.2).sub hi₀).smul t⁻¹
  have eq {v : E} {t : ℂ} (ok : OK x r v t) :
      step (fun y => ∫ i, g y i ∂μ) x v t = ∫ i, S v t i ∂μ := by
    unfold S step
    rw [integral_smul, integral_sub (hi ok.2) hi₀]
  have cw : Integrable (fun i => c • S w u i) μ := (iS hw).smul c
  rw [eq hv, eq hw, eq hp, ← integral_smul, ← integral_add (iS hv) cw,
    ← integral_sub _ (iS hp), ← integral_mul_const]
  · refine norm_integral_le_of_norm_le (hB.mul_const _) ?_
    filter_upwards [hd, hb] with i di bi
    exact triple hr (di.mono h) (fun _ hy => bi _ (h hy)) c hv hw hp
  · exact (iS hv).add cw

theorem integral_compact [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    [IsFiniteMeasure μ]
    (hs : IsOpen s) {k : Set α} (hk : IsCompact k) (hk' : ∀ᵐ i ∂μ, i ∈ k)
    (hc : ContinuousOn (uncurry g) (s ×ˢ k))
    (hd : ∀ i ∈ k, DifferentiableOn ℂ (fun y => g y i) s) :
    DifferentiableOn ℂ (fun y => ∫ i, g y i ∂μ) s := by
  have row {y : E} (hy : y ∈ s) : ContinuousOn (g y) k :=
    hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hi => ⟨hy, hi⟩)
  intro x hx
  obtain ⟨v, hv, hv'⟩ := hk.mem_uniformity_of_prod hc hx (dist_mem_uniformity one_pos)
  rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)] at hv
  obtain ⟨B, hb⟩ := hk.exists_bound_of_continuousOn (row hx)
  refine (at_integral (inter_mem (hs.mem_nhds hx) hv) ?_ ?_ (integrable_const (B + 1))
    ?_).differentiableWithinAt
  · intro y hy
    rw [← Measure.restrict_eq_self_of_ae_mem hk']
    exact ((row hy.1).integrableOn_compact hk).aestronglyMeasurable
  · exact hk'.mono (fun i hi => (hd i hi).mono inter_subset_left)
  · filter_upwards [hk'] with i hi y hy
    have d : dist (g y i) (g x i) < 1 := hv' y hy.2 i hi
    rw [dist_eq_norm] at d
    exact (norm_le_insert' _ _).trans (add_le_add (hb i hi) d.le)

theorem interval {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {a b : ℝ} {g : E → ℝ → F}
    (hs : IsOpen s)
    (hc : ContinuousOn (uncurry g) (s ×ˢ uIcc a b))
    (hd : ∀ i ∈ uIcc a b, DifferentiableOn ℂ (fun y => g y i) s) :
    DifferentiableOn ℂ (fun y => ∫ i in a..b, g y i ∂μ) s := by
  have (x y : ℝ) : IsFiniteMeasure (μ.restrict (Ioc x y)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine (integral_compact (μ := μ.restrict (Ioc a b)) hs isCompact_uIcc ?_ hc hd).sub
    (integral_compact (μ := μ.restrict (Ioc b a)) hs isCompact_uIcc ?_ hc hd)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with i hi
    exact Icc_subset_uIcc (Ioc_subset_Icc_self hi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with i hi
    rw [uIcc_comm]; exact Icc_subset_uIcc (Ioc_subset_Icc_self hi)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Holo
