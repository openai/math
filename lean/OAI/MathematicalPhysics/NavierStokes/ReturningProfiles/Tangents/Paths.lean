module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ProfileClasses
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# All the ancient limits (Paper V, Corollary 7.8, characterization)

`limits_eq_image`: all limits are obtained by varying the rotation
in the closed cyclic group and shifting through a period.
`mem_limits_iff` and `ancient` give the description in terms of scale paths.
`states_homeo` identifies the limit set with its set of time-zero
states in scale variables.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Tangents

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology

/-! ## Rescalings -/

section
open Real (exp log)

/-- Negative times. -/
abbrev Times := Iio (0 : ℝ)

/-- Paths in physical coordinates, compact-open topology. -/
abbrev Paths := C(Times, E)

/-- Parabolic rescaling. Extended past the lower endpoint of
the physical time domain by `S`'s convention for negative times; continuous
when 0 < r and T ≤ life f. -/
def rescale (f : E) (T : ℝ) (z : R3) (r : ℝ) (t : Times) : E :=
  dilate r (translate z (S (T + r^2 * t) f))

/-- Set of subsequential limits as `r` decreases to zero. -/
def limits (f : E) (T : ℝ) (z : R3) : Set Paths :=
  {v | ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
    TendstoLocallyUniformly (rescale f T z ∘ r) v atTop}

variable {f : E} {T : ℝ} {z : R3}

/-- Compact subsets of negative times are eventually in the rescaled
physical domain. -/
theorem eventually_domain (hT : 0 < T) {K : Set Times} (hK : IsCompact K) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ K, (t : ℝ) ∈ Ioo (-T / r^2) 0 := by
  obtain ⟨l, hl⟩ := (hK.image continuous_subtype_val).bddBelow
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), -T < l * r^2 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simpa)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with r h hr t ht
  exact ⟨((div_lt_iff₀ (sq_pos_of_pos hr)).mpr h).trans_le (hl ⟨t, ht, rfl⟩), t.property⟩

theorem continuous_rescale [SpaceTheory] [FlowTheory]
    (hl : T ≤ life f) {r : ℝ} (hr : 0 < r) : Continuous (rescale f T z r) := by
  have hc : Continuous (fun t : Times => S (T + r^2 * t) f) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ht : (t : ℝ) < 0 := t.property
    have h : T + r^2 * t < T :=
      add_lt_of_neg_right T (mul_neg_of_pos_of_neg (by positivity) ht)
    exact (FlowTheory.continuousAt_S ((EReal.coe_lt_coe h).trans_le hl)).comp
      (f := fun t : Times => (T + r^2 * t, f)) (by fun_prop)
  unfold rescale; fun_prop

/-- Time as a function of scale clock. -/
def time (s : ℝ) : Times :=
  ⟨-(exp (-s)^2 / 2), scaleTime_neg s⟩

/-- State in the scale clock. -/
def W (v : Times → E) (s : ℝ) : E := dilate (exp (-s)) (v (time s))

theorem W_state (v : ℝ → E) : W (Times.domRestrict v) = state v := rfl

private def clock (t : Times) := -log (Real.sqrt (-2 * t))

private theorem time_clock (t : Times) : time (clock t) = t := by
  have h : 0 < -2 * (t : ℝ) := mul_pos_of_neg_of_neg (by norm_num) t.property
  apply Subtype.ext
  simp only [time, clock, neg_neg, Real.exp_log (Real.sqrt_pos.2 h), Real.sq_sqrt h.le]
  ring

private theorem continuous_clock : Continuous clock := by
  unfold clock
  apply Continuous.neg
  refine Continuous.log (by fun_prop) fun t => ?_
  exact (Real.sqrt_pos.2 (mul_pos_of_neg_of_neg (by norm_num) t.property)).ne'

variable [SpaceTheory]

private theorem invert_W (v : Times → E) (t : Times) :
    dilate (exp (clock t)) (W v (clock t)) = v t := by
  rw [W, time_clock, Real.exp_neg, dilate_dilate_inv (Real.exp_ne_zero _)]

theorem W_injective : Function.Injective W := by
  intro v w h
  funext t
  rw [← invert_W v t, h, invert_W]

private theorem converges {u : ℕ → Times → E} {v : Paths}
    (h : ∀ s, Tendsto (fun p : ℕ × ℝ => W (u p.1) p.2)
      (atTop ×ˢ 𝓝 s) (𝓝 (W v s))) :
    TendstoLocallyUniformly u v atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro t
  let l : Filter (ℕ × Times) := atTop ×ˢ 𝓝 t
  have hc : Tendsto (fun p => clock p.2) l (𝓝 (clock t)) :=
    (continuous_clock.tendsto t).comp tendsto_snd
  have hw : Tendsto (fun p => W (u p.1) (clock p.2)) l (𝓝 (W v (clock t))) := by
    have H := (h (clock t)).comp (tendsto_fst.prodMk hc)
    exact H
  have hu : Tendsto (fun p => u p.1 p.2) l (𝓝 (v t)) := by
    simpa only [Function.comp_def, invert_W] using
      (continuous_dilate.tendsto _).comp (hc.rexp.prodMk_nhds hw)
  exact (((v.continuous.tendsto _).comp tendsto_snd).prodMk_nhds hu).mono_right
    (nhds_le_uniformity _)

theorem W_rescale {r : ℝ} (hr : 0 < r) (s : ℝ) :
    W (rescale f T z r) s = zoom (s + -log r) f T z := by
  unfold W rescale zoom
  rw [dilate_dilate, neg_add, neg_neg, Real.exp_add, Real.exp_log hr]
  dsimp only [time]
  ring_nf

/-- If shifted pose paths converge in the scale clock, then a tracking
solution, rescaled accordingly, converges in physical coordinates. -/
theorem tends_rescale {y : E} (hf : Tracks f (T, z, y)) {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0)) {v : Paths}
    (h : ∀ s, Tendsto (fun p : ℕ × ℝ => F (p.2 + -log (r p.1)) y)
      (atTop ×ˢ 𝓝 s) (𝓝 (W v s))) :
    TendstoLocallyUniformly (rescale f T z ∘ r) v atTop := by
  have hl : Tendsto (fun n => -log (r n)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hr0, Eventually.of_forall hr⟩))
  apply converges
  intro s
  have ht : Tendsto (fun p : ℕ × ℝ => p.2 + -log (r p.1)) (atTop ×ˢ 𝓝 s) atTop :=
    tendsto_snd.add_atTop (hl.comp tendsto_fst)
  refine (h s).congr_dist ((hf.tendsto.comp ht).congr' (Eventually.of_forall fun p => ?_))
  dsimp only [Function.comp_apply]
  rw [W_rescale (hr _), dist_comm]

theorem continuous_of_W {X : Type*} [TopologicalSpace X] {v : X → Paths}
    (h : Continuous fun p : X × ℝ => W (v p.1) p.2) : Continuous v := by
  have hc : Continuous fun p : X × Times => v p.1 p.2 := by
    have c : Continuous fun p : X × Times => clock p.2 :=
      continuous_clock.comp continuous_snd
    have := continuous_dilate.comp (c.rexp.prodMk (h.comp (continuous_fst.prodMk c)))
    simpa only [Function.comp_def, invert_W] using this
  exact (ContinuousMap.curry ⟨_, hc⟩).continuous

end

/-! ## Powers of a rotation -/

section

/-- Closure of the cyclic subgroup generated by `g`. -/
def A (g : O3) : Subgroup O3 := (Subgroup.zpowers g).topologicalClosure

variable {g : O3}

theorem mem_A (g) : g ∈ A g :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)

theorem isClosed_A (g) : IsClosed (A g : Set O3) :=
  Subgroup.isClosed_topologicalClosure _

theorem tendsto_pow {Q : O3} (h : Q ∈ A g) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n => g ^ k n) atTop (𝓝 Q) :=
  (mapClusterPt_atTop_pow_iff_mem_topologicalClosure_zpowers.mpr h).tendsto_subseq

theorem det_of_mem_A (hd : O3.det g = 1) {Q} (h : Q ∈ A g) : O3.det Q = 1 := by
  have : Q ∈ closure (Subgroup.zpowers g : Set O3) := h
  refine closure_minimal ?_ (isClosed_eq O3.continuous_det continuous_const) this
  rintro _ ⟨k, rfl⟩
  simp [hd]

end

/-! ## Characterization of limits -/

section
open Real (exp log)

variable [SpaceTheory] [FlowTheory] {f y : E} {T D : ℝ} {z : R3} {g : O3}

theorem move (hy : IsReturning y) (p : O3 × ℝ) :
    IsReturning (rotate p.1 (F p.2 y)) :=
  (hy.shift _).rotated _

/-- Formula of Corollary 7.8 as a path. -/
def shift (hy : IsReturning y) (p : O3 × ℝ) : Paths :=
  ⟨Times.domRestrict (past (rotate p.1 (F p.2 y))), (move hy p).ancient.continuousOn.domRestrict⟩

theorem W_shift (hy : IsReturning y) (p : O3 × ℝ) (s : ℝ) :
    W (shift hy p) s = rotate p.1 (F (s + p.2) y) := by
  change state (past (rotate p.1 (F p.2 y))) s = _
  rw [← (move hy p).F_eq, (hy.shift _).F_rotate, add_comm, hy.F_add]

theorem continuous_shift (hy : IsReturning y) : Continuous (shift hy) := by
  apply continuous_of_W
  simp_rw [W_shift]
  have := hy.continuous_F
  fun_prop

private theorem convergence (hf : Tracks f (T, z, y)) (hD : Returns y D g)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    {p : ℕ → O3 × ℝ} {q} (hp : Tendsto p atTop (𝓝 q))
    (he : ∀ n, ∃ k : ℤ, (p n).1 = g ^ k ∧ -log (r n) = (p n).2 + k * D) :
    TendstoLocallyUniformly (rescale f T z ∘ r) (shift hf.pose q) atTop := by
  apply tends_rescale hf hr hr0
  intro s
  rw [W_shift]
  have hy : IsReturning y := hf.pose
  have hc : Continuous fun x : (O3 × ℝ) × ℝ => rotate x.1.1 (F (x.2 + x.1.2) y) := by
    have := hy.continuous_F
    fun_prop
  have ht : Tendsto (fun x => (p x.1, x.2)) (atTop ×ˢ 𝓝 s) (𝓝 (q, s)) :=
    (hp.comp tendsto_fst).prodMk_nhds tendsto_snd
  refine ((hc.tendsto _).comp ht).congr' (Eventually.of_forall ?_)
  rintro ⟨n, u⟩
  obtain ⟨k, hk, e⟩ := he n
  dsimp only [Function.comp_apply]
  rw [hk, e, ← add_assoc, hD.periodicity hy]

omit [SpaceTheory] [FlowTheory] in
private theorem split (hD : 0 < D) (s : ℝ) :
    ∃ h ∈ Icc 0 D, ∃ k : ℤ, s = h + k * D := by
  obtain ⟨k, hk⟩ := (existsUnique_sub_zsmul_mem_Ico hD s 0).exists
  rw [zsmul_eq_mul, zero_add] at hk
  exact ⟨_, Ico_subset_Icc_self hk, k, (sub_add_cancel ..).symm⟩

/-- Subsequence argument, forward half. -/
theorem subsequence (hf : Tracks f (T, z, y)) (hD : Returns y D g)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0)) :
    ∃ q ∈ (A g : Set O3) ×ˢ Icc 0 D, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (rescale f T z ∘ (r ∘ φ)) (shift hf.pose q) atTop := by
  choose h hh k hk using fun n => split hD.1 (-log (r n))
  let p (n) := (g ^ k n, h n)
  obtain ⟨q, hq, φ, hφ, hp⟩ :=
    ((isClosed_A g).isCompact.prod isCompact_Icc).tendsto_subseq (x := p) fun n =>
      ⟨(A g).zpow_mem (mem_A g) _, hh n⟩
  exact ⟨q, hq, φ, hφ, convergence hf hD (fun _ => hr _) (hr0.comp hφ.tendsto_atTop) hp
    (fun n => ⟨_, rfl, hk (φ n)⟩)⟩

/-- Converse: each prescribed path is obtained as a limit. -/
theorem shift_mem_limits (hf : Tracks f (T, z, y)) (hD : Returns y D g)
    {Q} (hQ : Q ∈ A g) (h : ℝ) :
    shift hf.pose (Q, h) ∈ limits f T z := by
  obtain ⟨k, hk, hp⟩ := tendsto_pow hQ
  let r (n) := exp (-(h + k n * D))
  have hr (n) : 0 < r n := Real.exp_pos _
  have ha : StrictAnti r := by
    intro m n hmn
    unfold r; have := hD.1
    gcongr
    exact hk hmn
  have ht : Tendsto (fun n => h + k n * D) atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop).atTop_mul_const hD.1)
  have hr0 : Tendsto r atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  refine ⟨r, hr, ha, hr0, convergence hf hD hr hr0 (hp.prodMk_nhds tendsto_const_nhds)
    fun n => ⟨k n, ?_⟩⟩
  simp [r]

theorem limits_eq_image (hf : Tracks f (T, z, y)) (hD : Returns y D g) :
    limits f T z = shift hf.pose '' ((A g : Set O3) ×ˢ Icc 0 D) := by
  apply Subset.antisymm
  · rintro v ⟨r, hr, -, hr0, hv⟩
    obtain ⟨q, hq, φ, hφ, h⟩ := subsequence hf hD hr hr0
    refine ⟨q, hq, ContinuousMap.ext fun t => ?_⟩
    exact tendsto_nhds_unique
      (h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t))
      ((hv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)).comp hφ.tendsto_atTop)
  · rintro _ ⟨⟨Q, h⟩, hp, rfl⟩
    exact shift_mem_limits hf hD hp.1 h

theorem mem_limits_iff (hf : Tracks f (T, z, y)) (hD : Returns y D g) (v : Paths) :
    v ∈ limits f T z ↔
      ∃ Q ∈ A g, ∃ h ∈ Icc 0 D, ∀ s, W v s = rotate Q (F (s + h) y) := by
  rw [limits_eq_image hf hD]
  constructor
  · rintro ⟨⟨Q, h⟩, hp, rfl⟩
    exact ⟨Q, hp.1, h, hp.2, W_shift _ (Q, h)⟩
  · rintro ⟨Q, hQ, h, hh, hv⟩
    refine ⟨(Q, h), ⟨hQ, hh⟩, DFunLike.coe_injective (W_injective (funext fun s => ?_))⟩
    exact (W_shift _ _ _).trans (hv s).symm

theorem ancient (hf : Tracks f (T, z, y)) {v : Paths} (hv : v ∈ limits f T z) :
    ReturningProfile (past (W v 0)) ∧ Times.domRestrict (past (W v 0)) = v := by
  have hy : IsReturning y := hf.pose
  obtain ⟨D, g, hD, -⟩ := hy.exists_return
  obtain ⟨q, -, rfl⟩ := (limits_eq_image hf hD).subset hv
  rw [W_shift, zero_add]
  exact ⟨(move hy q).past_returningProfile, rfl⟩

theorem compact_limits (hf : Tracks f (T, z, y)) : IsCompact (limits f T z) := by
  have hy : IsReturning y := hf.pose
  obtain ⟨D, g, hD, -⟩ := hy.exists_return
  rw [limits_eq_image hf hD]
  exact ((isClosed_A g).isCompact.prod isCompact_Icc).image (continuous_shift _)

/-- States at scale clock zero among all ancient limits. -/
def states (f : E) (T : ℝ) (z : R3) : Set E :=
  (fun v : Paths => W v 0) '' limits f T z

theorem states_homeo (hf : Tracks f (T, z, y)) :
    Nonempty ((limits f T z) ≃ₜ states f T z) := by
  have : CompactSpace (limits f T z) := isCompact_iff_compactSpace.mp (compact_limits hf)
  let e (v : limits f T z) := W v.val 0
  have he : Continuous e := by unfold e W; fun_prop
  have hi : Function.Injective e := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ (h : W v 0 = W w 0)
    apply Subtype.ext; apply DFunLike.coe_injective
    change ⇑v = ⇑w
    rw [← (ancient hf hv).2, h, (ancient hf hw).2]
  rw [states, image_eq_range]
  exact ⟨(he.isClosedEmbedding hi).isEmbedding.toHomeomorph⟩

theorem mem_states (hf : Tracks f (T, z, y)) (hD : Returns y D g)
    {Q} (hQ : Q ∈ A g) (h : ℝ) :
    rotate Q (F h y) ∈ states f T z :=
  ⟨_, shift_mem_limits hf hD hQ h, by simpa using W_shift hf.pose (Q, h) 0⟩

theorem mem_states_iff (hf : Tracks f (T, z, y)) (hD : Returns y D g) (x : E) :
    x ∈ states f T z ↔ ∃ Q ∈ A g, ∃ h ∈ Icc 0 D, rotate Q (F h y) = x := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨Q, hQ, h, hh, e⟩ := (mem_limits_iff hf hD v).mp hv
    exact ⟨Q, hQ, h, hh, by simpa using (e 0).symm⟩
  · rintro ⟨Q, hQ, h, -, rfl⟩
    exact mem_states hf hD hQ h

end

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Tangents
