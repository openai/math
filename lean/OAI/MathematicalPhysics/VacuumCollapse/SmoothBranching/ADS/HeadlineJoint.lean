module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box.WallExitNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndReadings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic

/-!
# Consequences

Three direct translations for the reflecting results:

* Logarithmic timing estimates for the actual deadline.
* If a regular cap into the **future** goes all the way to a quiet vertex, we can
  test outgoing radiation on arbitrary windows.
* Applying smooth futures: the simultaneous experiment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

noncomputable section

/-! ## Deadline -/

namespace Scale

/-- Logarithmic scaling of the deadline; hypotheses as provided by
`Singular` together with the scale estimates, uniform in wall angle. -/
public theorem Good.deadline_scaling {R : Scale} {k K : ℕ} (h : R.Good k)
    {d : sph 2 → ℝ}
    (hd : Tangent.ClockClose K (2 * Tangent.tol k) d (fun _ => R.T + Real.pi / 2))
    (θ : sph 2) :
    R.E * d θ ≤ 5 * tol k ∧ |Real.log (d θ) / |Real.log R.E| - 1| ≤ tol k := by
  have hθ : d θ ∈ Set.Icc R.T₀ (R.T + 4) := by
    have h0 := hd θ 0 (Nat.zero_le _)
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ((sph 2).chart θ).left_inv ((sph 2).mem θ),
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h0
    obtain ⟨lo, hi⟩ := abs_lt.mp h0
    simp only [Function.comp_apply] at lo hi
    have ht : Tangent.tol k ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_left k.cast_nonneg)
    constructor
    · linarith [h.later, Real.pi_pos]
    · linarith [Real.pi_le_four]
  have ε := h.positive
  have hε := h.smallEnergy
  have δ : tol k < 1 / 5 :=
    lt_of_le_of_lt (inv_anti₀ (show (0 : ℝ) < 1000 by norm_num)
      (le_add_of_nonneg_left k.cast_nonneg)) (by norm_num)
  have small : R.E * d θ ≤ 5 * tol k := by
    have := mul_le_mul_of_nonneg_left hθ.2 ε.le
    linarith [h.clock.early]
  refine ⟨small, ?_⟩
  have hlog := Real.log_neg ε (by linarith)
  rw [abs_of_neg hlog, abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (neg_pos.mpr hlog)]
    have := Real.log_le_log (Real.rpow_pos_of_pos ε _) (h.clock₀.lower.trans hθ.1)
    rw [Real.log_rpow ε] at this
    linarith
  · refine sub_nonpos.mpr ?_ |>.trans (ε.le.trans hε)
    rw [div_le_iff₀ (neg_pos.mpr hlog)]
    have dpos : 0 < d θ := by linarith [hθ.1, h.room]
    have := Real.log_nonpos (mul_pos ε dpos).le (by linarith)
    rw [Real.log_mul ε.ne' dpos.ne'] at this
    linarith

end Scale

/-! ## Future box with a vertex -/

namespace Box

open Set Filter Matrix
open scoped ContDiff Topology

variable {b : Box} {d : Data}

/- Any nonvertex point can be nudged later in the box, even on regular Scri. -/

private lemma pair {g : V 4 → Mat 4 4} {p : V 4} (hs : Sliced (g p)) (f : V 4 → ℝ) (v : V 4) :
    bil (g p) v (Coord.gradUp g f p) = fderiv ℝ f p v := by
  rw [bil, Coord.gradUp, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs.det_ne),
    one_mulVec, fderiv_apply_eq_sum_pd]
  rfl

private lemma direction (p : V 4) (hs : Sliced (b.c.g p))
    (ho : Quiet.Outflow b.c b.c.Ω p) :
    ∃ v : V 4, 0 < v 0 ∧ 0 < fderiv ℝ b.c.Ω p v := by
  let u := Coord.gradUp b.c.g b.c.Ω p
  let w := Coord.gradUp b.c.g (fun q => q 0) p
  have hu : fderiv ℝ b.c.Ω p u = 0 := (pair hs _ _).symm.trans ho.2
  have hw : 0 < fderiv ℝ b.c.Ω p w := by
    rw [← pair hs, bil_comm hs.isSymm, pair hs _ _, (hasFDerivAt_apply _ _).fderiv]
    exact ho.1
  have hc : ContinuousAt (fun ε : ℝ => u 0 + ε * w 0) 0 := by fun_prop
  have h0 : 0 < u 0 + 0 * w 0 := by simpa using ho.1
  obtain ⟨ε, he, he0⟩ := ((hc.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨u + ε • w, he, ?_⟩
  rw [map_add, hu, zero_add, map_smul]
  exact mul_pos he0 hw

private lemma later (h : Quiet.Past ∞ 1 b.R d b.c b.K b.v)
    {p : V 4} (hp : p ∈ b.K) (hne : p ≠ b.v) : ∃ q ∈ b.K, p 0 < q 0 := by
  have vac := (h.vacuum hp).self_of_nhds
  have hΩ := vac.cd_Ω
  have hg := h.local_iff hp hne
  obtain ⟨ht, ho⟩ := hg.self_of_nhds.mp hp
  obtain ⟨v, hv, hd⟩ :
      ∃ v : V 4, 0 < v 0 ∧ (b.c.Ω p = 0 → 0 < fderiv ℝ b.c.Ω p v) := by
    by_cases he : b.c.Ω p = 0
    · obtain ⟨v, hv, hd⟩ := direction p vac.sliced.self_of_nhds (h.scri hp hne he)
      exact ⟨v, hv, fun _ => hd⟩
    · exact ⟨fun _ => 1, one_pos, fun h => (he h).elim⟩
  let f (t : ℝ) := p + t • v
  have f0 : f 0 = p := by simp [f]
  have df : HasDerivAt f v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have tend : Tendsto f (𝓝[>] 0) (𝓝 p) :=
    f0 ▸ df.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < b.c.Ω (f t) := by
    rcases ho.lt_or_eq with he | he
    · exact (hΩ.continuousAt.tendsto.comp tend).eventually (lt_mem_nhds he)
    have deriv : HasDerivAt (b.c.Ω ∘ f) (fderiv ℝ b.c.Ω p v) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (by
        rw [f0]; exact (hΩ.differentiableAt (by simp)).hasFDerivAt) df
    filter_upwards [deriv.tendsto_slope_zero_right.eventually (lt_mem_nhds (hd he.symm)),
      self_mem_nhdsWithin] with t hs ht0
    change 0 < t⁻¹ • _ at hs
    simp only [zero_add, Function.comp_apply, f0, ← he, sub_zero, smul_eq_mul] at hs
    exact pos_of_mul_pos_right hs (inv_pos.mpr ht0).le
  obtain ⟨t, ⟨hpos, hi⟩, ht0⟩ := ((pos.and (tend.eventually hg)).and self_mem_nhdsWithin).exists
  have hlt : p 0 < f t 0 := lt_add_of_pos_right _ (mul_pos ht0 hv)
  exact ⟨_, hi.mpr ⟨ht.trans hlt.le, hpos.le⟩, hlt⟩

private lemma earlier (h : Quiet.Past ∞ 1 b.R d b.c b.K b.v)
    {p : V 4} (hp : p ∈ b.K) (hne : p ≠ b.v) : p 0 < b.v 0 := by
  obtain ⟨x, hx, hmax⟩ :=
    h.compact.exists_isMaxOn ⟨_, hp⟩ (continuous_apply 0).continuousOn
  have he : x = b.v := by
    by_contra hn
    obtain ⟨y, hy, ht⟩ := later h hx hn
    exact ht.not_ge (hmax hy)
  obtain ⟨q, hq, ht⟩ := later h hp hne
  rw [← he]
  exact ht.trans_le (hmax hq)

/- Slice down to an admissible future test. -/

private def slice (b : Box) (T : ℝ) : Box :=
  { b with K := b.K ∩ {p | p 0 ≤ T}, w := fun p => T - p 0 }

private lemma grad_time {g : V 4 → Mat 4 4} {p : V 4} (hs : Sliced (g p)) (T : ℝ) :
    let v := Coord.gradUp g (fun p => T - p 0) p
    0 < v 0 ∧ bil (g p) v v < 0 := by
  let f (p : V 4) := T - p 0
  have hdf (w : V 4) : fderiv ℝ f p w = -w 0 := by
    rw [((hasFDerivAt_apply 0 p).const_sub T).fderiv]
    rfl
  intro v
  suffices hp : 0 < v 0 from
    ⟨hp, (pair hs f v).trans (hdf _) ▸ neg_lt_zero.mpr hp⟩
  change 0 < ∑ i, (g p)⁻¹ 0 i * pd i f p
  simpa [pd, hdf, Pi.single_apply] using hs.inv_neg

private lemma slice_future (h : Quiet.Past ∞ 1 b.R d b.c b.K b.v)
    (ha : Quiet.Aligned 1 b.R b.c) {T} (hT : T ∈ Ioo 0 (b.v 0)) : (slice b T).Future d := by
  have ne {p} (hp : p ∈ (slice b T).K) : p ≠ b.v :=
    ne_of_apply_ne (fun p => p 0) (lt_of_le_of_lt hp.2 hT.2).ne
  refine ⟨⟨fun hp => h.vacuum hp.1, h.mass, h.radius,
    fun hp => h.inner hp.1, fun hp => h.outer hp.1⟩, ha, ?_⟩
  constructor
  · exact h.compact.inter_right (isClosed_le (continuous_apply 0) continuous_const)
  · intro p hp
    filter_upwards [h.local_iff hp.1 (ne hp)] with q hq
    simp [slice, hq, and_assoc]
  · intro p hp
    exact h.scri hp.1 (ne hp)
  · intro p _
    exact Eventually.of_forall (fun q => contDiffAt_const.sub
      (contDiff_apply ℝ ℝ 0).contDiffAt)
  · intro p hp he
    have hs := (h.vacuum hp.1).self_of_nhds.sliced.self_of_nhds
    exact ⟨(sub_eq_zero.mp he) ▸ hT.1, grad_time hs T⟩
  · intro x
    simpa [slice, hT.1.le] using (h.bottom (x := x))

/-- Access to the full future radiation field of a vertex box. Here `b` satisfies
the quiet-box hypothesis like in `Box.Past`, but for the **unreversed** data on the
bottom. Given any desired retarded-time bound `U`, slicing the box yields a future
test extending beyond `U`, with literally the same calibration and news fields.

For an admissible seed `s`, its data here are `d = s.d` and we take `s.R ≤ b.R`;
thus the test is eligible (`AFSeed.Test`). -/
public theorem vertex_window [NewsAPI] (h : Quiet.Past ∞ 1 b.R d b.c b.K b.v)
    (ha : Quiet.Aligned 1 b.R b.c) (U : ℝ) :
    ∃ t : Box, t.Future d ∧ t.R = b.R ∧ t.cut = b.cut ∧ t.news = b.news ∧
      ∀ θ : sph 2, U < t.final θ.val := by
  have hp : b.Past (fun x => (d.h x, -d.k x)) :=
    ⟨by simpa [Data.h, Data.k] using h, ha⟩
  have cal := NewsAPI.past_calibration hp
  have ne (θ : sph 2) : θ.val ≠ 0 := by
    intro he
    have := θ.property
    rw [he] at this
    simp at this
  let u := max b.early (U + 1)
  have hu : b.early ≤ u := le_max_left ..
  let S : Set (ℝ × sph 2) := Icc b.early u ×ˢ univ
  have comp : IsCompact S := isCompact_Icc.prod isCompact_univ
  have cont : ContinuousOn (fun z : ℝ × sph 2 => b.cut z.1 z.2.val 0) S := by
    rintro ⟨v, θ⟩ hz
    have hc := (cal.cut_cd (ne θ) (cal.runs (ne θ) hz.1.1)).continuousAt
    have hg : ContinuousAt (fun z : ℝ × sph 2 => (z.1, z.2.val)) (v, θ) :=
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
    exact ((continuous_apply 0).continuousAt.comp (hc.comp (x := (v, θ)) hg)).continuousWithinAt
  obtain ⟨⟨v, η⟩, hz, hmax⟩ :=
    comp.exists_isMaxOn ((nonempty_Icc.mpr hu).prod univ_nonempty) cont
  have hr := cal.runs (ne η) hz.1.1
  have hx : b.cut v η.val ≠ b.v := fun he =>
    (cal.onScri (ne η) hr).2.1 (he ▸ h.crit)
  have lt := earlier h (hr.2.2 v ⟨hr.1, le_rfl⟩) hx
  obtain ⟨T, hT, hT'⟩ := exists_between (max_lt h.time_pos lt)
  have test := slice_future h ha ⟨(max_lt_iff.mp hT).1, hT'⟩
  refine ⟨slice b T, test, rfl, rfl, rfl, fun θ => ?_⟩
  have hw := cal.runs (ne θ) hu
  have runs : (slice b T).Runs u θ.val := by
    refine ⟨hu, hw.2.1, fun w he => ⟨hw.2.2 w he, ?_⟩⟩
    exact (hmax (show (w, θ) ∈ S from ⟨he, trivial⟩)).trans (max_lt_iff.mp hT).2.le
  exact ((lt_add_one U).trans_le (le_max_right ..)).trans_le
    (((NewsAPI.window_calibration test).runs_iff (ne θ)).mp runs).2

end Box

/-! ## Interior records -/

open Set MeasureTheory Future

/-- The simultaneous smooth-futures experiment applies to the reflecting
collapse. Use `WithReadings`: in particular it gives `scene.Good` and even
`SmoothFutures` for some trial set. These are physical extensions. -/
public theorem Runaway.IsCollapse.simultaneous [ObserverAPI]
    {X : Universe} {r : Runaway X} {n : ℕ}
    (h : r.IsCollapse n) (hs : r.scene.Good)
    {R} (hr : SmoothFutures R) :
    Simultaneous r.scene R volume
      (X.g.crossings (interior r.S) X.phys r.H.good X.baseSlice)
      (X.g.launch X.baseSlice) := by
  obtain ⟨_, _, h⟩ := h
  have reg : X.g.Regular 2 (interior r.S) := hs.einstein.toRegular.two
  have ini : range X.baseSlice ⊆ interior r.S :=
    (h.range_eq.subset.trans inter_subset_right).trans hs.subset
  have typical := h.observers.typical
  refine hr.simultaneous hs ⟨typical.isOpen, typical.ae⟩ ?_ ?_
  · exact (h.slice.isEmbedding_launch reg ini h.embedding).continuous.continuousOn
  · rintro l ⟨t, ht⟩
    exact ⟨t, h.slice.launch_unit reg ini l, ht.pos, ht.lives, ht.before, ht.atH⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
