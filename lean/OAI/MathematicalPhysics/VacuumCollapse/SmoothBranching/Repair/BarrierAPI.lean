module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphBarrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Geometry for block evolution in whole-face repair

Manuscript Al1.2 and Al2.1, geometric part. We use the two closed past barriers
(the null horizon and the gate). First, their protected union `K 0` (on a closed
time block) supports domain uniqueness for the auxiliary metric; we state this
in `PastStep` form. So the actual solution can be made to agree on `K 0`.

We need the past sweep from a sufficiently small enlargement to respect a given
larger margin. In our version with block-dependent margins this uses just the
cone estimate near each barrier on a *fixed block*, rather than a comparison to
a limiting station. Radial excess `v` for one barrier on its post side satisfies
the one-sided estimate `dv/dt ≥ -Cv` on timelike directions. This holds also
for varying solutions, given agreement on the protected set and a derivative
bound for the actual metric. The estimate is the first part of the one used in
Al2.4 (we need no angular control term). So a faster exponentially decaying
width makes that barrier again outflow. Taking the union gives an enlarged
set again with `PastStep`, suitable for propagating vacuum.

We also record elementary topological properties of protected regions,
accounting for the possibly discontinuous depth at the spatial origin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open World PDE PDE.Ein Set Filter Topology
open scoped Matrix.Norms.Elementwise

sb_fix_matrix

@[expose] public section

namespace Front

variable {lo : ℝ} {L : NNReal} {b c : V 3 → ℝ} (hb : Front lo L b) {x : V 3} {d : ℝ}
include hb

lemma max (hc : Front lo L c) : Front lo L (fun x => max (b x) (c x)) where
  rim_lt := hb.rim_lt
  lower hx := le_max_of_le_left (hb.lower hx)
  upper hx := max_le (hb.upper hx) (hc.upper hx)
  lip := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    exact (abs_max_sub_max_le_max ..).trans <|
      max_le (hb.lip.dist_le_mul _ hx _ hy) (hc.lip.dist_le_mul _ hx _ hy)

lemma depth_continuousAt (hx : 0 < rad x) : ContinuousAt (depth b) x :=
  have ha := (contDiffAt_angle (k := 1) (rad_pos_iff.mp hx)).continuousAt
  continuous_rad.continuousAt.sub <| (hb.lip.continuousOn _ (rad_angle x)).tendsto.comp <|
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall rad_angle⟩

lemma depth_neg (hx : rad x ≤ rim) : depth b x < 0 :=
  sub_neg.mpr ((hx.trans_lt hb.rim_lt).trans_le (hb.lower (rad_angle x)))

lemma zone_isOpen (hd : 0 ≤ d) : IsOpen (zone b d) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  rcases lt_or_ge 0 (rad x) with hr | hr
  · exact (hb.depth_continuousAt hr).eventually (eventually_lt_nhds hx)
  · have : ∀ᶠ y in 𝓝 x, rad y < rim :=
      (continuous_rad.tendsto x).eventually (eventually_lt_nhds (hr.trans_lt rim_pos))
    exact this.mono fun _ hy => (hb.depth_neg hy.le).trans_le hd

lemma closure_zone (hd : 0 ≤ d) : closure (zone b d) = {x | depth b x ≤ d} := by
  ext x
  change _ ↔ depth b x ≤ d
  rcases le_or_gt (rad x) 0 with hr | hr
  · have hn := (hb.depth_neg (hr.trans rim_pos.le)).trans_le hd
    exact iff_of_true (subset_closure hn) hn.le
  constructor
  · intro hx
    by_contra! h
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hx _
      ((hb.depth_continuousAt hr).eventually (eventually_gt_nhds h))
    exact (show d < depth b y from hy).asymm hy'
  · intro hx
    -- Approximate from strictly inside along the same ray.
    have ht : Tendsto (fun r : ℝ => r • x) (𝓝[<] 1) (𝓝 x) := by
      have h : Tendsto (fun r : ℝ => r • x) (𝓝[<] 1) (𝓝 ((1 : ℝ) • x)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.smul_const x)
      rwa [one_smul] at h
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr'
    refine lt_of_lt_of_le ?_ hx
    rw [depth, depth, angle_smul hr'.1, rad_smul, abs_of_pos hr'.1]
    exact sub_lt_sub_right (mul_lt_of_lt_one_left hr hr'.2) _

end Front

namespace Setup

/-- Protected region with a variable width. -/
def K (s : Setup) (a : ℝ) (w : ℝ → ℝ) : Set (V 4) :=
  {p | p 0 ∈ Icc a s.topTime ∧ s.depth p ≤ w (p 0)}

/-- The portion at or outside the rim. -/
def Kr (s : Setup) (a : ℝ) (w : ℝ → ℝ) : Set (V 4) :=
  {p | p ∈ s.K a w ∧ rim ≤ rad (sp p)}

namespace Basic

variable {s : Setup} (hs : s.Basic) {p : V 4}
include hs

lemma topTime_pos : 0 < s.topTime := half_pos hs.o_pos

lemma topTime_lt : s.topTime < s.o := half_lt_self hs.o_pos

lemma front {t : ℝ} (ht : t < s.o) : Front s.lo s.L (s.b t) :=
  (hs.H.front ht).max (hs.G.front ht)

lemma depth_continuousAt (ht : p 0 < s.o) (hx : 0 < rad (sp p)) : ContinuousAt s.depth p := by
  have hn := rad_pos_iff.mp hx
  rw [funext s.depth_eq]
  exact (hs.H.reg.cd_gap ht hn).continuousAt.min (hs.G.reg.cd_gap ht hn).continuousAt

lemma eventually_depth_lt' (ht : p 0 < s.o) {w : ℝ → ℝ} (hw : Continuous w)
    (h0 : ∀ t, 0 ≤ w t) (h : s.depth p < w (p 0)) :
    ∀ᶠ q in 𝓝 p, s.depth q < w (q 0) := by
  by_cases hx : sp p = 0
  · filter_upwards [hs.H.reg.eventually_neg_axis ht hx] with q hq
    rw [s.depth_eq]
    exact (min_le_left ..).trans_lt (hq.trans_le (h0 _))
  exact (hs.depth_continuousAt ht (rad_pos_iff.mpr hx)).eventually_lt
    (hw.comp (continuous_apply 0)).continuousAt h

lemma eventually_depth_lt (ht : p 0 < s.o) {d : ℝ} (hd : 0 ≤ d) (h : s.depth p < d) :
    ∀ᶠ q in 𝓝 p, s.depth q < d :=
  hs.eventually_depth_lt' ht continuous_const (fun _ => hd) h

end Basic
end Setup

end

/-! ## Proof of BarrierAPI -/

variable {s : Setup} {a : ℝ} {w : ℝ → ℝ} {p : V 4}

lemma c_rad : Continuous (fun p : V 4 => rad (sp p)) :=
  continuous_rad.comp (txCLE 3).symm.continuous.snd

lemma time_subset (hs : s.Basic) : Icc a s.topTime ⊆ Iio s.o :=
  fun _ ht => ht.2.trans_lt hs.topTime_lt

lemma spatial_pos (hs : s.Basic) (ht : p 0 < s.o) (hn : 0 ≤ s.depth p) :
    0 < rad (sp p) := by
  by_contra! h
  exact ((hs.front ht).depth_neg (h.trans rim_pos.le)).not_ge hn

lemma K_compact (hs : s.Basic) (a : ℝ) (hw : Continuous w) (h0 : ∀ t, 0 ≤ w t) :
    IsCompact (s.K a w) := by
  have hI : IsCompact (Icc a s.topTime) := isCompact_Icc
  have cl : IsClosed (s.K a w) := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun p hp => ?_)
    by_cases ht : p 0 ∈ Icc a s.topTime
    · have hx : w (p 0) < s.depth p := lt_of_not_ge fun h => hp ⟨ht, h⟩
      have hto := time_subset hs ht
      have hr := spatial_pos hs hto ((h0 _).trans hx.le)
      have : ContinuousAt (fun q => w (q 0)) p := (hw.comp (continuous_apply 0)).continuousAt
      exact (this.eventually_lt (hs.depth_continuousAt hto hr) hx).mono fun _ hq h =>
        hq.not_ge h.2
    · exact ((continuous_apply 0).continuousAt.eventually
        (hI.isClosed.isOpen_compl.eventually_mem ht)).mono fun _ hq h => hq h.1
  obtain ⟨C, hC⟩ := (hI.image hw).bddAbove
  refine ((hI.prod (isCompact_rad_le (C + stop))).image
    (txCLE 3).continuous).of_isClosed_subset cl ?_
  rintro p ⟨ht, hp⟩
  refine ⟨(p 0, sp p), ⟨ht, ?_⟩, tx_sp _⟩
  exact (sub_le_iff_le_add.mp hp).trans <| add_le_add
    (hC (mem_image_of_mem w ht)) ((hs.front (time_subset hs ht)).upper (rad_angle _))

lemma Kr_compact (hs : s.Basic) (a : ℝ) (hw : Continuous w) (h0 : ∀ t, 0 ≤ w t) :
    IsCompact (s.Kr a w) :=
  (K_compact hs a hw h0).inter_right (isClosed_le continuous_const c_rad)

/-- The auxiliary reduced equation holds near a widened region by compactness. -/
lemma wave_wide (hs : s.Basic) (a : ℝ) :
    ∃ δ > 0, ∀ p : V 4, p 0 ∈ Icc a s.topTime → rim ≤ rad (sp p) →
      s.depth p < δ → ∀ᶠ q in 𝓝 p, FΛ s.lam s.S s.g q = 0 := by
  let U := interior {q | FΛ s.lam s.S s.g q = 0}
  let A := s.Kr a (fun _ => 1) ∩ Uᶜ
  have hc : IsCompact A := (Kr_compact hs a continuous_const
    (fun _ => zero_le_one)).inter_right isOpen_interior.isClosed_compl
  have hd : ContinuousOn s.depth A :=
    fun _ hp => (hs.depth_continuousAt (time_subset hs hp.1.1.1)
      (rim_pos.trans_le hp.1.2)).continuousWithinAt
  have hn (p) (hp : p ∈ A) : 0 < s.depth p := lt_of_not_ge fun h =>
    hp.2 <| mem_interior_iff_mem_nhds.mpr <| hs.wave (time_subset hs hp.1.1.1) hp.1.2 h
  obtain ⟨δ, hδ, h⟩ := hc.exists_forall_le' hd hn
  refine ⟨_, lt_min hδ zero_lt_one, fun p ht hr hp => mem_interior_iff_mem_nhds.mp ?_⟩
  exact not_not.mp fun hn => (lt_min_iff.mp hp).1.not_ge
    (h p ⟨⟨⟨ht, (lt_min_iff.mp hp).2.le⟩, hr⟩, hn⟩)

lemma past_time (g : V 4 → Mat 4 4) {b : ℝ} (hp : p 0 ∈ Ioc a b) :
    PastStep g {p | p 0 ∈ Icc a b} p := by
  intro v ht _
  have h0 : Tendsto (fun h : ℝ => p 0 - h * v 0) (𝓝 0) (𝓝 (p 0)) := by
    have : Continuous (fun h : ℝ => p 0 - h * v 0) :=
      continuous_const.sub (continuous_id.mul continuous_const)
    simpa only [zero_mul, sub_zero] using this.tendsto 0
  have ev := h0.eventually (eventually_gt_nhds hp.1)
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hl hh
  exact ⟨hl.le, (sub_le_self _ (mul_pos hh ht).le).trans hp.2⟩

lemma deriv_neg {f : ℝ → ℝ} {r : ℝ} (hd : HasDerivAt f r 0) (hr : r < 0) (h0 : f 0 = 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), f h < 0 := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (eventually_lt_nhds hr),
    self_mem_nhdsWithin] with h hneg hpos
  rw [zero_add, h0, sub_zero, smul_eq_mul] at hneg
  exact neg_of_mul_neg_right hneg (inv_pos.mpr hpos).le

/-! The nonsmooth outer boundary is handled by working with either active
barrier at the point (no derivative of the max). -/

def Member (s : Setup) (B : RadGraph) : Prop := B = s.H ∨ B = s.G

variable {B : RadGraph}

lemma Member.barrier (hb : Member s B) (hs : s.Basic) : s.Barrier B := by
  rcases hb with rfl | rfl
  · exact hs.H
  · exact hs.G

lemma Member.depth_le (hb : Member s B) (q : V 4) : s.depth q ≤ B.gap q := by
  rw [s.depth_eq]
  rcases hb with rfl | rfl
  · exact min_le_left ..
  · exact min_le_right ..

lemma active (s : Setup) (p : V 4) : ∃ B, Member s B ∧ B.gap p = s.depth p := by
  rw [s.depth_eq]
  rcases le_total (s.H.gap p) (s.G.gap p) with h | h
  · exact ⟨_, .inl rfl, (min_eq_left h).symm⟩
  · exact ⟨_, .inr rfl, (min_eq_right h).symm⟩

/-- Past step when both active barriers have strictly positive derivative
relative to the varying width. -/
lemma past (hs : s.Basic) {g : V 4 → Mat 4 4}
    (hw : Continuous w) (h0 : ∀ t, 0 ≤ w t) {d : ℝ} (hd : HasDerivAt w d (p 0))
    (hp : p ∈ s.K a w) (ht : a < p 0)
    (hstrict : ∀ B, Member s B → B.gap p = w (p 0) → ∀ v,
      (Cone.ofSlice (g p)).time v → d * v 0 < fderiv ℝ B.gap p v) :
    PastStep g (s.K a w) p := by
  suffices h : PastStep g {q | s.depth q ≤ w (q 0)} p from
    (past_time g ⟨ht, hp.1.2⟩).inter h
  have ho := time_subset hs hp.1
  rcases hp.2.lt_or_eq with hi | he
  · exact .of_mem_nhds ((hs.eventually_depth_lt' ho hw h0 hi).mono fun _ h => h.le)
  obtain ⟨B, hb, hbp⟩ := active s p
  have hr := spatial_pos hs ho ((h0 _).trans_eq he.symm)
  have hcd := (hb.barrier hs).reg.cd_gap ho (rad_pos_iff.mp hr)
  have hdf := (hcd.differentiableAt (by decide)).hasFDerivAt
  intro v hv htim
  let u (h : ℝ) := p - h • v
  have hu0 : u 0 = p := by simp [u]
  have hu : HasDerivAt u (-v) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_sub p
  have hu' : HasDerivAt (fun h => u h 0) (-v 0) 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)).const_sub (p 0)
  have diff : HasDerivAt (fun h => B.gap (u h) - w (u h 0)) _ 0 :=
    (hdf.comp_hasDerivAt_of_eq 0 hu hu0.symm).sub
      (hd.comp_of_eq 0 hu' (congrFun hu0.symm 0))
  rw [map_neg, mul_neg] at diff
  have hbe := hbp.trans he
  have hn := neg_lt_neg (hstrict B hb hbe v ⟨htim, hv⟩)
  have ev := deriv_neg diff (sub_neg.mpr hn) (by rw [hu0, hbe, sub_self])
  exact ev.mono fun h hh => (hb.depth_le (u h)).trans (sub_neg.mp hh).le

/-- Agreement on the inner barrier and derivative bound give first-order
comparison with the metric at the point projected to that barrier. -/
lemma dist_proj (hs : s.Basic) (hb : Member s B) (ht : p 0 ∈ Icc a s.topTime)
    {g : V 4 → Mat 4 4} {R : ℝ}
    (hg : ∀ p : V 4, p 0 ∈ Icc a s.topTime →
      Sliced (g p) ∧ DifferentiableAt ℝ g p ∧ ‖fderiv ℝ g p‖ ≤ R)
    (he : ∀ p ∈ s.K a 0, g p = s.g p) :
    dist (g p) (s.g (B.proj p)) ≤ |R| * |B.gap p| := by
  have h0 := (hb.barrier hs).reg.gap_proj (time_subset hs ht)
  have hmem : B.proj p ∈ s.K a 0 := ⟨ht, (hb.depth_le _).trans_eq h0⟩
  have hc : Convex ℝ {q : V 4 | q 0 ∈ Icc a s.topTime} :=
    (convex_Icc a s.topTime).linear_preimage (LinearMap.proj 0 : V 4 →ₗ[ℝ] ℝ)
  rw [← he _ hmem]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (B.dist_proj_le p) (abs_nonneg R))
  rw [dist_eq_norm, dist_eq_norm]
  exact hc.norm_image_sub_le_of_norm_fderiv_le
    (fun q hq => (hg q hq).2.1) (fun q hq => (hg q hq).2.2.trans (le_abs_self R))
    hmem.1 ht

/-- Exponential width. -/
lemma width (a : ℝ) {D L : ℝ} (hD : 0 < D) (hL : 0 < L) :
    ∃ w : ℝ → ℝ, (∀ t, HasDerivAt w (-L * w t) t) ∧ (∀ t, 0 < w t) ∧
      ∀ t ≥ a, w t < D := by
  let c := D / 2
  have hc : 0 < c := half_pos hD
  refine ⟨fun t => Real.exp ((t - a) * -L) * c, fun t => ?_,
    fun t => mul_pos (Real.exp_pos _) hc, fun t ht => ?_⟩
  · have h := (((hasDerivAt_id' t).sub_const a).mul_const (-L)).exp.mul_const c
    rw [one_mul, mul_comm _ (-L), mul_assoc] at h
    exact h
  · have he := Real.exp_le_one_iff.mpr <| mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht)
      (neg_nonpos.mpr hL.le)
    exact (mul_le_of_le_one_left hc.le he).trans_lt (half_lt_self hD)

variable [Graph.BarrierAPI]

lemma estimate (hs : s.Basic) (hb : s.Barrier B) (a R : ℝ) :
    ∃ C : ℝ, ∃ δ > 0, ∀ L > C, ∀ {p : V 4}, p 0 ∈ Icc a s.topTime → 0 < B.gap p → B.gap p < δ →
      ∀ {m : Mat 4 4}, Sliced m → dist m (s.g (B.proj p)) ≤ |R| * |B.gap p| →
        ∀ {v}, (Cone.ofSlice m).time v → -L * B.gap p * v 0 < fderiv ℝ B.gap p v := by
  have i : Icc a s.topTime ⊆ Iio s.o := time_subset hs
  obtain ⟨C, _, δ, hδ, h⟩ := (hb.out.mono i).bound (hb.reg.mono i) isCompact_Icc
    (fun _ hp => (hs.cd (i hp.1)).continuousAt.continuousWithinAt)
    (fun _ ht _ => hs.temporal (i ht)) _ (abs_nonneg R)
  refine ⟨C, δ, hδ, fun L hL p ht hp hsmall m hm he v hv => ?_⟩
  have hf := h p ht (by rwa [abs_of_pos hp]) m hm he v (hm.good.causal_of_time hv)
  rw [abs_of_pos hp, ← neg_mul, ← neg_mul] at hf
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (neg_lt_neg hL) hp) hv.2).trans_le hf

/-- Use this to prove agreement with the auxiliary solution on the protected region. -/
public theorem BarrierAPI.zero {s : Setup} (hs : s.Basic) (a : ℝ) :
    IsCompact (s.K a 0) ∧ ∀ p ∈ s.K a 0, a < p 0 → PastStep s.g (s.K a 0) p := by
  have h0 : ∀ t : ℝ, (0 : ℝ) ≤ (0 : ℝ → ℝ) t := fun _ => le_rfl
  have hc : Continuous (0 : ℝ → ℝ) := continuous_const
  refine ⟨K_compact hs a hc h0, fun p hp ht => ?_⟩
  apply past hs hc h0 (hasDerivAt_const (p 0) (0 : ℝ)) hp ht
  intro B hb he v hv
  rw [zero_mul]
  have ho := time_subset hs hp.1
  have h := hb.barrier hs
  exact h.out.time_pos (h.reg.of_le (by decide)) ho he (hs.temporal ho) hv

/-- Use this to propagate vacuum to a neighborhood of the protected region. -/
public theorem BarrierAPI.wide {s : Setup} (hs : s.Basic) (a R : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ d' > 0, ∃ w : ℝ → ℝ,
      Continuous w ∧ (∀ t ∈ Icc a s.topTime, w t ∈ Ioo d' d) ∧
      IsCompact (s.Kr a w) ∧
      (∀ p ∈ s.Kr a w, ∀ᶠ q in 𝓝 p, FΛ s.lam s.S s.g q = 0) ∧
      ∀ g : V 4 → Mat 4 4,
        (∀ p : V 4, p 0 ∈ Icc a s.topTime →
          Sliced (g p) ∧ DifferentiableAt ℝ g p ∧ ‖fderiv ℝ g p‖ ≤ R) →
        (∀ p ∈ s.K a 0, g p = s.g p) →
        ∀ p ∈ s.Kr a w, a < p 0 → rim < rad (sp p) → PastStep g (s.Kr a w) p := by
  -- Rate strictly larger than both cone constants; initial width below
  -- both estimate cutoffs, d and the reduced-equation margin.
  obtain ⟨e, he, wave⟩ := wave_wide hs a
  obtain ⟨C, δ, hδ, hH⟩ := estimate hs hs.H a R
  obtain ⟨C', δ', hδ', hG⟩ := estimate hs hs.G a R
  obtain ⟨L, hL⟩ := exists_gt (max 0 (max C C'))
  rw [max_lt_iff, max_lt_iff] at hL
  obtain ⟨w, diff, pos, bound⟩ :=
    width a (lt_min (lt_min hd he) (lt_min hδ hδ')) hL.1
  simp only [lt_min_iff] at bound
  have h0 := fun t => (pos t).le
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun t => (diff t).continuousAt
  obtain ⟨b, hb, blo⟩ := (isCompact_Icc (a := a) (b := s.topTime)).exists_forall_le'
    hc.continuousOn (fun t _ => pos t)
  refine ⟨b / 2, half_pos hb, w, hc, fun t ht => ⟨(half_lt_self hb).trans_le (blo t ht),
    (bound _ ht.1).1.1⟩, Kr_compact hs a hc h0, ?_, ?_⟩
  · rintro p ⟨⟨ht, hp⟩, hr⟩
    exact wave p ht hr (hp.trans_lt (bound _ ht.1).1.2)
  rintro g hg heq p ⟨hp, -⟩ ht hr
  have rim_step : PastStep g {p | rim ≤ rad (sp p)} p :=
    .of_mem_nhds (((c_rad.tendsto p).eventually (eventually_gt_nhds hr)).mono fun _ h => h.le)
  refine (past hs hc h0 (diff _) hp ht ?_).inter rim_step
  intro B hB he v hv
  have hn : 0 < B.gap p := he.symm ▸ pos _
  have hslice := (hg p hp.1).1
  have hdist := dist_proj hs hB hp.1 hg heq
  have hw := (bound _ hp.1.1).2
  rw [← he] at hw ⊢
  rcases hB with rfl | rfl
  · exact hH L hL.2.1 hp.1 hn hw.1 hslice hdist hv
  · exact hG L hL.2.2 hp.1 hn hw.2 hslice hdist hv

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair
