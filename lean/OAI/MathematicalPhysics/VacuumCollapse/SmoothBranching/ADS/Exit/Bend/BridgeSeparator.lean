module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Bend.APIBend
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Wedge and separator at the bend

The geometry is specified by an esc chart taking bottom to bend,
preserving the time sign at the inner anchor. It follows that it
preserves the sides all along the seam. For any compatible metrics
with the horizontal slices spacelike it preserves the time orientation
there also. These are the two facts allowing the splice along the bend.

Here we also take care of the incidence geometry across such a splice:

* Wedge in exterior coordinates and bend with a cut at marker time;
  fitting a compact piece onto it.
* Annotating the joined piece: the bottom and exit marker well-defined
  with one-sidedness through the seam.

These parts do not yet involve a spacetime solution on the joint piece.
Used in ADd3 and ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Bend

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

section

/-! ## Horizontal level sets -/

variable {x : V 3}

theorem horizontal {t : V 4 → ℝ} (ht : DifferentiableAt ℝ t (tx 0 x)) {c : ℝ}
    (hz : ∀ᶠ y in 𝓝 x, t (tx 0 y) = c)
    (v : V 4) :
    fderiv ℝ t (tx 0 x) v = v 0 * pd 0 t (tx 0 x) := by
  have he : (fun y => t (tx 0 y)) =ᶠ[𝓝 x] fun _ => c := hz
  rw [fderiv_apply_eq_sum_pd, Fin.sum_univ_succ]
  simp only [← pd_tx_right ht, he.pd_eq, pd_const, mul_zero, Finset.sum_const_zero,
    add_zero, smul_eq_mul]

theorem vertical {t : V 4 → ℝ} (ht : ContDiffAt ℝ 1 t (tx 0 x))
    (hp : 0 < pd 0 t (tx 0 x))
    (hz : ∀ᶠ y in 𝓝 x, t (tx 0 y) = 0) :
    ∀ᶠ q in 𝓝 (tx 0 x), (t q ≤ 0 ↔ q 0 ≤ 0) ∧ (0 ≤ t q ↔ 0 ≤ q 0) := by
  have hc := (ht.pd (m := 0) 0 (by simp)).continuousAt
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    ((ht.eventually (by simp)).and (hc.eventually (lt_mem_nhds hp)))
  have hs : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by
    simpa only [sp_tx] using continuous_sp.tendsto (tx 0 x)
  filter_upwards [Metric.ball_mem_nhds _ hr, hs.eventually hz] with q hq he
  rw [← tx_sp q, Metric.mem_ball, dist_tx, max_lt_iff] at hq
  have hline (s) (hs : s ∈ Metric.ball 0 r) := @h (tx s (sp q)) (by
    rw [dist_tx]
    exact max_lt hs hq.2)
  have hm : StrictMonoOn (fun s => t (tx s (sp q))) (Metric.ball 0 r) := by
    have hd s hs := hasDerivAt_tx_left ((hline s hs).1.differentiableAt one_ne_zero)
    refine strictMonoOn_of_deriv_pos (convex_ball ..)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [(hd s (interior_subset hs)).deriv]
    exact (hline _ (interior_subset hs)).2
  have h0 := Metric.mem_ball_self (x := (0 : ℝ)) hr
  simpa only [tx_sp, he] using And.intro (hm.le_iff_le hq.1 h0) (hm.le_iff_le h0 hq.1)

/-! ## Continuity argument along each radial segment -/

public theorem radial_pos {a b : ℝ} {F : V 3 → ℝ}
    (ha : 0 < a)
    (hpos : ∀ y, rad y = a → 0 < F y)
    (hc : ∀ y, rad y ∈ Icc a b → ContinuousAt F y ∧ F y ≠ 0)
    (hx : rad x ∈ Icc a b) : 0 < F x := by
  by_contra! hn
  have hx0 := rad_pos_iff.mp (ha.trans_le hx.1)
  let y := fun t : ℝ => t • dir x
  have hr (t) (ht : a ≤ t) : rad (y t) = t := by
    rw [rad_smul, abs_of_pos (ha.trans_le ht), rad_dir hx0, mul_one]
  have hc' (t) (ht : t ∈ Icc a (rad x)) :=
    hc (y t) (by rw [hr t ht.1]; exact ⟨ht.1, ht.2.trans hx.2⟩)
  have hct : ContinuousOn (F ∘ y) (Icc a (rad x)) := fun t ht =>
    ((hc' t ht).1.comp (continuousAt_id.smul continuousAt_const)).continuousWithinAt
  have hi : 0 ∈ Icc (F (y (rad x))) (F (y a)) :=
    ⟨by simpa only [y, rad_smul_dir] using hn, (hpos _ (hr a le_rfl)).le⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hx.1 hct hi
  exact (hc' t ht).2 he

/-! ## Separator sign -/

variable {d : Bend} {M : Model}

namespace Ok

variable (h : d.Ok M)
include h

public theorem continuous_seat : Continuous d.seat :=
  continuous_const.tx h.continuous_seat3

public theorem sep_cd {q : V 4} (hq : d.anchor ≤ rad (sp q)) :
    ContDiffAt ℝ ∞ d.sep q :=
  let hne := rad_pos_iff.mp (h.anchor.trans_le hq)
  (contDiffAt_apply ..).sub
    ((h.smooth _ hq).comp q ((contDiffAt_rad hne).comp q contDiff_sp.contDiffAt))

public theorem sp_esc_seat (hx : d.anchor ≤ rad x) :
    sp (d.esc (d.seat x)) = x := by
  rw [h.esc_seat hx, outer, sp_tx]

public theorem sep_esc_cd (hx : d.anchor ≤ rad x) :
    ContDiffAt ℝ ∞ (d.sep ∘ d.esc) (d.seat x) :=
  (h.sep_cd (by rwa [h.sp_esc_seat hx])).comp _ (h.cd x hx).self_of_nhds

theorem sep_zero (hx : d.anchor ≤ rad x) :
    ∀ᶠ y in 𝓝 (d.seat3 x), (d.sep ∘ d.esc) (tx 0 y) = 0 := by
  rw [← h.open_seat3.map_nhds_eq h.continuous_seat3.continuousAt, eventually_map]
  filter_upwards [h.map x hx] with y hy
  change d.sep (d.esc (d.seat y)) = 0
  rw [hy, outer, sep, tx_zero, sp_tx, sub_self]

public theorem esc_diff (hx : d.anchor ≤ rad x) :
    DifferentiableAt ℝ d.esc (d.seat x) :=
  (h.cd x hx).self_of_nhds.differentiableAt (by simp)

theorem sep_fderiv (hx : d.anchor ≤ rad x) (v : V 4) :
    fderiv ℝ (d.sep ∘ d.esc) (d.seat x) v =
      v 0 * pd 0 (d.sep ∘ d.esc) (d.seat x) :=
  horizontal ((h.sep_esc_cd hx).differentiableAt (by simp)) (h.sep_zero hx) v

theorem sep_ne (hx : d.anchor ≤ rad x) :
    pd 0 (d.sep ∘ d.esc) (d.seat x) ≠ 0 := by
  let A := jacmat d.esc (d.seat x)
  have hu := (A.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr (h.det x hx))
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (Pi.single 0 1)
  rw [jacmat_mulVec] at hv
  have hd : DifferentiableAt ℝ d.sep (d.esc (d.seat x)) :=
    (h.sep_cd (by rwa [h.sp_esc_seat hx])).differentiableAt (by simp)
  intro hn
  have he := h.sep_fderiv hx v
  rw [fderiv_comp _ hd (h.esc_diff hx), ContinuousLinearMap.comp_apply, hv, hn, mul_zero] at he
  rw [h.esc_seat hx, outer] at hd he
  have ht := hasDerivAt_tx_left hd
  rw [pd, he] at ht
  simp only [sep, tx_zero, sp_tx] at ht
  exact zero_ne_one (ht.unique ((hasDerivAt_id' _).sub_const _))

theorem sep_anchor (hx : rad x = d.anchor) :
    d.sep ∘ d.esc =ᶠ[𝓝 (d.seat x)] fun p => d.esc p 0 - d.origin := by
  have hc : Tendsto (fun p => rad (sp (d.esc p))) (𝓝 (d.seat x)) (𝓝 d.anchor) := by
    have he : rad (sp (d.esc (d.seat x))) = d.anchor := by rwa [h.sp_esc_seat hx.ge]
    rw [← he]
    exact (continuous_rad.comp continuous_sp).continuousAt.tendsto.comp
      (h.esc_diff hx.ge).continuousAt.tendsto
  filter_upwards [hc.eventually h.flat] with p hp
  exact congrArg (d.esc p 0 - ·) hp

public theorem sep_pos (hx : d.anchor ≤ rad x) :
    0 < pd 0 (d.sep ∘ d.esc) (d.seat x) := by
  refine radial_pos (F := pd 0 (d.sep ∘ d.esc) ∘ d.seat) h.anchor ?_ ?_ ⟨hx, le_rfl⟩
  · intro y hy
    rw [Function.comp_apply, (h.sep_anchor hy).pd_eq, pd_sub_const,
      pd_apply (h.esc_diff hy.ge)]
    exact h.sign _ hy
  · intro y hy
    have cd := ((h.sep_esc_cd hy.1).pd (m := 0) 0 (by simp)).continuousAt
    exact ⟨cd.comp h.continuous_seat.continuousAt, h.sep_ne hy.1⟩

/-- Through the whole seam, the compact core (nonnegative compact time)
lies on or above the bend, and only meets it in its bottom. -/
public theorem sides (hx : d.anchor ≤ rad x) :
    ∀ᶠ p in 𝓝 (d.seat x), (d.sep (d.esc p) ≤ 0 ↔ p 0 ≤ 0) ∧
      (0 ≤ d.sep (d.esc p) ↔ 0 ≤ p 0) :=
  vertical ((h.sep_esc_cd hx).of_le (by simp)) (h.sep_pos hx) (h.sep_zero hx)

public theorem positive_anchor (hx : rad x = d.anchor) {v : V 4} (hv : 0 < v 0) :
    0 < (jacmat d.esc (d.seat x) *ᵥ v) 0 := by
  rw [jacmat_mulVec]
  have hpos : 0 < fderiv ℝ (d.sep ∘ d.esc) (d.seat x) v :=
    (h.sep_fderiv hx.ge v).symm ▸ mul_pos hv (h.sep_pos hx.ge)
  rw [(h.sep_anchor hx).fderiv_eq, fderiv_sub_const, fderiv_apply (h.esc_diff hx.ge)] at hpos
  exact hpos

/-- If the seam chart pulls one metric back to the other on the seam
and horizontal slices are spacelike in both charts, then on the seam
the image of the future unit normal has positive time. -/
public theorem preserves_normal {a b : V 4 → Mat 4 4} {r : ℝ}
    (hs : ∀ y : V 3, rad y ∈ Icc d.anchor r →
      ContinuousAt a (d.seat y) ∧ Sliced (a (d.seat y)) ∧
      Sliced (b (d.esc (d.seat y))) ∧
      a (d.seat y) = Coord.pullback d.esc b (d.seat y))
    (hx : rad x ∈ Icc d.anchor r) :
    0 < (jacmat d.esc (d.seat x) *ᵥ sliceNormal (a (d.seat x))) 0 := by
  let F := fun p => (jacmat d.esc p *ᵥ sliceNormal (a p)) 0
  refine radial_pos (F := F ∘ d.seat) h.anchor ?_ ?_ hx
  · intro y hy
    exact h.positive_anchor hy (hs y ⟨hy.ge, hy.trans_le (hx.1.trans hx.2)⟩).2.1.sliceNormal_time.2
  · intro y hy
    obtain ⟨hc, ha, hb, he⟩ := hs y hy
    constructor
    · have hA := ((h.cd y hy.1).self_of_nhds.jacmat (r := 0) (by simp)).continuousAt
      have hv : ContinuousAt (fun p => sliceNormal (a p)) (d.seat y) :=
        hc.tendsto.sliceNormal ha
      have hF : ContinuousAt F (d.seat y) :=
        (continuous_apply 0).continuousAt.comp (hA.matrix_mulVec hv)
      exact hF.comp h.continuous_seat.continuousAt
    · let v := jacmat d.esc (d.seat y) *ᵥ sliceNormal (a (d.seat y))
      have hv : bil (b (d.esc (d.seat y))) v v < 0 := by
        unfold Coord.pullback at he
        rw [← bil_pull, ← he]
        exact ha.sliceNormal_time.1
      rcases hb.good.time_or_neg hv with hpos | hneg
      · exact hpos.2.ne'
      · exact (neg_pos.mp hneg.2).ne

end Ok
end

@[expose] public section

/-! ## Wedge geometry -/

variable (d : Bend)

/-- Bottom labels after splice, up to radius `w`. -/
def patch (M : Model) (w : ℝ) : Set (V 3) :=
  {x | rad x ≤ w ∧ d.seat x ∈ M.K}

/-- Inner bottom in the compact core. -/
def lip (M : Model) : Set (V 4) :=
  d.seat '' d.patch M d.anchor

def rim (w : ℝ) : Set (V 3) :=
  {x | rad x ∈ Icc d.anchor w}

/-- Wedge of the exterior; in core coordinates. -/
def wedge (R w : ℝ) : Set (V 4) :=
  {p | sp p ∈ d.rim w ∧ p 0 ∈ Icc d.origin (2 * R) ∧ d.sep p ≤ 0}

/-- Outer bottom in the wedge. -/
def base (w : ℝ) : Set (V 4) :=
  tx d.origin '' d.rim w

/-- Joining seam in the compact core. -/
def seam (R : ℝ) : Set (V 4) :=
  d.seat '' d.rim (d.cut R)

/-- The setting for joining a compact piece with a wedge. -/
structure Fit (M : Model) (R w : ℝ) (L : Set (V 4)) : Prop where
  ok : d.Ok M
  cut : d.GoodCut R
  size : d.cut R < w
  compact : IsCompact M.K
  above : ∀ p ∈ L, 0 ≤ p 0
  bottom : ∀ x, tx 0 x ∈ L ↔ tx 0 x ∈ M.K ∧ rad x ≤ d.index (d.cut R)

theorem compact_rim (w : ℝ) : IsCompact (d.rim w) :=
  (isCompact_rad_le w).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    (fun _ hx => hx.2)

theorem compact_base (w : ℝ) : IsCompact (d.base w) :=
  (d.compact_rim w).image (continuous_const.tx continuous_id)

theorem spaceTime_compact {A : Set (V 3)} {B : Set ℝ} (ha : IsCompact A) (hb : IsCompact B) :
    IsCompact {p : V 4 | sp p ∈ A ∧ p 0 ∈ B} := by
  have he : {p : V 4 | sp p ∈ A ∧ p 0 ∈ B} =
      (fun z => tx z.2 z.1) '' (A ×ˢ B) := by
    refine Subset.antisymm (fun p hp => ⟨(sp p, p 0), hp, tx_sp p⟩) ?_
    rintro _ ⟨⟨x, t⟩, h, rfl⟩
    exact ⟨(sp_tx ..).symm ▸ h.1, h.2⟩
  rw [he]
  exact (ha.prod hb).image (continuous_snd.tx continuous_fst)

variable {d} {M : Model} {R w : ℝ} {L : Set (V 4)} {p : V 4} {x : V 3}

theorem mem_base : p ∈ d.base w ↔ sp p ∈ d.rim w ∧ p 0 = d.origin := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [sp_tx]
    exact ⟨hx, rfl⟩
  exact fun hp => ⟨_, hp.1, by rw [← hp.2, tx_sp]⟩

namespace Fit

variable (h : d.Fit M R w L)
include h

theorem compact_patch (r : ℝ) : IsCompact (d.patch M r) :=
  (isCompact_rad_le r).inter_right (h.compact.isClosed.preimage h.ok.continuous_seat)

theorem compact_lip : IsCompact (d.lip M) :=
  (h.compact_patch _).image h.ok.continuous_seat

theorem compact_seam : IsCompact (d.seam R) :=
  (d.compact_rim _).image h.ok.continuous_seat

theorem compact_wedge : IsCompact (d.wedge R w) := by
  let K := {p : V 4 | sp p ∈ d.rim w ∧ p 0 ∈ Icc d.origin (2 * R)}
  have hk : IsCompact K := spaceTime_compact (d.compact_rim w) isCompact_Icc
  have hc : ContinuousOn d.sep K := fun _ hp =>
    (h.ok.sep_cd hp.1.1).continuousAt.continuousWithinAt
  have he : d.wedge R w = {p ∈ K | d.sep p ≤ 0} :=
    Set.ext fun _ => and_assoc.symm
  rw [he]
  exact hk.of_isClosed_subset (hk.isClosed.isClosed_le hc continuousOn_const) (fun _ hp => hp.1)

theorem anchor_cut : d.anchor < d.cut R := h.cut.late.trans h.cut.mem.1

theorem before : d.origin < 2 * R :=
  lt_of_le_of_lt (h.ok.bound _ le_rfl).1 (h.cut.lt _ le_rfl h.anchor_cut)

theorem base_sub : d.base w ⊆ d.wedge R w := by
  intro q hq
  obtain ⟨ha, ht⟩ := mem_base.mp hq
  refine ⟨ha, ⟨ht.ge, ht.trans_le h.before.le⟩, sub_nonpos.mpr ?_⟩
  exact ht.trans_le (h.ok.bound _ ha.1).1

theorem rim_patch : d.rim w ⊆ d.patch M w :=
  fun _ hx => ⟨hx.2, (h.ok.seat_bottom hx.1).1⟩

theorem seat_in (hx : x ∈ d.patch M (d.cut R)) : d.seat x ∈ L :=
  (h.bottom _).mpr ⟨hx.2, (h.ok.rad_seat3 x).trans_le (h.ok.index_mono.monotoneOn
    (rad_nonneg _) (le_trans h.ok.anchor.le h.anchor_cut.le) hx.1)⟩

theorem lip_sub : d.lip M ⊆ L := by
  rintro _ ⟨x, hx, rfl⟩
  exact h.seat_in ⟨hx.1.trans h.anchor_cut.le, hx.2⟩

theorem seam_sub : d.seam R ⊆ L := by
  rintro _ ⟨x, hx, rfl⟩
  exact h.seat_in ⟨hx.2, (h.ok.seat_bottom hx.1).1⟩

theorem splits (hp : p ∈ L) (ht : p 0 = 0) : p ∈ d.seam R ∪ d.lip M := by
  rw [← tx_sp p, ht] at hp ⊢
  obtain ⟨hm, hr⟩ := (h.bottom _).mp hp
  obtain ⟨x, hx, he⟩ := h.ok.onto_seat3 (le_trans h.ok.anchor.le h.anchor_cut.le) hr
  rw [← he] at hm ⊢
  cases le_total d.anchor (rad x) with
  | inl ha => exact Or.inl ⟨_, ⟨ha, hx⟩, rfl⟩
  | inr ha => exact Or.inr ⟨x, ⟨ha, hm⟩, rfl⟩

theorem seam_maps : MapsTo d.esc (d.seam R) (d.wedge R w) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [h.ok.esc_seat hx.1, outer, wedge, mem_ofPred_eq, sep, sp_tx, tx_zero, sub_self]
  refine ⟨⟨hx.1, hx.2.trans h.size.le⟩, ⟨(h.ok.bound _ hx.1).1, ?_⟩, le_rfl⟩
  rcases lt_or_eq_of_le hx.2 with ha | ha
  · exact (h.cut.lt _ hx.1 ha).le
  · rw [ha, h.cut.eqn]

theorem seam_inj : InjOn d.esc (d.seam R) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
  have := congrArg sp he
  rw [h.ok.sp_esc_seat hx.1, h.ok.sp_esc_seat hy.1] at this
  rw [this]

theorem seam_covers (hp : p ∈ d.wedge R w) (hz : d.sep p = 0) :
    p ∈ d.esc '' d.seam R := by
  have ht := sub_eq_zero.mp hz
  have hr : rad (sp p) ≤ d.cut R := le_of_not_gt fun hg =>
    (h.cut.gt _ hg).not_ge (ht.symm.trans_le hp.2.1.2)
  exact ⟨_, ⟨sp p, ⟨hp.1.1, hr⟩, rfl⟩,
    by rw [h.ok.esc_seat hp.1.1, outer, ← ht, tx_sp]⟩

theorem seam_below (hp : p ∈ d.seam R) :
    ∀ᶠ q in 𝓝 p, d.esc q ∈ d.wedge R w → q 0 ≤ 0 := by
  obtain ⟨x, hx, rfl⟩ := hp
  exact (h.ok.sides hx.1).mono fun q hs hp => hs.1.mp hp.2.2

/-- Near the seam, any compact bottom point still corresponds
to the radial label in the wedge chart, up to the cut. -/
theorem seam_bottom (hp : p ∈ d.seam R) :
    ∀ᶠ q in 𝓝 p, q ∈ L → q 0 = 0 →
      sp (d.esc q) ∈ d.patch M (d.cut R) ∧ d.seat (sp (d.esc q)) = q := by
  obtain ⟨x, hx, rfl⟩ := hp
  have hs : Tendsto sp (𝓝 (d.seat x)) (𝓝 (d.seat3 x)) := by
    simpa only [seat, sp_tx] using continuous_sp.tendsto (d.seat x)
  filter_upwards [hs (h.ok.open_seat3.image_mem_nhds (h.ok.map x hx.1))]
    with q hq hL ht
  obtain ⟨y, hy, he⟩ := hq
  change d.esc (d.seat y) = d.outer y at hy
  have eq : q = d.seat y := by rw [seat, he, ← ht, tx_sp]
  rw [eq] at hL ⊢
  rw [hy, outer, sp_tx]
  obtain ⟨hm, hr⟩ := (h.bottom _).mp hL
  rw [h.ok.rad_seat3] at hr
  exact ⟨⟨le_of_not_gt (fun hg => (h.ok.index_mono (le_trans h.ok.anchor.le h.anchor_cut.le)
    (rad_nonneg _) hg).not_ge hr), hm⟩, rfl⟩

theorem seam_inter (hp : p ∈ d.seam R) :
    ∀ᶠ q in 𝓝 p, d.esc q ∈ d.wedge R w → q ∈ L → q ∈ d.seam R := by
  filter_upwards [h.seam_bottom hp, h.seam_below hp] with q hb ht hw hq
  obtain ⟨hx, he⟩ := hb hq (le_antisymm (ht hw) (h.above q hq))
  exact ⟨_, ⟨hw.1.1, hx.1⟩, he⟩

theorem seam_above (hp : p ∈ d.seam R) :
    ∀ᶠ q in 𝓝 p, q ∈ L →
      d.origin ≤ d.esc q 0 ∧
        (d.esc q 0 = d.origin → q ∈ d.lip M ∨ q ∈ d.seam R ∧ d.esc q ∈ d.base w) := by
  have hb := h.seam_bottom hp
  obtain ⟨x, hx, rfl⟩ := hp
  have hc : Tendsto (fun q => rad (sp (d.esc q))) (𝓝 (d.seat x)) (𝓝 (rad x)) := by
    simpa only [Function.comp_def, h.ok.sp_esc_seat hx.1] using
      ((continuous_rad.comp continuous_sp).continuousAt.comp
        (h.ok.esc_diff hx.1).continuousAt).tendsto
  have hm : ∀ᶠ r in 𝓝 (rad x), d.origin ≤ d.beta r := by
    rcases lt_or_eq_of_le hx.1 with hlt | he
    · exact (le_mem_nhds hlt).mono fun r hr => (h.ok.bound r hr).1
    · rw [← he]
      exact h.ok.flat.mono fun _ hr => hr.ge
  filter_upwards [hb, hc.eventually hm, h.ok.sides hx.1] with q hbq hmq hs hq
  have ht := h.above q hq
  refine ⟨hmq.trans (sub_nonneg.mp (hs.2.mpr ht)), fun he => ?_⟩
  obtain ⟨hq, heq⟩ := hbq hq (le_antisymm (hs.1.mp (sub_nonpos.mpr (he.trans_le hmq))) ht)
  rcases le_total (rad (sp (d.esc q))) d.anchor with ha | ha
  · exact Or.inl ⟨_, ⟨ha, hq.2⟩, heq⟩
  exact Or.inr ⟨⟨_, ⟨ha, hq.1⟩, heq⟩, mem_base.mpr ⟨⟨ha, hq.1.trans h.size.le⟩, he⟩⟩

theorem patch_lip (hx : x ∈ d.patch M d.anchor) :
    x ∈ d.patch M w :=
  ⟨hx.1.trans (h.anchor_cut.trans h.size).le, hx.2⟩

theorem seat_inj {x y} (he : d.seat x = d.seat y) : x = y :=
  h.ok.inj_seat3 (by simpa only [seat, sp_tx] using congrArg sp he)

theorem seat_radius (hx : d.seat x ∈ d.seam R) :
    d.anchor ≤ rad x := by
  obtain ⟨y, hy, he⟩ := hx
  exact h.seat_inj he ▸ hy.1

theorem near_inner (hx : rad x < d.anchor) :
    ∀ᶠ q in 𝓝 (d.seat x), q ∈ L → q 0 = 0 → q ∈ d.lip M := by
  have hn : d.seat x ∈ (d.seam R)ᶜ := fun he => hx.not_ge (h.seat_radius he)
  filter_upwards [h.compact_seam.isClosed.isOpen_compl.mem_nhds hn] with q hq hm ht
  exact Or.resolve_left (h.splits hm ht) hq

theorem flat_anchor (hx : rad x = d.anchor) :
    ∀ᶠ y in 𝓝 x, d.esc (d.seat y) = tx d.origin y := by
  have hc : Tendsto rad (𝓝 x) (𝓝 d.anchor) := by rw [← hx]; exact continuous_rad.tendsto x
  filter_upwards [h.ok.map x hx.ge, hc.eventually h.ok.flat] with y hy he
  rw [hy, outer, he]

/-- Marker at time `2 * R`, through the cut and outwards. -/
theorem wedge_top (ht : p 0 = 2 * R)
    (hr : rad (sp p) ∈ Icc (d.cut R) w) :
    p ∈ d.wedge R w ∧ p ∉ d.base w :=
  ⟨⟨⟨h.anchor_cut.le.trans hr.1, hr.2⟩,
      ⟨h.before.le.trans_eq ht.symm, ht.le⟩,
      sub_nonpos.mpr (ht.trans_le (by
        rcases lt_or_eq_of_le hr.1 with hlt | he
        · exact (h.cut.gt _ hlt).le
        · rw [← he, h.cut.eqn]))⟩,
    fun hp => h.before.ne (by rw [← (mem_base.mp hp).2, ht])⟩

theorem seam_top (hp : p ∈ d.seam R) (ht : d.esc p 0 = 2 * R) :
    rad (sp (d.esc p)) = d.cut R ∧ d.seat (sp (d.esc p)) = p ∧ p ∉ d.lip M := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [h.ok.esc_seat hx.1, outer, tx_zero] at ht
  rw [h.ok.sp_esc_seat hx.1]
  have he := hx.2.eq_or_lt.resolve_right fun hl => (h.cut.lt _ hx.1 hl).ne ht
  refine ⟨he, rfl, ?_⟩
  rintro ⟨y, hy, hxy⟩
  rw [← h.seat_inj hxy] at he
  exact h.anchor_cut.not_ge (he ▸ hy.1)

/-- The only local restrictions near a wedge point above the entry
are the upper time bound, the wall, and (possibly) the bent separator. -/
theorem wedge_local (hp : p ∈ d.wedge R w \ d.base w) :
    ∀ᶠ q in 𝓝 p, rad (sp q) ≤ w → q 0 ≤ 2 * R →
      (d.sep p = 0 → d.sep q ≤ 0) → q ∈ d.wedge R w := by
  have ht := hp.1.2.1.1.lt_of_ne fun he => hp.2 (mem_base.mpr ⟨hp.1.1, he.symm⟩)
  have hr := hp.1.1.1
  have ha : d.anchor < rad (sp p) := hr.lt_of_ne fun he =>
    ht.not_ge ((sub_nonpos.mp hp.1.2.2).trans_eq (by rw [← he, h.ok.flat.self_of_nhds]))
  have hn : ∀ᶠ q in 𝓝 p, d.sep p = 0 ∨ d.sep q ≤ 0 := by
    rcases lt_or_eq_of_le hp.1.2.2 with hl | he
    · exact ((h.ok.sep_cd hr).continuousAt.eventually (ge_mem_nhds hl)).mono
        fun _ hq => .inr hq
    · exact Eventually.of_forall fun _ => .inl he
  filter_upwards [hn,
      (continuous_apply 0).continuousAt.eventually (le_mem_nhds ht),
      (continuous_rad.comp continuous_sp).continuousAt.eventually (le_mem_nhds ha)]
    with q hs hb hl hr ht hsep
  exact ⟨⟨hl, hr⟩, ⟨hb, ht⟩, hs.elim hsep id⟩

end Fit

/-! ## Markers across a splice

Here we keep track of the two closed pieces and their incidence after a splice,
without needing the metric. Besides injectivity, we check that the core lies
locally to the correct side of the entry and of the exit marker, even at the
seam.
-/

variable {Z : Type*}

/-- Bottom label after joining. -/
def root (d : Bend) (a b : V 4 → Z) (x : V 3) : Z :=
  if rad x < d.anchor then b (d.seat x) else a (tx d.origin x)

/-- Exit chart after joining. -/
def cover (d : Bend) (R : ℝ) (X : V 4 → V 4) (a b : V 4 → Z) (p : V 4) : Z :=
  if rad (sp p) < d.cut R then b (X p) else a p

variable [TopologicalSpace Z]

/-- A piece placed in an ambient space. -/
structure Placement (f : V 4 → Z) (D : Set (V 4)) : Prop where
  compact : IsCompact D
  inj : InjOn f D
  continuousAt : ∀ p ∈ D, ContinuousAt f p
  inj_near : ∀ p ∈ D, ∃ U ∈ 𝓝 p, InjOn f U

structure Joined (d : Bend) (M : Model) (R w : ℝ) (L : Set (V 4)) (a b : V 4 → Z)
    (K E : Set Z) : Prop extends d.Fit M R w L where
  left : Placement a (d.wedge R w)
  right : Placement b L
  germ : ∀ p ∈ d.seam R, a ∘ d.esc =ᶠ[𝓝 p] b
  inter : a '' d.wedge R w ∩ b '' L = b '' d.seam R
  core : K = a '' d.wedge R w ∪ b '' L
  entry : E = a '' d.base w ∪ b '' d.lip M

namespace Placement

variable [T2Space Z] {f : V 4 → Z} {D : Set (V 4)} (h : Placement f D)
include h

theorem fiber {z : Z} {P : V 4 → Prop}
    (loc : ∀ p ∈ D, f p = z → ∀ᶠ q in 𝓝 p, q ∈ D → P q) :
    ∀ᶠ y in 𝓝 z, ∀ q ∈ D, f q = y → P q := by
  let U := interior {p | p ∈ D → P p}
  have hc : IsClosed (f '' (D \ U)) :=
    ((h.compact.diff isOpen_interior).image_of_continuousOn
      (fun p hp => (h.continuousAt p hp.1).continuousWithinAt)).isClosed
  have hz : z ∈ (f '' (D \ U))ᶜ := by
    rintro ⟨p, ⟨hp, hn⟩, he⟩
    exact hn (mem_interior_iff_mem_nhds.mpr (loc p hp he))
  filter_upwards [hc.isOpen_compl.mem_nhds hz] with y hy q hq he
  have hu : q ∈ U := by_contra fun hn => hy ⟨q, ⟨hq, hn⟩, he⟩
  exact interior_subset hu hq

theorem reflects (hp : p ∈ D) :
    ∀ᶠ q in 𝓝 p, f q ∈ f '' D → q ∈ D := by
  obtain ⟨U, hu, hi⟩ := h.inj_near p hp
  have hf := h.fiber (P := (· ∈ U)) (z := f p)
    (fun y hy he => (h.inj hy hp he).symm ▸ (eventually_mem_set.mpr hu).mono fun _ hq _ => hq)
  filter_upwards [hu, (h.continuousAt p hp).eventually hf] with q hq hqu
  rintro ⟨p', hp', he⟩
  exact hi (hqu p' hp' he) hq he ▸ hp'

theorem eventually_not {z : Z} (hz : z ∉ f '' D) :
    ∀ᶠ y in 𝓝 z, y ∉ f '' D :=
  (h.compact.image_of_continuousOn
    (fun _ hp => (h.continuousAt _ hp).continuousWithinAt)).isClosed.isOpen_compl.mem_nhds hz

end Placement

namespace Joined

variable {a b : V 4 → Z} {K E : Set Z}
  (h : Joined d M R w L a b K E)
include h

theorem through {q : V 4} (hp : p ∈ d.wedge R w) (hq : q ∈ L) (he : a p = b q) :
    q ∈ d.seam R ∧ d.esc q = p := by
  have hq' : b q ∈ b '' d.seam R := h.inter ▸
    (show b q ∈ a '' d.wedge R w ∩ b '' L from ⟨⟨p, hp, he⟩, _, hq, rfl⟩)
  obtain ⟨r, hr, er⟩ := hq'
  have hq'' := h.right.inj (h.seam_sub hr) hq er ▸ hr
  exact ⟨hq'', h.left.inj (h.seam_maps hq'') hp
    ((h.germ _ hq'').eq_of_nhds.trans he.symm)⟩

omit [TopologicalSpace Z] h in
theorem root_inside (hx : rad x < d.anchor) :
    d.root a b =ᶠ[𝓝 x] b ∘ d.seat := by
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact ite_eq_left hy

theorem root_outside (hx : d.anchor ≤ rad x) :
    d.root a b =ᶠ[𝓝 x] a ∘ tx d.origin := by
  rcases hx.lt_or_eq with hxlt | he
  · filter_upwards [continuous_rad.continuousAt.eventually (le_mem_nhds hxlt)] with y hy
    exact ite_eq_right (not_lt.mpr hy)
  have hs : d.seat x ∈ d.seam R := ⟨x, ⟨hx, he ▸ h.anchor_cut.le⟩, rfl⟩
  filter_upwards [h.flat_anchor he.symm,
    h.ok.continuous_seat.continuousAt.eventually (h.germ _ hs)] with y hy he
  rw [root, ← he, Function.comp_apply, hy, ite_self]; rfl

theorem root_seat (hx : rad x ≤ d.anchor) :
    d.root a b x = b (d.seat x) := by
  rcases hx.lt_or_eq with hl | he
  · exact ite_eq_left hl
  have hs : d.seat x ∈ d.seam R := ⟨x, ⟨he.ge, hx.trans h.anchor_cut.le⟩, rfl⟩
  rw [root, ite_eq_right he.not_lt, ← (h.germ _ hs).eq_of_nhds, Function.comp_apply,
    (h.flat_anchor he).self_of_nhds]

theorem root_split (hx : x ∈ d.patch M w) :
    (tx d.origin x ∈ d.base w ∧ d.root a b x = a (tx d.origin x)) ∨
      (d.seat x ∈ d.lip M ∧ d.root a b x = b (d.seat x) ∧ d.root a b x ∉ a '' d.wedge R w) := by
  rcases lt_or_ge (rad x) d.anchor with hl | hg
  · have hs : d.seat x ∈ d.lip M := ⟨x, ⟨hl.le, hx.2⟩, rfl⟩
    right
    rw [h.root_seat hl.le]
    refine ⟨hs, rfl, ?_⟩
    rintro ⟨_, hp, he⟩
    exact hl.not_ge (h.seat_radius (h.through hp (h.lip_sub hs) he).1)
  exact Or.inl ⟨⟨x, ⟨hg, hx.1⟩, rfl⟩, ite_eq_right hg.not_gt⟩

theorem root_entry : d.root a b '' d.patch M w = E := by
  rw [h.entry]
  apply Subset.antisymm
  · rintro _ ⟨_, hx, rfl⟩
    rcases h.root_split hx with ⟨hp, he⟩ | ⟨hp, he, _⟩
    · exact Or.inl ⟨_, hp, he.symm⟩
    · exact Or.inr ⟨_, hp, he.symm⟩
  rintro _ (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
  · exact ⟨x, h.rim_patch hx, ite_eq_right hx.1.not_gt⟩
  exact ⟨x, h.patch_lip hx, h.root_seat hx.1⟩

theorem root_inj : InjOn (d.root a b) (d.patch M w) := by
  intro x hx y hy he
  rcases h.root_split hx with ⟨hp, ex⟩ | ⟨hp, ex, hn⟩ <;>
    rcases h.root_split hy with ⟨hq, ey⟩ | ⟨hq, ey, hn'⟩
  · have hxy := h.left.inj (h.base_sub hp) (h.base_sub hq) (ex.symm.trans (he.trans ey))
    simpa only [sp_tx] using congrArg sp hxy
  · exact (hn' ⟨_, h.base_sub hp, ex.symm.trans he⟩).elim
  · exact (hn ⟨_, h.base_sub hq, (he.trans ey).symm⟩).elim
  exact h.seat_inj (h.right.inj (h.lip_sub hp) (h.lip_sub hq) (ex.symm.trans (he.trans ey)))

theorem speak [T2Space Z] {z : Z} {P : Z → Prop}
    (hl : ∀ p ∈ d.wedge R w, a p = z → ∀ᶠ q in 𝓝 p, q ∈ d.wedge R w → P (a q))
    (hr : ∀ p ∈ L, b p = z → ∀ᶠ q in 𝓝 p, q ∈ L → P (b q)) :
    ∀ᶠ y in 𝓝 z, y ∈ K → P y := by
  rw [h.core]
  filter_upwards [h.left.fiber (P := P ∘ a) hl, h.right.fiber (P := P ∘ b) hr] with y hl hr
  rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · exact hl p hp rfl
  · exact hr p hp rfl

/-- A coordinate clock from the wedge checks the bottom there,
including at intersections of the bend with that bottom. -/
theorem wedge_clock [T2Space Z] (hp : p ∈ d.base w) {t : Z → ℝ}
    (ht : ∀ᶠ q in 𝓝 p, t (a q) = q 0 - d.origin) :
    ∀ᶠ y in 𝓝 (a p), y ∈ K → 0 ≤ t y ∧ (t y = 0 → y ∈ E) := by
  apply h.speak
  · intro r hr he
    obtain rfl := h.left.inj hr (h.base_sub hp) he
    filter_upwards [ht] with q he hq
    rw [he, h.entry]
    exact ⟨sub_nonneg.mpr hq.2.1.1, fun hz =>
      Or.inl ⟨q, mem_base.mpr ⟨hq.1, sub_eq_zero.mp hz⟩, rfl⟩⟩
  · intro r hr he
    obtain ⟨hs, he'⟩ := h.through (h.base_sub hp) hr he.symm
    have hc : Tendsto d.esc (𝓝 r) (𝓝 p) := by
      rw [← he']
      obtain ⟨x, hx, rfl⟩ := hs
      exact (h.ok.esc_diff hx.1).continuousAt
    filter_upwards [h.seam_above hs, h.germ _ hs, hc.eventually ht]
      with q hab hg he hq
    have heq : t (b q) = d.esc q 0 - d.origin := (congrArg t hg.symm).trans he
    rw [heq, h.entry]
    refine ⟨sub_nonneg.mpr (hab hq).1, fun hz => ?_⟩
    rcases (hab hq).2 (sub_eq_zero.mp hz) with hl | ⟨_, hb⟩
    · exact Or.inr ⟨_, hl, rfl⟩
    exact Or.inl ⟨_, hb, hg⟩

theorem core_clock [T2Space Z] (hx : d.seat x ∈ L) (hr : rad x < d.anchor) {t : Z → ℝ}
    (ht : ∀ᶠ q in 𝓝 (d.seat x), t (b q) = q 0) :
    ∀ᶠ y in 𝓝 (b (d.seat x)), y ∈ K → 0 ≤ t y ∧ (t y = 0 → y ∈ E) := by
  apply h.speak
  · intro p hp he
    exact (hr.not_ge (h.seat_radius (h.through hp hx he).1)).elim
  · intro p hp he
    obtain rfl := h.right.inj hp hx he
    filter_upwards [h.near_inner hr, ht] with q hl he hq
    rw [he, h.entry]
    exact ⟨h.above q hq, fun hz => Or.inr ⟨_, hl hq hz, rfl⟩⟩

end Joined

/-! ## The exit marker -/

/-- Core side of the exit marker. -/
def inner (d : Bend) (R : ℝ) (S : Set (V 4)) :=
  {p ∈ S | rad (sp p) ≤ d.cut R}

structure Located (d : Bend) (R w : ℝ) (L S : Set (V 4)) (X : V 4 → V 4) : Prop where
  loc : ∀ p ∈ S, p 0 = 2 * R ∧ rad (sp p) ≤ w
  maps : MapsTo X (d.inner R S) L
  inj : InjOn X (d.inner R S)
  cont : ∀ p ∈ d.inner R S, ContinuousAt X p
  below : ∀ p ∈ d.inner R S, ∀ᶠ q in 𝓝 p, X q ∈ L → q 0 ≤ 2 * R
  pos : ∀ p ∈ S, rad (sp p) < d.cut R → 0 < X p 0
  edge : ∀ p ∈ S, rad (sp p) = d.cut R →
    X p = d.seat (sp p) ∧ d.esc ∘ X =ᶠ[𝓝 p] id

namespace Joined

variable {a b : V 4 → Z} {K E : Set Z} {S : Set (V 4)} {X : V 4 → V 4}
  (h : Joined d M R w L a b K E) (g : Located d R w L S X)
include h g

theorem at_edge (hp : p ∈ S) (hr : rad (sp p) = d.cut R) :
    b ∘ X =ᶠ[𝓝 p] a := by
  obtain ⟨he, hu⟩ := g.edge p hp hr
  have hs : X p ∈ d.seam R :=
    ⟨_, ⟨h.anchor_cut.le.trans hr.ge, hr.le⟩, he.symm⟩
  filter_upwards [(g.cont p ⟨hp, hr.le⟩).eventually (h.germ _ hs), hu] with q he hu
  exact he.symm.trans (congrArg a hu)

theorem cover_inside (hp : p ∈ d.inner R S) :
    d.cover R X a b =ᶠ[𝓝 p] b ∘ X := by
  rcases hp.2.lt_or_eq with hl | he
  · filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
      (gt_mem_nhds hl)] with q hq using ite_eq_left hq
  filter_upwards [h.at_edge g hp.1 he] with q he
  rw [cover, ← he, Function.comp_apply, ite_self]

theorem cover_outside (hp : p ∈ S) (hr : d.cut R ≤ rad (sp p)) :
    d.cover R X a b =ᶠ[𝓝 p] a := by
  rcases hr.lt_or_eq with hl | he
  · filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
      (le_mem_nhds hl)] with q hq using ite_eq_right (not_lt.mpr hq)
  exact (h.cover_inside g ⟨hp, he.ge⟩).trans (h.at_edge g hp he.symm)

theorem in_wedge (hp : p ∈ S) (hr : d.cut R ≤ rad (sp p)) :
    p ∈ d.wedge R w ∧ p ∉ d.base w :=
  h.wedge_top (g.loc _ hp).1 ⟨hr, (g.loc _ hp).2⟩

theorem in_core (hp : p ∈ d.inner R S) :
    X p ∈ L ∧ X p ∉ d.lip M := by
  refine ⟨g.maps hp, ?_⟩
  rintro ⟨x, hx, he⟩
  rcases hp.2.lt_or_eq with hl | hr
  · have ht := g.pos _ hp.1 hl
    rw [← he, seat, tx_zero] at ht
    exact lt_irrefl _ ht
  have hs := (g.edge p hp.1 hr).1
  rw [← h.seat_inj (he.trans hs)] at hr
  exact h.anchor_cut.not_ge (hr ▸ hx.1)

theorem in_left_iff (hp : p ∈ S) :
    d.cover R X a b p ∈ a '' d.wedge R w ↔ d.cut R ≤ rad (sp p) := by
  constructor
  · rintro ⟨_, hq, he⟩
    by_contra! hn
    rw [(h.cover_inside g ⟨hp, hn.le⟩).eq_of_nhds] at he
    obtain ⟨_, _, es⟩ := (h.through hq (g.maps ⟨hp, hn.le⟩) he).1
    have ht := g.pos _ hp hn
    rw [← es, seat, tx_zero] at ht
    exact lt_irrefl _ ht
  intro hr
  exact ⟨p, (h.in_wedge g hp hr).1, (h.cover_outside g hp hr).eq_of_nhds.symm⟩

theorem in_right_iff (hp : p ∈ S) :
    d.cover R X a b p ∈ b '' L ↔ p ∈ d.inner R S := by
  constructor
  · rintro ⟨q, hq, he⟩
    refine ⟨hp, ?_⟩
    by_contra! hn
    rw [(h.cover_outside g hp hn.le).eq_of_nhds] at he
    obtain ⟨hs, eq⟩ := h.through (h.in_wedge g hp hn.le).1 hq he.symm
    apply hn.ne'
    rw [← eq]
    exact (h.seam_top hs ((congrFun eq 0).trans (g.loc _ hp).1)).1
  intro hi
  exact ⟨_, g.maps hi, (h.cover_inside g hi).eq_of_nhds.symm⟩

theorem cover_maps : MapsTo (d.cover R X a b) S (K \ E) := by
  intro p hp
  constructor
  · rw [h.core, mem_union, h.in_left_iff g hp, h.in_right_iff g hp]
    exact (le_total _ _).imp_right (fun hr => ⟨hp, hr⟩)
  rw [h.entry]
  rintro (⟨q, hq, he⟩ | ⟨q, hq, he⟩)
  · have hr := (h.in_left_iff g hp).mp ⟨q, h.base_sub hq, he⟩
    rw [(h.cover_outside g hp hr).eq_of_nhds] at he
    obtain ⟨hw, hn⟩ := h.in_wedge g hp hr
    exact hn (h.left.inj (h.base_sub hq) hw he ▸ hq)
  · have hi := (h.in_right_iff g hp).mp ⟨q, h.lip_sub hq, he⟩
    rw [(h.cover_inside g hi).eq_of_nhds] at he
    exact (h.in_core g hi).2 (h.right.inj (h.lip_sub hq) (g.maps hi) he ▸ hq)

theorem cover_inj : InjOn (d.cover R X a b) S := by
  intro p hp q hq he
  have hk := (h.cover_maps g hp).1
  rw [h.core] at hk
  rcases hk with hl | hr
  · have hr := (h.in_left_iff g hp).mp hl
    have hr' := (h.in_left_iff g hq).mp (he ▸ hl)
    rw [(h.cover_outside g hp hr).eq_of_nhds, (h.cover_outside g hq hr').eq_of_nhds] at he
    exact h.left.inj (h.in_wedge g hp hr).1 (h.in_wedge g hq hr').1 he
  · have hi := (h.in_right_iff g hp).mp hr
    have hi' := (h.in_right_iff g hq).mp (he ▸ hr)
    rw [(h.cover_inside g hi).eq_of_nhds, (h.cover_inside g hi').eq_of_nhds] at he
    exact g.inj hi hi' (h.right.inj (g.maps hi) (g.maps hi') he)

theorem cover_cont (hp : p ∈ S) :
    ContinuousAt (d.cover R X a b) p := by
  rcases le_total (d.cut R) (rad (sp p)) with hr | hr
  · exact (h.left.continuousAt _ (h.in_wedge g hp hr).1).congr (h.cover_outside g hp hr).symm
  · have hi : p ∈ d.inner R S := ⟨hp, hr⟩
    exact ((h.right.continuousAt _ (g.maps hi)).comp (g.cont _ hi)).congr
      (h.cover_inside g hi).symm

theorem below [T2Space Z] (hp : p ∈ S) :
    ∀ᶠ q in 𝓝 p, d.cover R X a b q ∈ K → q 0 ≤ 2 * R := by
  have hc := h.cover_cont g hp
  have hl : ∀ᶠ q in 𝓝 p, d.cover R X a b q ∈ a '' d.wedge R w → q 0 ≤ 2 * R := by
    by_cases hk : d.cover R X a b p ∈ a '' d.wedge R w
    · have hr := (h.in_left_iff g hp).mp hk
      filter_upwards [h.cover_outside g hp hr, h.left.reflects (h.in_wedge g hp hr).1]
        with q he hm hq
      exact (hm (he ▸ hq)).2.1.2
    exact (hc.eventually (h.left.eventually_not hk)).mono fun _ hn hq => (hn hq).elim
  have hr : ∀ᶠ q in 𝓝 p, d.cover R X a b q ∈ b '' L → q 0 ≤ 2 * R := by
    by_cases hk : d.cover R X a b p ∈ b '' L
    · have hi := (h.in_right_iff g hp).mp hk
      filter_upwards [h.cover_inside g hi,
          (g.cont _ hi).eventually (h.right.reflects (g.maps hi)), g.below _ hi]
        with q he hm hl hq
      rw [Function.comp_apply] at he
      exact hl (hm (he ▸ hq))
    exact (hc.eventually (h.right.eventually_not hk)).mono fun _ hn hq => (hn hq).elim
  rw [h.core]
  exact (hl.and hr).mono fun _ hlr hk => Or.elim hk hlr.1 hlr.2

end Joined

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Bend
