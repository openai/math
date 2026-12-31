module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Drain

/-!
# Support geometry and useful region

Uniform cone conditions for a family of masks used together by the
vacuum solver. These allow triangular control regarding the direction
of advance across the horizon, also allowing small Lipschitz tilts.
They enable us to pass to better regularity beyond any mask
containing the rough region well inside.

Accordingly we describe a useful open region sufficient for launches:
front of repair and good regularity (outside at least one such mask).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Topology
open CEFE Sweep Constraint
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open PDE

variable {B : Box} {σ : ℝ} {x : V 3} {m : V 3 → ℝ}

abbrev base (B : Box) : Set (V 3) := rho ⁻¹' Icc 0 B.Z

structure Margin (B : Box) (σ : ℝ) : Prop extends B.Layout where
  pos : 0 < σ
  room' : 4 * σ < B.Z
  shallow : ∀ x ∈ base B, rho x ≤ 4 * σ → B.A x < -σ
  deep : ∀ x ∈ base B, rho x = B.Z → σ < B.A x
  rise : ∀ x ∈ base B, ∃ v, σ * ‖v‖ < fderiv ℝ B.A x v

lemma graph (h : B.Layout) (hx : x ∈ base B) :
    ContDiffAt ℝ 3 B.A x ∧ grad B.A x ≠ 0 :=
  have hband := (h.K_band (h.bottom_iff.mpr hx)).2
  have hs : |rho x| < B.R := (depth_tx ..) ▸ hband
  ⟨h.graph_cd _ hs, h.graph_ne _ hs⟩

namespace Margin

lemma exists_margin (h : B.Layout) : ∃ σ, Margin B σ := by
  have hb : IsCompact (base B) := (compact_rho_upper 0).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rho) (fun _ hx => hx.1)
  have small : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ base B,
      (rho x ≤ 4 * s → B.A x < -s) ∧
      (rho x = B.Z → s < B.A x) ∧
      ∃ v, s * ‖v‖ < fderiv ℝ B.A x v := by
    refine hb.eventually_all fun x hx => ?_
    obtain ⟨ha,hne⟩ := graph h hx
    have ht : Tendsto Prod.fst (𝓝 0 ×ˢ 𝓝 x) (𝓝 (0 : ℝ)) := tendsto_fst
    have hu : Tendsto Prod.snd (𝓝 (0 : ℝ) ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
    have hv := ha.continuousAt.tendsto.comp hu
    have hr := (continuous_rho.tendsto x).comp hu
    refine .and ?_ (.and ?_ ?_)
    · rcases hx.1.eq_or_lt with hx|hx
      · exact (hv.eventually_lt ht.neg (by rw [neg_zero]; exact h.wall_neg hx.symm)).mono
          fun _ hz _ => hz
      · exact ((ht.const_mul 4).eventually_lt hr (by rwa [mul_zero])).mono
          fun _ hz hw => (hz.not_ge hw).elim
    · rcases hx.2.eq_or_lt with hx|hx
      · exact (ht.eventually_lt hv (h.top_pos hx)).mono fun _ hz _ => hz
      · exact (hr.eventually_lt tendsto_const_nhds hx).mono
          fun _ hz hw => (hz.ne hw).elim
    · obtain ⟨v,hv⟩ : ∃ v, 0 < fderiv ℝ B.A x v := by
        by_contra! hn
        apply hne
        have zero (v) : fderiv ℝ B.A x v = 0 :=
          le_antisymm (hn v) (neg_nonpos.mp (by rw [← map_neg]; exact hn _))
        exact funext fun _ => zero _
      have hd := ((ha.continuousAt_fderiv (by decide)).clm_apply
        (continuousAt_const (y := v))).tendsto.comp hu
      exact ((ht.mul_const ‖v‖).eventually_lt
        hd (by rwa [zero_mul])).mono
          fun _ hz => ⟨v,hz⟩
  obtain ⟨s,hs,hs0,hroom⟩ :=
    ((small.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT (show 0 < B.Z / 4 by linarith [h.Z_pos])))).exists
  exact ⟨s,h,hs0,by linarith,fun x hx => (hs x hx).1,
    fun x hx => (hs x hx).2.1,fun x hx => (hs x hx).2.2⟩

lemma compact (h : Margin B σ) (hm : Box.Mask σ m) :
    IsCompact (B.mask m) := by
  refine (compact_rho_upper 0).of_isClosed_subset ?_ (fun _ hx => hx.1)
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
  by_cases h0 : 0 ≤ rho x
  · obtain ⟨hz,ha⟩ : rho x ≤ B.Z ∧ B.A x < m x := by
      by_contra! hw; exact hx ⟨h0,hw⟩
    have hb : x ∈ base B := ⟨h0,hz⟩
    have hlt := hz.lt_of_ne fun hz =>
      (h.deep _ hb hz).not_ge (ha.le.trans (abs_le.mp (hm.size x)).2)
    filter_upwards [(continuous_rho.tendsto x).eventually_lt tendsto_const_nhds hlt,
      (graph h.toLayout hb).1.continuousAt.tendsto.eventually_lt
        (hm.continuous.tendsto x) ha] with y hy hy' hn using hy'.not_ge (hn.2 hy.le)
  · filter_upwards [(continuous_rho.tendsto x).eventually_lt tendsto_const_nhds
      (not_le.mp h0)] with y hy hn using hy.not_ge hn.1

lemma advance (h : Margin B σ) (hm : Box.Mask σ m)
    (hx : x ∈ B.mask m) : 4 * σ < rho x := by
  by_contra! hn
  have hb : x ∈ base B := ⟨hx.1, hn.trans h.room'.le⟩
  exact (h.shallow _ hb hn).not_ge (((abs_le.mp (hm.size x)).1).trans (hx.2 hb.2))

private lemma full (h : Margin B σ) (hz : B.Z ≤ rho x) :
    ∀ᶠ y in 𝓝 x, ∀ m, Box.Mask σ m → y ∈ B.mask m := by
  have hx := h.Z_pos.trans_le hz
  rcases hz.eq_or_lt with hz|hz
  · have hb : x ∈ base B := ⟨hx.le,hz.ge⟩
    filter_upwards [
      tendsto_const_nhds.eventually_lt (continuous_rho.tendsto x) hx,
      tendsto_const_nhds.eventually_lt (graph h.toLayout hb).1.continuousAt.tendsto
        (h.deep _ hb hz.symm)]
      with y hy hy' m hm using ⟨hy.le, fun _ => (abs_le.mp (hm.size y)).2.trans hy'.le⟩
  · filter_upwards [tendsto_const_nhds.eventually_lt (continuous_rho.tendsto x) hz]
      with y hy _ _ using ⟨(h.Z_pos.trans hy).le, fun hn => (hy.not_ge hn).elim⟩

private lemma step (h : Margin B σ) (hm : Box.Mask σ m)
    {w : V 3} {t : ℝ} (ht : 0 < t) (hx : x ∈ B.mask m)
    (good : ∀ s ∈ Icc 0 t, (x + s • w) ∈ base B ∧
      σ * ‖w‖ < fderiv ℝ B.A (x + s • w) w) :
    x + t • w ∈ B.mask m := by
  have hb : x ∈ base B := by simpa using (good 0 ⟨le_rfl,ht.le⟩).1
  have diff (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun u => B.A (x + u • w)) (fderiv ℝ B.A (x + s • w) w) s := by
    refine ((graph h.toLayout (good s hs).1).1.differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt s ?_
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const w).const_add x
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope _ _ ht
    (fun s hs => (diff s hs).continuousAt.continuousWithinAt)
    (fun s hs => diff s (Ioo_subset_Icc_self hs))
  rw [zero_smul, add_zero, sub_zero] at e
  have ha := (good s (Ioo_subset_Icc_self hs)).2
  rw [e, lt_div_iff₀ ht] at ha
  have hl := hm.lip (x + t • w) x
  have hd : dist (x + t • w) x = ‖t • w‖ := by rw [add_comm, dist_add_self_left]
  rw [hd, norm_smul, Real.norm_of_nonneg ht.le, Real.dist_eq] at hl
  exact ⟨(good t ⟨ht.le,le_rfl⟩).1.1,fun _ => by linarith [(abs_le.mp hl).2, hx.2 hb.2]⟩

abbrev Zoom := (V 3 × V 3) × ℝ
def tip (z : Zoom) := z.1.1 + z.2 • z.1.2
abbrev zoom (x v : V 3) : Filter Zoom := 𝓝 ((x,v),0)

private lemma tip_lim (x v : V 3) :
    Tendsto tip (zoom x v) (𝓝 x) := by
  have hc : Continuous tip := continuous_fst.fst.add (continuous_snd.smul continuous_fst.snd)
  simpa only [tip, zero_smul, add_zero] using hc.tendsto ((x,v),0)

private lemma all_smaller {v : V 3} {P : Zoom → Prop} (h : ∀ᶠ z in zoom x v, P z) :
    ∀ᶠ z in zoom x v, ∀ s ∈ Icc 0 z.2, P (z.1,s) := by
  obtain ⟨r,hr,hv⟩ := Metric.eventually_nhds_iff.mp h
  refine Metric.eventually_nhds_iff.mpr ⟨r,hr,fun z hz s hs => hv ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hz ⊢
  refine ⟨hz.1, lt_of_le_of_lt ?_ hz.2⟩
  simpa [abs_of_nonneg hs.1, abs_of_nonneg (hs.1.trans hs.2)] using hs.2

private lemma local_rise (h : Margin B σ) (hx : 0 < rho x) :
    ∃ v, ∀ᶠ z in zoom x v, ∀ m, Box.Mask σ m →
      z.1.1 ∈ B.mask m → 0 < z.2 → tip z ∈ B.mask m := by
  rcases le_or_gt B.Z (rho x) with hz | hz
  · exact ⟨0, ((tip_lim x 0).eventually (h.full hz)).mono fun _ hf m hm _ _ => hf m hm⟩
  have hb : x ∈ base B := ⟨hx.le,hz.le⟩
  obtain ⟨v,hv⟩ := h.rise _ hb
  have slope : ∀ᶠ z in zoom x v, tip z ∈ base B ∧
      σ * ‖z.1.2‖ < fderiv ℝ B.A (tip z) z.1.2 := by
    refine .and (((continuous_rho.tendsto x).comp (tip_lim x v)).eventually
      (eventually_mem_set.mpr (Icc_mem_nhds hx hz))) ?_
    have hw : Tendsto (fun z => z.1.2) (zoom x v) (𝓝 v) :=
      continuous_fst.snd.tendsto _
    have hc : ContinuousAt (fun z : V 3 × V 3 => fderiv ℝ B.A z.1 z.2) (x,v) :=
      (((graph h.toLayout hb).1.continuousAt_fderiv (by decide)).comp
        (x := (x,v)) continuousAt_fst).clm_apply continuousAt_snd
    exact (hw.norm.const_mul σ).eventually_lt
      (hc.tendsto.comp ((tip_lim x v).prodMk_nhds hw)) hv
  exact ⟨v,(all_smaller slope).mono fun _ hs _ hm hy ht => h.step hm ht hy hs⟩

end Margin

lemma half_norm (hx : 0 ≤ rho x) : ‖x‖ < 1/2 :=
  (norm_of_rho_nonneg hx).trans_lt (by unfold radius; norm_num)

def ink (B : Box) (m : V 3 → ℝ) := copies (B.mask m)
def inks (B : Box) (σ : ℝ) := {D | ∃ m, Box.Mask σ m ∧ D = ink B m}

lemma mem_ink : x ∈ ink B m ↔ reduce x ∈ B.mask m :=
  mem_copies_iff fun _ hy => half_norm hy.1

lemma local_ink (hx : 0 ≤ rho x) : x ∈ ink B m ↔ x ∈ B.mask m := by
  rw [mem_ink, reduce_eq (half_norm hx)]

lemma mem_inks (B : Box) (hm : Box.Mask σ m) : ink B m ∈ inks B σ :=
  ⟨m,hm,rfl⟩

namespace Margin

private lemma zoomed (h : Margin B σ) (x : V 3) :
    ∃ v, ∀ᶠ z in zoom x v, ∀ D ∈ inks B σ,
      z.1.1 ∈ D → 0 < z.2 → tip z ∈ D := by
  have proj (v) : Tendsto (fun z => z.1.1) (zoom x v) (𝓝 x) := continuous_fst.fst.tendsto _
  by_cases hx : x ∈ copies {y | 4 * σ ≤ rho y}
  · obtain ⟨n,hn⟩ := hx
    have hx : 0 < rho (x + latt n) := lt_of_lt_of_le (by linarith [h.pos]) hn
    obtain ⟨v,hv⟩ := h.local_rise hx
    have ht : Tendsto (fun z => ((z.1.1 + latt n,z.1.2),z.2))
        (zoom x v) (zoom (x + latt n) v) :=
      (((continuous_fst.fst.add continuous_const).prodMk continuous_fst.snd).prodMk
        continuous_snd).tendsto _
    refine ⟨v,?_⟩
    filter_upwards [ht.eventually hv,
      (proj v).eventually (reduce_eventuallyEq (half_norm hx.le))] with z hz he
    rintro _ ⟨m,hm,rfl⟩ hy hp
    rw [mem_ink, he] at hy
    exact ⟨n, by rw [tip, add_right_comm]; exact hz m hm hy hp⟩
  · refine ⟨0,?_⟩
    filter_upwards [(proj 0).eventually ((isClosed_copies
      (compact_rho_upper _)).isOpen_compl.eventually_mem hx)] with z hz
    rintro _ ⟨m,hm,rfl⟩ ⟨n,hn⟩
    exact (hz ⟨n,(h.advance hm hn).le⟩).elim

lemma cones (h : Margin B σ) : ConeFamily (inks B σ) where
  closed := by rintro _ ⟨_,hm,rfl⟩; exact isClosed_copies (h.compact hm)
  periodic := by rintro _ ⟨_,_,rfl⟩; exact isPeriodicSet_copies _
  cone x := by
    obtain ⟨v,hv⟩ := h.zoomed x
    obtain ⟨r,hr,hw⟩ := Metric.eventually_nhds_iff.mp hv
    obtain ⟨c,hc,hcr⟩ := exists_between hr
    refine ⟨min r (c*r), by positivity, c • v, ?_⟩
    intro D hD y hy hd t ht z hz
    have hp := mul_pos ht.1 hc
    rw [Metric.mem_ball, smul_smul] at hz
    let w := (t*c)⁻¹ • (z - (y + (t*c) • v)) + v
    have near : dist w v < r := by
      rw [dist_add_self_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_lt_iff₀ hp, ← dist_eq_norm, mul_assoc]
      exact hz.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.1.le)
    have d : dist ((y,w),t*c) ((x,v),0) < r := by
      simp only [Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_of_nonneg hp.le]
      exact ⟨⟨(by rw [dist_comm]; exact hd.trans_le (min_le_left ..)),near⟩,
        (mul_le_of_le_one_left hc.le ht.2).trans_lt hcr⟩
    have he : y + (t*c) • w = z := by
      rw [smul_add, smul_inv_smul₀ hp.ne']
      abel
    rw [← he]; exact hw d D hD hy hp

end Margin

lemma mask_max {g : V 3 → ℝ} (hm : Box.Mask σ m) (hg : Box.Mask σ g) :
    Box.Mask σ (fun y => max (m y) (g y)) where
  size y := by
    rw [abs_le]
    exact ⟨(abs_le.mp (hm.size y)).1.trans (le_max_left ..),
      max_le (abs_le.mp (hm.size y)).2 (abs_le.mp (hg.size y)).2⟩
  lip := by
    let c : NNReal := ⟨σ,hm.nonneg⟩
    have hl := (LipschitzWith.of_dist_le_mul (K := c) hm.lip).max
      (LipschitzWith.of_dist_le_mul (K := c) hg.lip)
    rw [max_self] at hl
    exact hl.dist_le_mul

lemma ink_inter {D E} : D ∈ inks B σ → E ∈ inks B σ → D ∩ E ∈ inks B σ := by
  rintro ⟨m,hm,rfl⟩ ⟨g,hg,rfl⟩
  refine ⟨_,mask_max hm hg,Set.ext fun y => ?_⟩
  simp only [mem_inter_iff, mem_ink, Box.mask, mem_ofPred, max_le_iff]
  exact ⟨fun ⟨⟨a,b⟩,_,d⟩ => ⟨a,fun h => ⟨b h,d h⟩⟩,
    fun ⟨a,b⟩ => ⟨⟨a,fun h => (b h).1⟩,a,fun h => (b h).2⟩⟩

namespace Margin

lemma black (h : Margin B σ) : Box.Mask σ 0 where
  size _ := by simpa using h.pos.le
  lip _ _ := by simpa using mul_nonneg h.pos.le dist_nonneg

lemma bottom (h : Margin B σ) (hx : x ∈ base B) :
    x ∈ ink B m ↔ m x ≤ B.A x := by
  rw [local_ink hx.1]
  exact h.mask_bottom (h.bottom_iff.mpr hx)

lemma inside (h : Margin B σ) (hm : Box.Mask σ m)
    (hx : x ∈ base B) (ha : m x < B.A x) :
    x ∈ interior (ink B m) := by
  have hpos : 0 < rho x :=
    lt_trans (by linarith [h.pos]) (h.advance hm ⟨hx.1,fun _ => ha.le⟩)
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [
    (hm.continuous.tendsto x).eventually_lt
      (graph h.toLayout hx).1.continuousAt.tendsto ha,
    tendsto_const_nhds.eventually_lt (continuous_rho.tendsto x) hpos]
    with y hy hy' using (local_ink hy'.le).mpr ⟨hy'.le,fun _ => hy.le⟩

lemma deep_inside (h : Margin B σ) (hm : Box.Mask σ m)
    (hz : B.Z ≤ rho x) : x ∈ interior (ink B m) :=
  mem_interior_iff_mem_nhds.mpr ((h.full hz).mono fun _ hy => subset_copies _ (hy _ hm))

lemma repairable (h : Margin B σ) (hx : x ∈ base B) (ha : B.A x ≤ 0)
    {r : ℝ} (hr : 0 < r) :
    x ∈ interior (front (ink B 0) r) := by
  have hz := hx.2.lt_of_ne fun he => (h.top_pos he).not_ge ha
  obtain ⟨y,hy,hyd,hyr,hyn⟩ := ((Box.frequently_lt (graph h.toLayout hx).2).and_eventually
    (((Metric.isOpen_ball).eventually_mem (Metric.mem_ball_self hr (x := x))).and
      (((continuous_rho.tendsto x).eventually_lt tendsto_const_nhds hz).and
        ((continuous_norm.tendsto x).eventually_lt tendsto_const_nhds (half_norm hx.1))))).exists
  have hy' : y ∉ ink B 0 := by
    rw [mem_ink, reduce_eq hyn]
    exact fun hh => (hy.trans_le ha).not_ge (hh.2 hyr.le)
  have hxy : dist y x < r := hyd
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [((continuous_const.dist continuous_id').tendsto x).eventually_lt
    tendsto_const_nhds hxy] with z hz hn using hy' (hn hz)

lemma booth (h : Margin B σ) {U} (hu : U ∈ 𝓝 x) :
    ∃ m, Box.Mask σ m ∧ 0 < m x ∧ ∀ y ∉ U, m y < 0 := by
  obtain ⟨R,hR,hU⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hR zero_lt_one)
  let f y := min (dist y x) 1
  have lip : LipschitzWith 1 f := by
    have hd : LipschitzWith 1 (fun y => dist y x) :=
      .of_dist_le_mul fun y z => by simpa [Real.dist_eq] using abs_dist_sub_le y z x
    have hc : LipschitzWith 1 (fun _ : V 3 => (1 : ℝ)) :=
      .of_dist_le_mul fun _ _ => by simp
    simpa using hd.min hc
  refine ⟨fun y => σ * (r - f y), ⟨?_,?_⟩,?_,?_⟩
  · intro y
    have h1 : 0 ≤ f y := le_min dist_nonneg zero_le_one
    have h2 : f y ≤ 1 := min_le_right ..
    rw [abs_mul, abs_of_pos h.pos]
    exact mul_le_of_le_one_right h.pos.le
      (abs_le.mpr ⟨by linarith,by linarith [(lt_min_iff.mp hr').2]⟩)
  · intro y z
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos h.pos,
      sub_sub_sub_cancel_left, ← Real.dist_eq, dist_comm (f z)]
    exact mul_le_mul_of_nonneg_left (by simpa using lip.dist_le_mul y z) h.pos.le
  · apply mul_pos h.pos; simpa [f]
  · intro y hy
    have hd : R ≤ dist y x := le_of_not_gt fun h => hy (hU h)
    exact mul_neg_of_pos_of_neg h.pos (sub_neg.mpr (hr'.trans_le (min_le_min hd le_rfl)))

end Margin

variable {L : Lens} {v : Pair}

/-- Background data is locally smooth except possibly over the non-clear
part of the bottom; also allow a buffer beyond the bottom at the deep end. -/
def Tidy (L : Lens) (v : Pair) :=
  ∀ x, ¬ SmoothNear v x → x ∈ copies
    {y | 0 ≤ rho y ∧ (y ∈ base L.B → tx 0 y ∉ L.clear)}

abbrev console (L : Lens) (σ : ℝ) (v : Pair) :=
  Bench (ink L.B 0) (inks L.B σ) v

variable (C : console L σ v)

/-- Opening on the bottom: repaired to target source with desired regularity. -/
def hatch : Set (V 3) :=
  interior (front (ink L.B 0) C.width) ∩ C.clear L.mode.smooth

def view (L : Lens) := {p | L.mode.smooth → p ∈ L.clear}

lemma open_view (hl : L.Focus) : IsOpen (view L) := by
  by_cases s : L.mode.smooth
  · simpa [view, s] using hl.isOpen
  · simp [view, s]

def window : Set (V 4) :=
  view L ∩ ({p | p 0 ≠ 0} ∪ sp ⁻¹' hatch C)

lemma vent_bottom (hx : tx 0 x ∈ window C) : x ∈ hatch C := by
  simpa [sp_tx] using hx.2

lemma passage (hl : L.Focus) (h : Margin L.B σ) (ht : Tidy L v)
    (hx : x ∈ base L.B) (ha : L.B.A x ≤ 0) (hc : tx 0 x ∈ view L) :
    x ∈ hatch C := by
  obtain ⟨m,hm,hpos,hneg⟩ := h.booth
    (((open_view hl).preimage (continuous_const.tx continuous_id')).mem_nhds hc)
  refine ⟨h.repairable hx ha C.pos, ink L.B m,
    ⟨mem_inks _ hm,?_⟩, fun hw => (ha.trans_lt hpos).not_ge ((h.bottom hx).mp hw)⟩
  rw [closure_compl]
  intro s y hy
  by_contra hn
  apply hy
  obtain ⟨n,h0,hc⟩ := ht y hn
  refine ((isPeriodicSet_copies _).interior y n).mp ?_
  rcases le_or_gt L.B.Z (rho (y + latt n)) with hz | hz
  · exact h.deep_inside hm hz
  have hb : y + latt n ∈ base L.B := ⟨h0,hz.le⟩
  have hp : 0 ≤ L.B.A (y + latt n) := le_of_not_gt fun hn => hc hb
    (hl.pre _ (h.bottom_iff.mpr hb) (by rwa [Box.gap_tx, zero_add]))
  exact h.inside hm hb ((hneg _ (fun g => hc hb (g s))).trans_le hp)

lemma window_vent (hl : L.Focus) (h : Margin L.B σ) (ht : Tidy L v) :
    L.Vent (window C) where
  isOpen := (open_view hl).inter ((isOpen_ne_fun (continuous_apply _) continuous_const).union
    ((isOpen_interior.inter (C.open_clear _)).preimage continuous_sp))
  subset s _ hp := hp.1 s
  mem p hp hg hc := by
    refine ⟨hc,?_⟩
    by_cases he : p 0 ≠ 0
    · exact .inl he
    right
    have hz : tx 0 (sp p) = p := by rw [← not_not.mp he, tx_sp]
    apply passage C hl h ht
    · exact h.bottom_iff.mp (by rwa [hz])
    · rwa [Box.gap, not_not.mp he, zero_add] at hg
    · rwa [hz]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation
