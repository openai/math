module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.MovingGeometryEstimates
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.SoftInterpolationAndIntegration
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.AlgebraOfSoftBall
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra

/-!
# Velocity prices

* Ambient prices given a clearance-based `SpaceCost`.
* The nominal velocity construction as a function of position:
  its residual and two-point Taylor law, including shift of
  the vortex distribution, not only the lookup shift.
* Prices for the loads, and motion defect for the nonlinear solve.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.RN
open VX Set Hall Zone Finish Chamber
open scoped FastNormed FastVector FastPacket ContDiff

/-! ## Clearance from values alone

Cost estimate on labels for a velocity field evaluated along the
approximate motion. First we handle the **rough term**.

* It has only a fixed number of derivatives with bounds.
* On a moving core (clearance region) it is extremely small
  through values.
* We interpolate, then glue on balls of radius $1/V$. After
  substitution along a nearby configuration the rough term,
  cut out on a core collar, is tiny even in the strong scaled norm.
  This is how we can afford it in the enhanced (soft ball) norm.
* We use this for the field and also its derivative, integrating
  to price dependence on the motion.
-/

section
open Filter
open scoped Topology

export FieldOps (atPositions)

variable [Hall]

lemma core_window {x} (hx : x ∈ c.C 1000) : c.e x ∈ window :=
  window_iff.mpr (chart.inside_of_lt hx (by norm_num))

lemma window_work {x} (hx : x ∈ window) : x ∈ c.work :=
  mem_closedBall_zero_iff.mpr ((window_iff.mp hx).le.trans
    (mul_le_mul_of_nonneg_right (by norm_num) wall_pos.le))

lemma Y_clamped (t) : Y (clip sched.a sched.b t) = Y t := by
  rw [← model.a, ← model.b]
  unfold Y
  rw [StaffView.Y₀, model.woven.panel.frozen]

/-- Remainder term under `SpaceCost`, clamped to the schedule. -/
structure Rough (h : Wind) (A : ℝ) : Prop where
  low : p.V⁻¹ ≤ A
  high : A ≤ p.big 930
  good : Good h
  jet (t) : JetBoundOn 500 1 1 (h t) (perimeter c f 1 t) A
  clear (t x) : x ∈ zone c f 1 t → ‖h t x‖ ≤ (p.x 10)⁻¹

variable {A : ℝ} {h : Wind}

/-- Neighborhood granted clearance, with a buffer for interpolation. -/
private def neighborhood (t : ℝ) (y : R3) :=
  Metric.closedBall (Y t (c.e y)) (p.a 287)⁻¹

private lemma Rough.inner (hh : Rough h A) (t) {y} (hy : y ∈ c.C 1000) :
    JetBoundOn 420 1 p.V⁻¹ (h t) (neighborhood t y) (p.x 9)⁻¹ := by
  intro x hx
  have hd {z} (hz : z ∈ Metric.closedBall x p.V⁻¹) :
      ‖z - Y t (c.e y)‖ ≤ 1 / p.a 286 := by
    rw [← dist_eq_norm]
    exact (dist_triangle z x _).trans (by
      spend [Metric.mem_closedBall.mp hx, Metric.mem_closedBall.mp hz])
  have hlo (z) (hz : z ∈ Metric.closedBall x p.V⁻¹) : ‖h t z‖ ≤ (p.x 10)⁻¹ :=
    hh.clear t z ⟨_, mem_image_of_mem _ hy, hd hz⟩
  have sub : Metric.closedBall x p.V⁻¹ ⊆ perimeter c f 1 t :=
    fun _ hz => ⟨_, window_work (core_window hy), hd hz⟩
  exact ((((hh.jet t).shrink (by spend [])).subset sub).interp (by spend [])
    hlo (θ := 0.9) (by norm_num) (by norm_num) (by norm_num)).weaken
      (by spend [interpCost_pos 1, interpCost_pow p (by decide : 500 ≤ 1000), hh.low, hh.high])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Budget achieved by rough term and derivative. -/
private structure Clears (g : Film E) (A : ℝ) : Prop where
  low : p.V⁻¹ ≤ A
  good : Good g
  jet (t) : JetBoundOn 400 1 1 (g t) (perimeter c f 1 t) (p.S * A)
  inner (t) {y} : y ∈ c.C 1000 → JetBoundOn 400 1 p.V⁻¹ (g t) (neighborhood t y) (p.x 8)⁻¹

private lemma Rough.clears (hh : Rough h A) : Clears h A :=
  ⟨hh.low, hh.good, fun t => ((hh.jet t).order (by decide)).weaken (by spend [hh.low]),
    fun t _ hy => ((hh.inner t hy).order (by decide)).weaken (by spend [])⟩

private lemma Rough.clears_dx (hh : Rough h A) : Clears (dx h) A :=
  ⟨hh.low, hh.good.dx,
   fun t => (((hh.jet t).order (by decide)).fderiv (by norm_num)).weaken
     (by rw [max_self]; spend [hh.low]),
   fun t _ hy => (((hh.inner t hy).order (by decide)).fderiv (by spend [])).weaken
     (by rw [max_self]; spend [])⟩

/-! ## Configuration extension

Given a configuration close to Y in plus costs, extend it
from the aperture to have a strong derivative globally.
-/

variable {k : ℕ} {s : Pass} {X : Wind}

private structure Query (k : ℕ) (Z : Wind) : Prop where
  cap : k ≤ 379
  good : Good Z
  room (t) : ∀ x ∈ range (Z t), Metric.ball x p.V⁻¹ ⊆ perimeter c f 1 t
  strong : Strong p k (dx Z) (p.a 880)
  close (t) {y} : y ∈ c.C 1000 → dist (Z t (c.e y)) (Y t (c.e y)) ≤ (p.a 980)⁻¹

/-- Smooth squeeze into the workspace, fixing the aperture. -/
private def squeeze : Wind := c.wall.lens • fun _ => id

private lemma squeeze_into (t x) : squeeze t x ∈ c.work := by
  apply mem_closedBall_zero_iff.mpr
  change ‖c.wall.lens t x • x‖ ≤ _
  by_cases h : c.wall.lens t x = 0
  · rw [h, zero_smul, norm_zero]
    have : 0 < c.radius := wall_pos
    positivity
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (lens_norm t x)).trans
    (mem_closedBall_zero_iff.mp (lens_work h))

private lemma squeeze_jet (t) :
    JetBoundOn 400 1 1 (squeeze t) univ (p.S ^ 4) := by
  have hl : JetBoundOn 400 1 1 (c.wall.lens t) univ p.S :=
    (((Wall.shutter_holder chart.radius.1 (by norm_num) (by norm_num) (by decide)
      t).jetOn.scale (by norm_num : (1 : ℝ) ≤ 10 ^ 10)).shrink (by norm_num)).weaken
      (by spend [])
  have hi : JetBoundOn 400 1 1 id c.work (p.S ^ 2) := fun x hx =>
    JetBoundAt.id.weaken (by
      rw [max_eq_right zero_le_one]
      spend [mem_closedBall_zero_iff.mp hx, chart.radius.2])
  have h : JetBoundOn 400 1 1 (squeeze t) c.work (p.S ^ 4) :=
    ((hl.subset (subset_univ _)).smul hi).weaken (by spend [])
  exact h.global (closure_minimal
    ((((Wall.lens_kept wall_pos).weaken wall_pos (show (1.74 : ℝ) ≤ 1.8 by norm_num)).smul
      (fun _ => @id R3)).support t) Metric.isClosed_closedBall) (by spend [])

private lemma extension_strong {g : R3 → E} {S T : Set R3}
    (h : JetBoundOn 400 1 1 g T A) (rim : ∀ x ∈ S, Metric.ball x p.V⁻¹ ⊆ T) :
    EOn p 380 g S (p.S * A) ∧ EOn p 380 (fderiv ℝ g) S (p.S * A) := by
  have hv : 0 < p.V⁻¹ := by spend []
  rw [show p.S * A = 2 * (p.S * A / 2) by ring]
  constructor
  all_goals
    apply HolderJetOn.glue (by norm_num) hv
    intro x hx
    have nn := h.nonneg ⟨x, rim x hx (Metric.mem_ball_self hv)⟩
    have hh := ((h.subset (rim x hx)).holder (convex_ball ..) (α := 1 / 2)
      (by constructor <;> norm_num) zero_lt_one).subset (inter_subset_right (s := S))
  · exact ((hh.order (by decide)).shrink (by norm_num) (by spend [])).weaken
      (by spend [nn])
  · exact (((hh.fderiv zero_lt_one).order (by decide)).shrink (by norm_num) (by spend [])).weaken
      (by spend [nn])

private lemma extension (hx : Paid rich k s here (X - Y) (p.a 989)⁻¹) :
    ∃ Z, Same X Z ∧ Query k Z := by
  let y := atPositions Y squeeze
  have hg : Good y :=
    model.moves.good.comp ((c.wall.shutter_good ..).smul (.of_contDiff contDiff_id))
  have hz : Strong p 380 (dx y) (p.S * p.a 879.5) := by
    refine ⟨hg.dx, fun t => ?_⟩
    have hj : JetBoundOn 400 1 1 (y t) univ (p.a 879.5) :=
      (((model.woven.panel.jet t _).order (by decide)).comp_unit (squeeze_jet t)
        (fun x _ => squeeze_into t x)).weaken
          (by rw [max_eq_right (by spend [])]; spend [])
    exact (extension_strong hj (fun _ _ => subset_univ _)).2
  have hs : Same X (y + (X - Y)) := fun t x hw => by
    change _ = Y t (c.wall.lens t x • x) + (X t x - Y t x)
    rw [window_lens t hw, one_smul, add_sub_cancel]
  refine ⟨_, hs, hx.cap, hg.add hx.good, ?_, ?_, fun t i hi => ?_⟩
  · rintro t _ ⟨x, rfl⟩ u hu
    refine ⟨_, squeeze_into t x, ?_⟩
    have hd : dist ((y + (X - Y)) t x) (y t x) ≤ p.a 881 * (p.a 989)⁻¹ := by
      rw [dist_eq_norm, Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
      exact hx.val t x
    rw [← dist_eq_norm]
    exact (dist_triangle u _ (y t x)).trans ((add_le_add (Metric.mem_ball.mp hu).le hd).trans
      (by spend []))
  · rw [hg.dx_add hx.good]
    exact ((hz.order hx.rank).add hx.unscaled.strong).weaken (by spend [])
  rw [← hs t (core_window hi), dist_eq_norm]
  exact (hx.val t (c.e i)).trans (by spend [])

variable {Z : Wind}

/-- On a `1/V` ball meeting the collar the query falls inside
a clearance neighborhood. Uses proximity to Y at the point of
intersection and strong control of query derivative. -/
private lemma Query.near (hz : Query k Z) (t) {x y}
    (hy : y ∈ c.C 1000) (h : c.e y ∈ Metric.ball x p.V⁻¹) :
    MapsTo (Z t) (Metric.ball x p.V⁻¹) (neighborhood t y) := by
  intro u hu
  have him := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hz.good.diff t z) (fun z _ => hz.strong.norm_le t z)
    (mem_univ (c.e y)) (mem_univ u)
  simp only [← dist_eq_norm] at him
  apply Metric.mem_closedBall.mpr
  exact (dist_triangle _ (Z t (c.e y)) _).trans ((add_le_add him (hz.close t hy)).trans
    (by spend [dist_triangle u x (c.e y), Metric.mem_ball.mp hu,
      (dist_comm x _).trans_lt (Metric.mem_ball.mp h)]))

/-! ## Collar -/

/-- Core cutoff for the rough term. -/
private def collar (x : R3) : ℝ :=
  c.push (c.C.cut 300) x

omit [Hall] in
private lemma collar_level : (300 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩

private lemma margin : 300 + p.tick ≤ 1000 := p.tick_room (by norm_num)

private lemma collar_support : Function.support collar ⊆ c.e '' (c.C 1000) :=
  (chart.push_support _).trans (image_mono (chart.C.support collar_level margin))

private lemma collar_one (s : Pass) {x} (hx : x ∈ s.core c) :
    ∀ᶠ y in 𝓝 x, collar (c.e y) = 1 := by
  have hx' : x ∈ c.C 300 :=
    chart.C.mono ((sub_le_self _ s.ok.1).trans (by norm_num)) hx
  exact chart.e.continuous.continuousAt.eventually
    (chart.C.push_one chart.toChartOk collar_level (chart.C.mono margin) hx')

private lemma collar_strong : Strong p 380 (fun _ => collar) (p.a 881) :=
  ((chart.C.plus collar_level (chart.C.mono (p.tick_room (by norm_num)))
    chart jacobian Slot.ok_zero (by decide)).ball.strong chart Slot.ok_zero (by decide)).weaken
    (by spend [])

/-! ## Sampling a rough term -/

private lemma Query.composed (hz : Query k Z) {g : Film E} (hg : Clears g A) :
    ∀ t, Sharp p (k+1) (atPositions g Z t) (p.a 882 * A) ∧
      Sharp p k (atPositions (dx g) Z t) (p.a 881 * A) := by
  intro t
  obtain ⟨h, h'⟩ := extension_strong (hg.jet t) (hz.room t)
  have hk := Nat.succ_le_succ hz.cap
  have comp {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
      {u : R3 → L} (hu : EOn p 380 u (range (Z t)) (p.S * (p.S * A))) :
      Sharp p (k+1) (u ∘ Z t) (p.a 881 * A) :=
    (EOn.comp_chart (hu.order hk) (hz.good.smooth t) (hz.strong.sharp t)
      (hk.trans (by decide)) (fun x _ => mem_range_self x)).weaken (by spend [hg.low])
  exact ⟨(comp h).weaken (by spend [hg.low]), (comp h').order (Nat.le_succ _)⟩

variable [CompleteSpace E]

namespace Clears
variable {g : Film E}

private lemma strong (hg : Clears g A) (hz : Query k Z) :
    Strong p (k+1) (atPositions g Z) (p.a 882 * A) :=
  ⟨hg.good.comp hz.good, fun t => (hz.composed hg t).1⟩

open ContinuousLinearMap in
private lemma strong_dx (hg : Clears g A) (hz : Query k Z) :
    Strong p k (dx (atPositions g Z)) (p.a 882 * A) := by
  let C := compL ℝ R3 R3 E
  refine ⟨(hg.strong hz).good.dx, fun t => ?_⟩
  have e : dx (atPositions g Z) t = fun x => C (atPositions (dx g) Z t x) (dx Z t x) :=
    funext fun _ => fderiv_comp _ (hg.good.diff ..) (hz.good.diff ..)
  rw [e]
  exact ((hz.composed hg t).2.bilin_one C (norm_compL_le ..) (hz.strong.sharp t)).weaken
    (by spend [hg.low])

/-- Tiny cost on the collar. -/
private lemma tiny (hg : Clears g A) (hz : Query k Z) :
    Strong p (k+1) ((fun _ : ℝ => collar) • atPositions g Z) (2 * (p.x 7)⁻¹) := by
  have hk := Nat.succ_le_succ hz.cap
  refine ⟨collar_strong.good.smul (hg.strong hz).good, fun t => ?_⟩
  apply HolderJetOn.glue (by norm_num) (by spend [])
  intro x _
  rw [univ_inter]
  by_cases hb : ∃ u ∈ Metric.ball x p.V⁻¹, collar u ≠ 0
  · obtain ⟨u, hu, hc⟩ := hb
    obtain ⟨y, hy, rfl⟩ := collar_support hc
    have hs := (hg.inner t hy).holder (α := 1 / 2) (convex_closedBall ..)
      (by constructor <;> norm_num) (by spend [])
    have hm := EOn.comp_chart (hs.order (hk.trans (by decide))) (hz.good.smooth t)
      (hz.strong.sharp t) (hk.trans (by decide)) (hz.near t hy hu)
    exact ((((collar_strong.sharp t).order hk).subset (subset_univ _)).smul hm).weaken
      (by spend [])
  · refine (HolderJetOn.zero.weaken (by spend [])).congr (fun u hu => ?_)
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
    change collar v • (_ : E) = 0
    rw [not_not.mp (fun h => hb ⟨v, hv, h⟩), zero_smul]

private lemma plus (hg : Clears g A) (hz : Query k Z) (s : Pass) :
    PlusBall c k s (atPositions g Z) (p.a 883 * A) := by
  have hk := Nat.succ_le_succ hz.cap
  have hb : PlusBall c k s ((fun _ : ℝ => collar) • atPositions g Z) A :=
    ⟨.bad ((hg.tiny hz).weaken (by spend [s.ok.le_eps p, hg.low])),
      .bad ((hg.tiny hz).fderiv.weaken (by
        have : (k : ℝ) ≤ 379 := by exact_mod_cast hz.cap
        spend [Nat.cast_nonneg (α := ℝ) k, this, s.ok.le_eps p, hg.low]))⟩
  refine (hb.patch (hg.strong hz) (hg.strong_dx hz) chart s.ok
    (hk.trans (by decide)) ?_).weaken (by spend [hg.low])
  intro x hx
  filter_upwards [collar_one s hx] with y hy t
  change _ = collar (c.e y) • (_ : E)
  rw [hy, one_smul]

private lemma cost (hg : Clears g A)
    (hx : Paid rich k s here (X - Y) (p.a 989)⁻¹) :
    Paid rich k s free (atPositions g X) (p.a 883 * A) := by
  obtain ⟨_, e, hz⟩ := extension hx
  have h : Good X := sub_add_cancel X Y ▸ hx.good.add model.moves.good
  exact .localCost hx.cap (hg.good.comp h)
    (fun t _ hw => congrArg (g t) (e t hw))
    (hg.plus hz s)

end Clears

variable {D : ℝ}

lemma Rough.cost (hh : Rough h A)
    (hx : Paid rich k s here (X - Y) D) (hd : D ≤ (p.a 990)⁻¹) :
    Paid rich k s free (atPositions h X) (p.a 883 * A) :=
  hh.clears.cost (hx.weaken (by spend [hd]))

/-! ## Lipschitz estimate -/

variable {B : ℝ} {X' : Wind}

private lemma path_offset (hx : Paid rich k s here (X - Y) D)
    (hx' : Paid rich k s here (X' - Y) D) (hd : D ≤ (p.a 990)⁻¹)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    Paid rich k s here (r • (X - X') + X' - Y) (p.a 989)⁻¹ :=
  ((((hx.sub hx').const_smul r).add hx').congr
    (by rw [sub_sub_sub_cancel_right, add_sub_assoc])).weaken
      (by rw [abs_of_nonneg hr.1]; spend [hx.nonneg, hr.1, hr.2, hd])

/-- Integrate along the segment to estimate the rough term in
difference. The integrand is even paid with compact support,
thanks to contraction with `X-X'`. -/
lemma Rough.lip (hh : Rough h A)
    (hx : Paid rich k s here (X - Y) D) (hx' : Paid rich k s here (X' - Y) D)
    (hd : D ≤ (p.a 990)⁻¹) (hl : Paid rich k s here (X - X') B) :
    Paid rich k s free (atPositions h X - atPositions h X') (p.a 884 * A * B) := by
  have hg : Good X' := sub_add_cancel X' Y ▸ hx'.good.add model.moves.good
  have ftc (F : ℝ) := PlusBall.segment_sub chart s.ok hh.good hg hl.good
    (isCompact_closedBall ..) hl.wall.support
    (w := 1) (.of_contDiff contDiff_const)
    (g := 0) (.of_contDiff contDiff_const) (A := F) (k := k)
  simp only [one_smul, sub_zero] at ftc
  have fee := ftc _ fun _ hr => ((hh.clears_dx.cost (path_offset hx hx' hd hr)).clm hl).plus
  rw [show FieldOps.applyTo (E := R3) 0 (X - X') = 0 from rfl, sub_zero] at fee
  exact .ofPlus (fee.weaken (by spend [hl.nonneg, hh.low])) .noClaim hx.cap

end

variable [Hall]
variable {k : ℕ} {s s' : Pass} {X X' : Wind} {A B D : ℝ}

/-! ## Sky prices -/

abbrev sky := run sched sched.H

lemma sky_ambient : Ambient p sky (p.a 510) :=
  ⟨model.good_sky, fun _ => (model.jet _ (clip_mem model.ab _) _).shrink (by spend [])⟩

variable {g : Wind}

lemma Spot.ambient (h : Spot k s X D) (hg : Ambient p g A) (gap : Gap s s') :
    Paid rich k s' free (atPositions g X) (p.a 885 * A) :=
  .localCost h.cap (hg.good.comp h.moves.good) .lens
    ((gap.response h.offset.rank).ambient h.displacement hg)

lemma Spot.ambient_lip (h : Spot k s X D) (h' : Spot k s X' D) (hg : Ambient p g A)
    (hl : Paid rich k s here (X - X') B) (gap : Gap s s') :
    Paid rich k s' free (atPositions g X - atPositions g X') (p.a 885 * A * B) :=
  .localCost h.cap ((hg.good.comp h.moves.good).sub (hg.good.comp h'.moves.good)) .lens
    ((gap.response h.offset.rank).ambient_lip h.displacement h'.displacement hl.plus hg)

/-- Regular ambient input with `SpaceCost` in acceptable range;
sum of a term for the Z-kernel ambient estimate and a rough term. -/
structure Sky (g : Wind) (A : ℝ) : Prop where
  low : p.V⁻¹ ≤ A
  high : A ≤ p.big 930
  regular : CxRPer ∞ sched.L g sched.I
  paid : ∃ k, SpaceCost sched c f k g A

private lemma Sky.split (hg : Sky g A) :
    ∃ u, Ambient p u A ∧ Rough (run sched g - u) A := by
  obtain ⟨_, u, hu, h⟩ := hg.paid
  have hr := hg.regular.sub hu model.pos
  have clamp (R t) : buffer p f R 1 t = buffer p f R 1 (clip sched.a sched.b t) := by
    unfold buffer
    rw [show f.Y₀ (clip sched.a sched.b t) = _ from Y_clamped t]
  refine ⟨run sched u,
    ⟨good_run model.ab (hu.cxROn model.pos),
      fun _ => (h.gevrey _ (clip_mem model.ab _) _).shrink (by spend [])⟩,
    hg.low, hg.high, good_run model.ab (hr.cxROn model.pos),
    fun t => ?_, fun t x => ?_⟩
  · rw [perimeter, clamp]
    exact h.rough _ (clip_mem model.ab t)
  · rw [zone, clamp]
    exact h.tiny _ (clip_mem model.ab t) x

lemma Spot.sky (h : Spot k s X D) (hg : Sky g A) (gap : Gap s s') :
    Paid rich k s' free (atPositions (run sched g) X) (p.a 886 * A) := by
  obtain ⟨_, hu, hr⟩ := hg.split
  have hb := (hr.cost h.offset h.small).slot gap.le
  exact ((hb.add (h.ambient hu gap)).congr
    (sub_add_cancel ..).symm).weaken (by spend [hg.low])

lemma Spot.sky_lip (h : Spot k s X D) (h' : Spot k s X' D) (hg : Sky g A)
    (hl : Paid rich k s here (X - X') B) (gap : Gap s s') :
    Paid rich k s' free
      (atPositions (run sched g) X - atPositions (run sched g) X') (p.a 886 * A * B) := by
  obtain ⟨u, hu, hr⟩ := hg.split
  have hb := (hr.lip h.offset h'.offset h.small hl).slot gap.le
  refine ((hb.add (h.ambient_lip h' hu hl gap)).congr ?_).weaken (by spend [hg.low, hl.nonneg])
  change _ = (atPositions (run sched g) X - atPositions u X) -
    (atPositions (run sched g) X' - atPositions u X') + _
  rw [sub_sub_sub_comm, sub_add_cancel]

/-! ## Nominal velocity -/

/-- Reference velocity at a configuration not necessarily reference. -/
def reference (X : Wind) := atPositions sky X + vortexX X η₀

lemma good_reference (h : Moves X) : Good (reference X) :=
  (model.good_sky.comp h.good).add (model.launch_light.drift h).good

/-- Velocity minus reference trajectory derivative. -/
def slip : Wind := reference Y - Ydot

lemma good_slip : Good slip := (good_reference model.moves).sub model.good_t

lemma slip_work (t) {x} (hx : x ∈ c.work) :
    ‖slip t x‖ ≤ (p.big 5000)⁻¹ := by
  have hd : Ydot (clip sched.a sched.b t) = Ydot t := by
    rw [← model.a, ← model.b]
    unfold Ydot
    rw [StaffView.Yt₀, model.woven.panel.frozen_t]
  have h := stage.residual (clip_mem model.ab t) hx
  change ‖_ + _ - Ydot (clip sched.a sched.b t) x‖ ≤ _ at h
  rw [hd, show f.Y₀ (clip sched.a sched.b t) = _ from Y_clamped t] at h
  exact h

lemma slip_cost : Paid plain 379 (mark 2) free slip (p.big 4999)⁻¹ := by
  refine residual_interp good_slip .lens ?_ (fun t x => ?_)
  · have hr := gap_zero.response (by decide : 379 ≤ 380)
    have hy := (Spot.center 0).displacement
    have hv := hr.velocity hy (launch 0).ball (launch 0).wall
    rw [slip, reference, smul_sub, smul_add]
    exact (((hr.ambient hy sky_ambient).scaled.add hv.scaled).sub
      (stage.texture.speed.slot chart (mark 1).zero_le)).weaken (by spend [])
  change ‖c.wall.lens t x • slip t x‖ ≤ _
  by_cases hl : c.wall.lens t x = 0
  · rw [hl, zero_smul, norm_zero]
    spend []
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (lens_norm t x)).trans
    (slip_work t (lens_work hl))

/-! ## Two-point Taylor estimate for the reference velocity -/

/-- Variation of ambient and vortex terms in `reference`
at nominal positions, on physical displacement Z. -/
private def response (Z : Wind) : Wind :=
  atPositions (dx sky) Y ⊡ Z + fun t => vortexVariation (Y t) (η₀ t) (Z t)

private lemma placed_pulse (z : Wind) (t) :
    (fun x => cross ((F ⊡ z) t x) (carry (Y t) (η₀ t) (Y t x))) =
      placed (Y t) (pulse z t) := by
  funext x
  have h := (model.moves.det_pos t x).ne'
  change cross (fderiv ℝ (Y t) x (z t x)) _ = _
  rw [model.moves.carry_apply, ← crossCLM_apply, map_smul, crossCLM_apply, ← cof_cross,
    cof, adjug_eq_inverse h, transp_smul, smul_apply,
    inv_smul_smul₀ h]
  rfl

lemma left_image (z) : invT F ⊡ F ⊡ z = z := by
  funext t x
  change ((F t x).inverse * F t x) _ = _
  rw [mat_inverse_mul (model.moves.det_pos t x).ne']
  rfl

lemma right_image (z) : F ⊡ invT F ⊡ z = z := by
  funext t x
  change (F t x * (F t x).inverse) _ = _
  rw [mat_mul_inverse (model.moves.det_pos t x).ne']
  rfl

variable {z : Wind}

private lemma image_ambient :
    atPositions (dx sky) Y ⊡ F ⊡ z = dx (atPositions sky Y) ⊡ z := by
  funext t x
  unfold act dx atPositions
  rw [fderiv_comp _ (model.good_sky.diff ..)
    (model.moves.good.diff ..)]
  rfl

/-- The variation on `F ⊡ z` groups as: full derivative of
nominal velocity on z (query shift), plus projection from
`pulse z` (source shift). -/
private lemma response_eq (hz : Good z) :
    response (F ⊡ z) = dx (reference Y) ⊡ z + press Y (pulse z) := by
  have ha : Good (atPositions sky Y) := model.good_sky.comp model.moves.good
  have hb := (model.launch_light.drift model.moves).good
  rw [response, image_ambient, reference, ha.dx_add hb,
    press_eq model.moves (pulse_light hz).good]
  have hv (t x) :
      (fderiv ℝ (Y t) x).inverse ((F ⊡ z) t x) = z t x :=
    congrFun (congrFun (left_image z) t) x
  funext t x
  rw [Pi.add_apply, Pi.add_apply, vortexVariation, placed_pulse, hv, ← add_assoc]
  rfl

private lemma velocity_taylor (h : Spot k s X D) (h' : Spot k s X' D)
    (hz : Paid rich k s here z B) (he : X - X' = F ⊡ z) (gap : Gap s s') :
    Paid rich k s' free
      (reference X - reference X' - (dx (reference Y) ⊡ z + press Y (pulse z)))
      (p.a 891 * D * B) := by
  have hr := gap.response hz.rank
  have hd := h.displacement
  have hd' := h'.displacement
  have hm := ((matrix s).order h.cap).act hz
  have hl := (hm.congr he).plus
  have ha := hr.ambient_taylor hd hd' hl sky_ambient
  have hv := hr.velocity_taylor hd hd' hl ((launch s).base.order h.cap).ball
    (launch s).wall (fun _ => model.woven.closed)
  refine .localCost h.cap (((good_reference h.moves).sub (good_reference h'.moves)).sub
    (((good_reference model.moves).dx.act hz.good).add
      (good_press model.moves (pulse_light hz.good)))) .lens ?_
  rw [← response_eq hz.good, ← he, response]
  refine ((ha.add hv chart).congr (fun t x => ?_)).weaken (by spend [h.nonneg, hz.nonneg])
  have alg (a b c d e f : R3) (r : ℝ) :
      r • (a + b - (c + d) - (e + f)) = r • (a - c - e) + r • (b - d - f) := by
    rw [← smul_add]
    congr 1
    abel
  exact alg ..

/-- The reference velocity minus the linear position effects,
in difference. We use Ydot in place of the reference velocity
itself when acting on `z`. -/
lemma reference_cost (h : Spot k s X D) (h' : Spot k s X' D)
    (hz : Paid rich k s here z B) (he : X - X' = F ⊡ z)
    (hk : k ≤ 377) (hs : mark 2 ≤ s') (gap : Gap s s') :
    Paid rich k s' free
      (reference X - reference X' - (dx Ydot ⊡ z + press Y (pulse z)))
      (p.a 892 * (D + p.V⁻¹) * B) := by
  have ht := velocity_taylor h h' hz he gap
  have hr := ((slip_cost.slot hs).dx.raise.order hk).act (hz.slot gap.le)
  rw [slip, (good_reference model.moves).dx_sub model.good_t, sub_act] at hr
  exact ((ht.add hr.localize).congr (by abel)).weaken (by spend [h.nonneg, hz.nonneg])

/-! ## Load prices -/

abbrev ν : Scalar := fun _ _ => p.ν

private lemma flat_cost {u : Scalar} (hu : Good u) (he : u = fun t _ => u t 0)
    (hb : ∀ t, |u t 0| ≤ A) (s : Pass) : Paid rich 379 s free u (p.a 881 * A) :=
  (Paid.param s (fun t _ => (hu.rc 0 t).mono inter_subset_right) hb).congr he

lemma nu_cost (s : Pass) : Paid rich 379 s free ν (p.a 881 * p.ν) :=
  flat_cost (.const _) rfl (fun _ => (abs_of_pos p.ν_pos).le) s

lemma speed_cost {a} (ha : Mellow sched a) (hb : ∀ t ∈ sched.I, |a.σ t| ≤ A) (s : Pass) :
    Paid rich 379 s free (speed sched a) (p.a 881 * A) :=
  flat_cost ha.σ rfl (fun _ => hb _ (clip_mem model.ab _)) s

lemma visc_cost {a} (ha : Mellow sched a) (hb : ∀ t ∈ sched.I, |a.ν t| ≤ A) (s : Pass) :
    Paid rich 379 s free (visc sched a) (p.a 881 * A) :=
  flat_cost ha.ν rfl (fun _ => hb _ (clip_mem model.ab _)) s

open Kit
variable [Kit]

abbrev σ := speed sched loads.A
abbrev μ := visc sched loads.A

lemma mellow : Mellow sched loads.A := model.mellow eligible.climate.toClean

lemma base_air : Sky (loads.A.H - sched.H) (W ^ 1000)⁻¹ :=
  ⟨by spend [], by spend [],
   eligible.climate.reg.ambient.sub model.ambient model.pos, _, eligible.climate.ambient⟩

lemma faster (s : Pass) : Paid rich 379 s free (σ - 1) (p.a 881 * (W ^ 1000)⁻¹) :=
  flat_cost (mellow.σ.sub (.const 1)) rfl
    (fun _ => eligible.climate.speed _ (clip_mem model.ab _)) s

lemma warmer (s : Pass) :
    Paid rich 379 s free (μ - ν) (p.a 881 * ((W ^ 1000)⁻¹ * p.ν)) := by
  refine flat_cost (mellow.ν.sub (.const _)) rfl (fun t => ?_) s
  let d := clip sched.a sched.b t
  have e : p.V ^ 2 * p.ν = 1 := by
    rw [CostBounds.ν, inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ p.V_pos.ne')
  change |loads.A.ν d - p.ν| ≤ _
  rw [show loads.A.ν d - p.ν = (loads.A.ν d * p.V ^ 2 - 1) * p.ν by
    rw [sub_mul, mul_assoc, e, mul_one, one_mul], abs_mul, abs_of_pos p.ν_pos]
  exact mul_le_mul_of_nonneg_right (eligible.climate.visc d (clip_mem model.ab _)) p.ν_pos.le

lemma speed_price (s : Pass) : Paid rich 379 s free σ (p.a 882) :=
  (((faster s).add (Paid.one s)).congr (sub_add_cancel ..).symm).weaken (by spend [])

lemma visc_price (s : Pass) : Paid rich 379 s free μ (p.a 882 * p.ν) :=
  (((warmer s).add (nu_cost s)).congr (sub_add_cancel ..).symm).weaken (by spend [])

/-! ## Motion defect

Right hand side in the label displacement equation, minus the
linear part (`kick`).
-/

/-- Nonlinear displacement defect. -/
def turn (X η z : Wind) : Wind :=
  taper • (invT F ⊡ (velocity sched X η loads.A - Ydot - dx Ydot ⊡ z)) - kick z

/-- Difference of velocity laws at perturbed position:
loads and vorticity income vs nominal velocity on that position. -/
private def extra (X Δη : Wind) :=
  (atPositions (run sched (loads.A.H - sched.H)) X +
      (σ - 1) • vortexX X η₀) +
    σ • vortexX X Δη

private lemma velocity_eq (hx : Moves X) {η} (hη : Light (η - η₀)) :
    velocity sched X η loads.A = reference X + extra X (η - η₀) := by
  have he : velocity sched X η loads.A = atPositions (run sched loads.A.H) X + σ • vortexX X η :=
    rfl
  have ha := vortexX_add hx hη model.launch_light
  rw [sub_add_cancel] at ha
  have hb : atPositions (run sched (loads.A.H - sched.H)) X =
      atPositions (run sched loads.A.H) X - atPositions sky X := rfl
  rw [he, ha, reference, extra, hb, sub_smul, one_smul, smul_add]
  abel

lemma turn_zero {η} (hη : Paid plain k s here (η - η₀) A) (gap : Gap s s')
    (hk : k ≤ 377) (hs : mark 2 ≤ s') :
    Paid rich k s' here (turn Y η 0) (p.a 891 * ((W ^ 1000)⁻¹ + A)) := by
  have cap := hk.trans (by decide : 377 ≤ 379)
  have hy := (Spot.center s).order cap
  have h₀ := ((launch s).base.order cap).widen
  have ha := hy.sky base_air gap
  have he := (ha.add (((faster s').order cap).smul (hy.velocity h₀ gap))).add
    (((speed_price s').order cap).smul (hy.velocity hη gap))
  have hr := (slip_cost.slot hs).raise.order (hk.trans (by decide))
  rw [turn, velocity_eq model.moves hη.light, kick_zero, act_zero, sub_zero, sub_zero,
    add_sub_right_comm]
  exact (((Paid.taper s').order cap).smul
    (((inverse s').order cap).act (hr.add he))).weaken (by spend [hη.nonneg])

private lemma extra_lip (h : Spot k s X D) (h' : Spot k s X' D)
    (hl : Paid rich k s here (X - X') B)
    {u u' C} (hu : Paid plain k s here u A) (hu' : Light u')
    (hv : Paid plain k s here (u - u') C) (gap : Gap s s') :
    Paid rich k s' free (extra X u - extra X' u')
      (p.a 891 * (((W ^ 1000)⁻¹ + A) * B + C)) := by
  have ha := h.sky_lip h' base_air hl gap
  have h₀ := ((launch s).base.order h.cap).widen
  have hb := ((faster s').order h.cap).smul (h.velocity_lip h' hl h₀ gap)
  have he := ((speed_price s').order h.cap).smul
    ((h.velocity_lip h' hl hu gap).add (h'.velocity hv gap))
  refine (((ha.add hb).add he).congr ?_).weaken (by spend [hu.nonneg, hv.nonneg, hl.nonneg])
  unfold extra
  rw [vortexX_sub h'.moves hu.light hu', sub_add_sub_cancel, smul_sub, smul_sub]
  abel

/-- Difference given consistent displacement. -/
lemma turn_lip (h : Spot k s X D) (h' : Spot k s X' D)
    {z z' η η' C}
    (hz : Good z) (hz' : Good z') (he : X - X' = F ⊡ (z - z'))
    (hv : Paid rich k s here (z - z') B)
    (hη : Paid plain k s here (η - η₀) A)
    (hη' : Paid plain k s here (η' - η₀) A)
    (hd : Paid plain k s here (η - η') C) (gap : Gap s s')
    (hk : k ≤ 377) (hs : mark 2 ≤ s') :
    Paid rich k s' here (turn X η z - turn X' η' z')
      (p.a 893 * ((((W ^ 1000)⁻¹ + D) + A) * B + C)) := by
  have hl := (((matrix s).order h.cap).act hv).congr he
  have ha := extra_lip h h' hl hη hη'.light (hd.congr (sub_sub_sub_cancel_right ..)) gap
  have hb := reference_cost h h' hv he hk hs gap
  refine ((((Paid.taper s').order h.cap).smul
    (((inverse s').order h.cap).act (hb.add ha))).congr ?_).weaken
      (by spend [hv.nonneg, hη.nonneg, hd.nonneg, h.nonneg])
  unfold turn kick
  rw [velocity_eq h.moves hη.light, velocity_eq h'.moves hη'.light,
    pulse_sub,
    press_sub model.moves (pulse_light hz) (pulse_light hz'), act_sub (F := dx Ydot)]
  rw [← smul_sub, ← smul_sub, ← smul_sub, ← act_sub, ← act_sub, ← act_sub]
  congr 2
  abel

end PressureFeedback.ChamberPackets.RN

end

end OAI.MathematicalPhysics.NavierStokes
