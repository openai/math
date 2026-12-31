module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Collar
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalExtractAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnBasic
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemLinear
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Rays
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace.Constraints
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Cuts

/-!
# Scri-corner extraction

From a smooth AP-gauge cap near infinity, obtain live trace data,
pointwise geared for reading angular radiation. The constraints identify
the trace even on unbounded connected intervals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Extraction hypotheses along an incoming ray
-/

section
open AP

lemma Collar.good [CurvatureAPI] [PhysicalAPI] {c : Cartan.Cap} {p : Pt}
    (hu : p.u ≠ 0) (hw : p.w ∈ Ico 0 2)
    (hs : ∀ w ∈ Icc 0 p.w, ∀ᶠ q in 𝓝[side] (Kerr.polar p.v w (n p.u)), Center 10 c q) :
    (chart c).Good p := by
  refine ⟨hu, hw.1, hw.2, ?_⟩
  intro w hi
  let a := BondiChart.atDepth p w
  have hcont := (cd_event (k := 0) (p := a) hu).continuousAt
  have hv : ∀ᶠ z in 𝓝[side] (event a), ∀ᶠ q in 𝓝[side] z, Center 10 c q :=
    eventually_eventually_nhdsWithin.mpr (hs w hi)
  filter_upwards [hcont.eventually (eventually_nhdsWithin_iff.mp hv),
    continuous_snd.continuousAt.eventually_ne (show a.u ≠ 0 from hu),
    continuous_fst.snd.continuousAt.eventually (gt_mem_nhds (show a.w < 2 from
      hi.2.trans_lt hw.2))] with z hz zu zw
  intro z0
  have he : event z ∈ side := show 0 ≤ Kerr.x (event z) from
    (x_event zu zw).symm ▸ z0
  exact center_good he (hz he)

end

namespace Board
open AP AP.Scri

section
variable [ExtractAPI]

def u (c : Cartan.Cap) := extract (Collar.chart c)
def signal (c : Cartan.Cap) : Beam := fun q => (u c (here q)).t 2
def bill (c : Cartan.Cap) (a : ℝ) (y : Q) :=
  unemit 1 level (signal c) (a, y) (u c (here (a, y)))

lemma equiv (c : Cartan.Cap) : IsEquiv (u c) := isEquiv_extract _
end

/-!
## Smooth extraction and gauge in a neighborhood of each corner
-/

structure Corner (c : Cartan.Cap) (q : Sky) : Prop where
  frame : q.2 ≠ 0
  hood : ∀ᶠ z in 𝓝[Collar.side] (event (here q)), Collar.Center 10 c z

/-- Corner extraction available on a time set. -/
def Shore (c : Cartan.Cap) (I : Set ℝ) : Prop :=
  ∀ ⦃q : Sky⦄, q.1 ∈ I → q.2 ≠ 0 → Corner c q

variable {c : Cartan.Cap} {q : Sky}

lemma near_depth {P : Pt → Prop} (hp : ∀ᶠ p in 𝓝 (here q), P p) :
    ∀ᶠ p : Pt in 𝓝 (here q), ∀ w ∈ uIcc 0 p.w, P (BondiChart.atDepth p w) := by
  have ht : Tendsto (fun y : Pt × ℝ => BondiChart.atDepth y.1 y.2)
      (𝓝 (here q, 0)) (𝓝 (here q)) :=
    ((continuous_fst.fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd).continuousAt
  obtain ⟨U, hU, V, hV, H⟩ := mem_nhds_prod_iff.mp (ht.eventually hp)
  obtain ⟨l, t, h0, hlt, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hV
  filter_upwards [hU, continuous_fst.snd.continuousAt.tendsto hlt] with p hp hi w hw
  exact @H (p, w) ⟨hp, hsub (uIcc_subset_Icc h0 hi hw)⟩

lemma near_regular (hq : q.2 ≠ 0) :
    ∀ᶠ p in 𝓝 (here q), p.u ≠ 0 ∧ p.w < 2 :=
  (continuousAt_snd.eventually_ne (show (here q).2 ≠ 0 from hq)).and
    (continuousAt_fst.snd.eventually (gt_mem_nhds zero_lt_two))

variable [PhysicalAPI]
namespace Corner
variable (h : Corner c q)
include h

lemma scri : Kerr.x (event (here q)) = 0 :=
  x_event h.frame zero_lt_two

lemma center : Collar.Center 10 c (event (here q)) :=
  h.hood.self_of_nhdsWithin h.scri.ge

lemma continuous : ContinuousAt event (here q) :=
  (cd_event (k := 0) h.frame).continuousAt

lemma near : ∀ᶠ p in 𝓝 (here q), 0 ≤ p.w →
    ∀ᶠ z in 𝓝[Collar.side] (event p), Collar.Center 10 c z := by
  filter_upwards [near_regular h.frame,
    h.continuous.eventually (eventually_nhdsWithin_iff.mp
      (eventually_eventually_nhdsWithin.mpr h.hood))] with p hp hnear hw
  exact hnear (show 0 ≤ Kerr.x (event p) from hw.trans (x_event hp.1 hp.2).ge)

lemma neighborhood : ∀ᶠ y in 𝓝 q, Corner c y := by
  filter_upwards [continuousAt_snd.eventually_ne h.frame,
    (contDiff_here (k := 0)).continuous.continuousAt.eventually h.near] with y hy ht
  exact ⟨hy, ht le_rfl⟩

lemma smooth [ExtractAPI] : ∀ᶠ p in 𝓝 (here q), ContDiffAt ℝ ∞ (u c) p := by
  have hd : ContinuousAt (fun z => (c.g z).det) (event (here q)) :=
    continuous_id.matrix_det.continuousAt.comp h.center.metric.contDiffAt.continuousAt
  have hfull := h.continuous.eventually
    ((hd.eventually_ne h.center.metric.det_ne).and (h.center.smooth h.scri))
  filter_upwards [near_regular h.frame, near_depth hfull] with p hp hc
  exact cd_extract le_rfl hp.1 hp.2 (fun _ hw => (hc _ hw).1)
    (fun _ hw => (hc _ hw).2.fst.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun _ hw => (hc _ hw).2.snd.snd)

variable [CurvatureAPI]

lemma near_good : ∀ᶠ p in 𝓝 (here q), 0 ≤ p.w → (Collar.chart c).Good p := by
  filter_upwards [near_regular h.frame, near_depth h.near] with p hp hc hw
  exact Collar.good hp.1 ⟨hw, hp.2⟩ fun w hz => hc w (Icc_subset_uIcc hz) hz.1

lemma good : (Collar.chart c).Good (here q) := h.near_good.self_of_nhds le_rfl

variable [ExtractAPI]

lemma rep : (Collar.chart c).Represents (u c) (here q) := represents_extract h.good

lemma gear : Gear level c.g (u c) q := by
  refine ⟨h.frame, h.center.metric.of_le (by decide), equiv c,
    h.rep.cd.differentiableAt (by decide), ?_, ?_, ?_⟩
  · rw [funext lapse_level]
    exact h.rep.full
  · rw [funext lapse_level]
    exact h.near_good.mono fun _ hp hw => (represents_extract (hp hw)).metric
  · exact h.neighborhood.mono fun _ hy => ⟨hy.rep.z rfl, hy.rep.k rfl⟩

lemma equations : AP.ScriAt 1 (lapse level) (u c) (here q) := by
  have hf := h.gear.full
  refine ⟨hf.good, fun i j _ _ => hf.curv i j, hf.b, ?_⟩
  change (u c (here q)).z 0 0 = _
  rw [h.rep.z rfl]
  rfl

lemma trace_unique {d} (hd : Corner d q)
    (eq : c.g =ᶠ[𝓝[Collar.side] (event (here q))] d.g) :
    ∀ᶠ r in 𝓝 q, u c (here r) = u d (here r) := by
  have near : ∀ᶠ p in 𝓝 (here q), 0 ≤ p.w → (Collar.chart d).Represents (u c) p := by
    filter_upwards [h.near_good, h.continuous.eventually (eventually_nhdsWithin_iff.mp eq),
      near_regular h.frame] with p hp hg reg hw
    have he := hg (show 0 ≤ Kerr.x (event p) from hw.trans (x_event reg.1 reg.2).ge)
    have hr := represents_extract (hp hw)
    exact ⟨hr.cd, hr.full, hr.metric.trans he, hr.z, hr.k⟩
  filter_upwards [hd.neighborhood,
    (contDiff_here (k := 0)).continuous.continuousAt.eventually near.eventually_nhds]
    with r hr hn
  refine extract_unique hr.good (equiv c) ?_
  intro w hw
  obtain rfl : w = 0 := le_antisymm hw.2 hw.1
  exact hn

lemma anchor [ReadAPI] {B : Bridge} (hb : B.Good) {σ : News} (hs : σ.Smooth)
    (mark : ∀ p ∈ NP.cyl, B.mark straight p 0 = q.1 →
      News.Insignia c.g B.scale (B.mark straight) σ p) :
    signal c q = B.aimed σ straight q :=
  let sw := sweep_straight
  have hp := hb.cyl_cast straight h.frame
  (ReadAPI.insignia_iff sw hb h.gear (hs.angular _ hp)).mp
    (mark _ hp (by rw [hb.mark_cast sw h.frame]; rfl))

end Corner

/-!
## Trace identification
-/

namespace Shore
open scoped AP.Reg
variable [ExtractAPI] {I : Set ℝ} (h : Shore c I) {a : ℝ}
include h

lemma live : Live level (signal c) I where
  cdL _ := contDiffAt_const
  pos _ _ _ := by rw [tilt_level]; exact zero_lt_one
  cdS := by
    intro v hv y hy
    have hc := (h (q := (v, y)) hv hy).smooth.self_of_nhds
    have ht : ContDiffAt ℝ ∞ (fun x : State => x.t 2) (u c (here (v, y))) := by
      ap_reg
    exact (ht.comp _ hc).comp (v, y) contDiff_here.contDiffAt
  spin := by
    intro v d y hd hy
    change (u c ((here (v, y)).turn d)).t 2 = _
    rw [equiv c _ hy d hd]
    exact State.turn_t ..

lemma cash (ha : a ∈ I) : Cash (bill c a) := by
  refine Trace.cash_unemit 1 (h.live.singleton ha) (equiv c) ?_
  intro y hy
  exact (h (q := (a, y)) ha hy).smooth.self_of_nhds.comp y
    (contDiffAt_const.prodMk contDiffAt_id)

variable [CurvatureAPI] [ReadAPI]

lemma encodes (hv : q.1 ∈ I) (hq : q.2 ≠ 0) :
    Encodes 1 level (signal c) q (u c (here q)) := by
  refine (Trace.ready_of_live (p := q) h.live hv hq).recover
    ((h hv hq).neighborhood.mono fun y hy => ?_)
  exact ⟨hy.gear.diff, hy.equations, ReadAPI.gauge sweep_straight hy.gear
    (hy.center.trace hy.scri), rfl⟩

lemma trace {b} (hv : uIcc a q.1 ⊆ I) (hq : q.2 ≠ 0)
    (hb : ∀ y, y ≠ 0 → b y = bill c a y) :
    u c (here q) = broadcast 1 level (signal c) a b q :=
  Trace.recover_broadcast (h.live.mono hv) hq (fun y hy hq =>
    let hc := h (hv hy) hq
    ⟨hc.rep.cd.of_le (by decide), hc.equations, h.encodes (hv hy) hq⟩) hb

end Shore
end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
