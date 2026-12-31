module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryEdgeScan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Tuning.EdgeTuning
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The shape of a tuning path

We use strict monotonicity of a local pin reading as the profile is
varied on a detuning interval, and then detect its threshold intrinsically
in ordinary clocks, allowing the choice of tuning purely from edge-region
geometry.

`Diagram` records the qualitative behavior sought on the family of detuning
lines; we also prescribe a route through this diagram. `Batch` works with one
compact family of necks; `Chart` is the target diagram *in tilted time*.
We first reduce the scheduling theorem to this chart assertion. We then
prove the assertion by compactness:

* For sampled lines tending to the ideal family, we get high-order local
  limits on the entire neck.
* At the ideal pin, the reading speed is strict by the action formula.
* We obtain a window in which a signed monotone gauge is available. Here we
  also transfer the full pin classification and edge structure. Applying
  this to the *ideal lines themselves* tells us how to enter from either side.
* A second compactness argument now takes care of lines farther from the
  pin and obtains the needed endpoint signs inside the window.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Tuning

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions Ultra.Extensions

open _root_.Set _root_.Filter Topology
open Bichar Ultra World
open scoped Matrix.Norms.Elementwise _root_.ContDiff FastInstances FastInstances.Elementwise

abbrev L : ℝ := Real.log 2

lemma L_pos : 0 < L := Real.log_pos (by norm_num)

/-- The qualitative diagram. One line will be traversed at each s,
moving through a window of size ρ. -/
structure Diagram where
  crease : Bool
  J : ℕ
  δ : ℝ
  a : ℝ
  b : ℝ
  K : Set (V 3)

namespace Diagram

variable (b : Diagram)

structure Lead (g : Met) : Prop where
  strict : b.crease = false → StrictEdge g b.a b.b b.J
  vertical : b.crease = true → Vertical g Neck.center

def Handover (g : Met) : Prop :=
  b.crease = true → ∃ e, Upper g b.K e ∧
    ∃ t, (Lor.ofSlice g).Chron (shell b.a b.b) (tx 0 e.1) (tx t Neck.center)

structure Left (g : Met) : Prop where
  strict : b.crease = false → StrictEdge g b.a b.b b.J
  upper : ∃ e, Upper g b.K e

structure Level (g : Met) : Prop where
  good : EGood g L b.a b.b b.crease b.J b.K (Neck.locus b.δ)
  tangent : ∃ e, Pin.Tangency g L b.K e

def Free (g : Met) : Prop := ¬ ∃ e, Pin.Trapped g b.K e

structure Trigger (ρ : ℝ) (g : ℝ → Met) (t : ℝ) : Prop where
  mid : t ∈ Ioo (-ρ) ρ
  left : ∀ w ∈ Ico (-ρ) t, b.Left (g w)
  level : b.Level (g t)
  right : ∀ w ∈ Ioc t ρ, b.Free (g w)

/-- The line behaviors needed by the path. -/
structure Line (ρ s : ℝ) (g : ℝ → Met) : Prop where
  setup : ∀ w ∈ Icc (-ρ) ρ, Setup (g w) b.a b.b
  lead : s ≤ 1 - ρ → b.Lead (g 0)
  hand : s = 1 - ρ → b.Handover (g 0)
  turn : s = 1 - ρ → ∀ w ∈ Icc (-ρ) 0, b.Left (g w)
  low : 1 - ρ ≤ s → b.Left (g (-ρ))
  center : s = 1 → ∃ t, b.Trigger ρ g t

end Diagram

/-- Constants and ideal family. -/
structure Batch where
  H : ℝ
  δ : ℝ
  C : ℝ
  W : ℝ
  crease : Bool
  J : ℕ
  n : ℝ → Neck
  fam : Family H δ crease J n
  large : 24 ≤ J
  high : 10^4 * H ≤ C
  width : 0 < W

namespace Batch

variable (b : Batch)

def small : Diagram :=
  ⟨b.crease, b.J, b.δ, 0.16, 0.18, Neck.region b.δ b.crease⟩

def full : Diagram :=
  ⟨b.crease, b.J, b.δ, rim, stop, zone b.crease b.δ⟩

def tilt : ℝ := 0.001 / b.H^2

def view (h : ℝ → Met) (w : ℝ) : Met := Neck.tilt b.C b.tilt (h w)

def band : Set (V 4) := shell 0.159 0.181
def boxW : Set ℝ := Icc (-0.8) 0.8

def ideal (c s w : ℝ) : Met := (b.n c).metric b.C s w

/-- Input row of metrics, in the scaled untilted clock. -/
structure Sample (ε c s : ℝ) (h : ℝ → Met) : Prop where
  coord : c ∈ Icc 0.2 0.3
  steering : s ∈ Icc 0 1
  steady : ∀ w ∈ boxW, SteadyMetric (h w)
  symmetric : ∀ w ∈ boxW, ∀ z ∈ band, (h w z).IsSymm
  cd : ∀ w ∈ boxW, ∀ z ∈ band,
    ContDiffAt ℝ (b.J + 5 : ℕ) (Function.uncurry h) (w,z)
  error : ∀ w ∈ boxW, ∀ z ∈ band, ∀ i ≤ b.J + 5,
    ‖iteratedFDeriv ℝ i (Function.uncurry h - Function.uncurry (b.ideal c s)) (w,z)‖ ≤ ε

/-- Intermediate target for tuning: lines in the tilted clock. -/
structure Chart (ε ρ : ℝ) : Prop where
  radius : ρ ∈ Ioo 0 0.5
  width : ρ < b.W
  lines {c s h} : b.Sample ε c s h → b.small.Line ρ s (b.view h)

lemma small_pinZone : PinZone 0.16 0.18 b.small.K := by
  change PinZone _ _ (Neck.region _ _)
  unfold Neck.region
  split
  · exact ⟨ring3_compact .., subset_rfl⟩
  · exact ⟨Neck.isCompact_locus _, fun _ hz => Neck.locus_shell hz⟩

lemma small_bounds : ∀ x ∈ b.small.K, rad x ∈ Icc 0.16 0.18 := fun x hx =>
  (shell_mem_tx (a := 0.16) (b := 0.18) 0 x).mp
    (b.small_pinZone.sub ((Pin.cage_tx 0 x).mpr hx))

lemma narrow : Icc (0.16 : ℝ) 0.18 ⊆ Icc rim stop :=
  Icc_subset_Icc (by norm_num [rim]) (by norm_num [stop])

lemma sub_shell : shell 0.16 0.18 ⊆ shell rim stop := fun _ hz => narrow hz

lemma sub_band : band ⊆ shell rim stop :=
  fun _ hz => Icc_subset_Icc (by norm_num [rim]) (by norm_num [stop]) hz

lemma full_pinZone : PinZone rim stop b.full.K := by
  change PinZone _ _ (zone _ _)
  unfold zone
  split
  · exact ⟨ring3_compact .., subset_rfl⟩
  · exact ⟨Neck.isCompact_locus _, fun _ hz => narrow (Neck.locus_shell hz)⟩

lemma center_narrow : rad Neck.center ∈ Icc (0.16 : ℝ) 0.18 := by
  rw [Neck.rad_center]; constructor <;> norm_num

/-! ## Transport across changes of clock -/

/-- Conditions to transport small-shell diagram properties to the full shell. -/
structure Motion (g g' : Met) : Prop where
  shoulders : Shoulders g' L rim 0.16 0.18 stop
  link : ∃ ν φ, Clock.Link ν φ g g' 0.16 0.18

namespace Motion

variable {b} {g g' : Met} {e : Phase} (m : Motion g g')
include m

lemma extension (b : Batch) : PinExtension g' b.small.K b.full.K := by
  change PinExtension g' (Neck.region b.δ b.crease) (zone b.crease b.δ)
  unfold Neck.region zone
  split
  · exact m.shoulders.extension
  · exact ⟨subset_rfl, fun _ => id⟩

variable [Clock.API]

lemma tangent (ht : Pin.Tangency g L b.small.K e) :
    Pin.Tangency g' L b.full.K e := by
  obtain ⟨_, _, hl⟩ := m.link
  have ht' := (hl.laws.tangency b.small_bounds (ht.equilibrium hl.steady).stable_phase ht).2
  exact (m.extension b).tangency (ht'.change_period hl.steady' (mul_pos hl.pos L_pos) L_pos)

lemma upper (hu : Upper g b.small.K e) : Upper g' b.full.K e := by
  obtain ⟨_, _, hl⟩ := m.link
  obtain ⟨hf, hb, hm, hs, he⟩ := hl.laws.up b.small_bounds hu.fixed hu.up
  have heq : Pin.Equilibrium g' b.small.K e := ⟨hb.toTrapped, hl.steady', hf⟩
  have hp := mul_pos hl.pos L_pos
  have hb' := heq.up hb hp L_pos
  refine ⟨hf, hb'.within (m.extension b).sub,
    (he hu.enclosed).within (interior_mono (m.extension b).sub),
    heq.lt (hm.trans_lt hu.lt) hp L_pos,
    (hs hu.side).change_period hb.toRoot (hl.steady' _) hb'.toRoot (hl.steady' _) L_pos.ne',
    fun e' hf' hu' => ?_⟩
  obtain ⟨hf', hb, -⟩ := hl.symm.laws.up b.small_bounds hf' ((m.extension b).up hu')
  have heq : Pin.Equilibrium g b.small.K e' := ⟨hb.toTrapped, hl.steady, hf'⟩
  exact hu.uniq _ hf' (heq.up hb (mul_pos hl.symm.pos L_pos) L_pos)

lemma free (hn : b.small.Free g) : b.full.Free g' := by
  rintro ⟨e, he⟩
  obtain ⟨_, _, hl⟩ := m.link
  exact hl.laws.not_trapped b.small_bounds (fun _ ht => hn ⟨_, ht⟩) e
    ((m.extension b).same _ he)

lemma handover [Lor.PathTheory] (hh : b.small.Handover g) : b.full.Handover g' := by
  intro hc
  obtain ⟨e, he, t, ht⟩ := hh hc
  obtain ⟨ν, φ, hl⟩ := m.link
  have hb := hl.laws.chron ht
  simp only [Clock.read, sp_tx, tx_zero, mul_zero, zero_add] at hb
  refine ⟨_, m.upper he, ν*t + φ Neck.center + -φ e.1, Lor.Chron.mono ?_ sub_shell⟩
  let c := -φ e.1
  have hs : ∀ x, x ∈ shell 0.16 0.18 ↔ x + tx c 0 ∈ shell 0.16 0.18 :=
    fun x => by simp [shell, sp_add]
  have hi := (Lor.chron_shift_iff hs (g := g') (p := tx (φ e.1) e.1)
    (q := tx (ν*t+φ Neck.center) Neck.center))
  rw [hl.steady' c, Sheet.tx_translate, Sheet.tx_translate,
    show φ e.1 + c = 0 from add_neg_cancel _]
    at hi
  exact hi.mp hb

variable [EdgeFacts]

omit [Clock.API] in
lemma wide {J : ℕ} (he : HasEdge g' 0.16 0.18 J) :
    edge g' 0.16 0.18 = edge g' rim stop ∧ HasEdge g' rim stop J := by
  have s := m.shoulders
  have hw := he.enlarge s.setup s.low s.pos s.period s.ca s.bd s.radial
  have heq := hw.eq_edge
  have hr := he.high
  rw [heq] at hw hr
  exact ⟨heq, hw, hr⟩

lemma strict {J : ℕ} (he : StrictEdge g 0.16 0.18 J) :
    StrictEdge g' rim stop J := by
  obtain ⟨_, _, hl⟩ := m.link
  have he' := hl.laws.strict he
  obtain ⟨hw, hw'⟩ := m.wide he'.toHasEdge
  exact ⟨hw', hw ▸ he'.strict⟩

lemma lead (h : b.small.Lead g) : b.full.Lead g' where
  strict hc := m.strict (h.strict hc)
  vertical hc := by
    obtain ⟨_, _, hl⟩ := m.link
    have hv := h.vertical hc
    exact ⟨hv.mem, hl.laws.time center_narrow hv.time⟩

lemma left (h : b.small.Left g) : b.full.Left g' where
  strict hc := m.strict (h.strict hc)
  upper := h.upper.imp fun _ => m.upper

lemma level (h : b.small.Level g) : b.full.Level g' := by
  obtain ⟨e, ht⟩ := h.tangent
  obtain ⟨_, _, hl⟩ := m.link
  have hs := m.tangent ht
  have hn (hc : b.crease = false) := hl.laws.north (h.good.north _ ht.toUp hc)
  suffices EGood g' L rim stop b.crease b.J b.full.K (Neck.locus b.δ) from ⟨this, _, hs⟩
  refine ⟨⟨.inr (.inr ⟨_, hs⟩), fun f hu hc => ?_⟩, fun f hu => ?_, fun f hu hc => ?_⟩
  · obtain rfl := hs.uniq _ hu.toTrapped
    obtain ⟨heq, hw⟩ := m.wide (hn hc).toHasEdge
    exact ⟨hw, heq ▸ (hn hc).north⟩
  · obtain rfl := hs.uniq _ hu.toTrapped
    refine ⟨hu.unit, fun _ => ⟨hu.goes _, fun u _ => (Pin.cage_tx ..).mpr ?_⟩⟩
    change (pRay g' 0 _ u).1 ∈ _
    rw [(hs.equilibrium hl.steady').stable_phase]
    exact (h.good.localized _ ht.toUp).here
  · rw [← (m.wide (hn hc).toHasEdge).1]
    exact fun _ _ => Ioo_subset_Ioo (by norm_num) le_rfl ((hn hc).bounds ..)

end Motion

variable {b} {ρ s : ℝ}

lemma transport [Clock.API] [Lor.PathTheory] [EdgeFacts]
    {g g' : ℝ → Met}
    (m : ∀ w ∈ Icc (-ρ) ρ, Motion (g w) (g' w))
    (hρ : 0 ≤ ρ)
    (h : b.small.Line ρ s g) : b.full.Line ρ s g' := by
  have m₀ := m 0 ⟨neg_nonpos.mpr hρ, hρ⟩
  exact {
    setup := fun w hw => (m w hw).shoulders.setup
    lead := fun hs => m₀.lead (h.lead hs)
    hand := fun hs => m₀.handover (h.hand hs)
    turn := fun hs w hw => (m w ⟨hw.1, hw.2.trans hρ⟩).left (h.turn hs w hw)
    low := fun hs => (m _ (left_mem_Icc.mpr (neg_le_self hρ))).left (h.low hs)
    center := fun hs => (h.center hs).imp fun t ht =>
      { mid := ht.mid
        left := fun w hw =>
          (m w ⟨hw.1, (hw.2.trans ht.mid.2).le⟩).left (ht.left w hw)
        level := (m t (Ioo_subset_Icc_self ht.mid)).level ht.level
        right := fun w hw =>
          (m w ⟨(ht.mid.1.trans hw.1).le, hw.2⟩).free (ht.right w hw) }
  }

lemma band_nhds {z : V 4} (hz : z ∈ shell 0.16 0.18) : band ∈ 𝓝 z :=
  (continuous_rad.comp continuous_sp).continuousAt
    (Icc_mem_nhds (lt_of_lt_of_le (by norm_num) hz.1) (lt_of_le_of_lt hz.2 (by norm_num)))

lemma inside {g' : Met} (hs : Shoulders g' L rim 0.16 0.18 stop) :
    Setup g' 0.16 0.18 where
  inner_nonneg := by norm_num
  lt := by norm_num
  reg _ hz := hs.setup.regular _ (sub_shell hz.2)
  inflow _ _ _ := hs.radial _ (.inl ⟨hs.ca, le_rfl⟩) _
  outflow _ _ := hs.radial _ (.inr ⟨le_rfl, hs.bd⟩) _

lemma band_symm {g g' : Met} (hs : Setup g' rim stop) {μ : ℝ} {z : V 4}
    (hz : z ∈ band) (h : ∃ c : ℝ, 0 < c ∧ g z = c • Clock.back μ 0 g' z) :
    (g z).IsSymm := by
  have hm : Clock.read μ 0 z ∈ shell rim stop := by
    change rad (sp _) ∈ Icc rim stop
    rw [Clock.read_sp]
    exact sub_band hz
  obtain ⟨_, -, he⟩ := h
  rw [he]
  exact ((hs.regular _ hm).sliced.isSymm.pull _).smul _

variable {ε : ℝ} {G : ℝ → ℝ × ℝ → Met} {U : Set (V 4)}

lemma window_in (hr : ρ < 0.5) : Icc (-ρ) ρ ⊆ boxW :=
  have h : ρ ≤ 0.8 := hr.le.trans (by norm_num)
  Icc_subset_Icc (neg_le_neg h) h

lemma Chart.fullLine [Clock.API] [Lor.PathTheory] [EdgeFacts]
    (chart : b.Chart ε ρ)
    (H : Controls ε b.J b.n b.C G U)
    (a : ℝ) (hs : s ∈ Icc 0 1) :
    b.full.Line ρ s (fun w => G a (s,w)) := by
  obtain ⟨c, hc, h, hh⟩ := H.fits a
  have sample : b.Sample ε c s (fun w => h (s,w)) := by
    refine ⟨hc, hs, fun _ hw => hh.steady _ ⟨hs, hw⟩, ?_,
      fun w hw _ hz => hh.cd (s,w) _ ⟨hs, hw⟩ hz, fun w hw _ hz => hh.error (s,w) _ ⟨hs, hw⟩ hz⟩
    intro w hw z hz
    obtain ⟨_, -, hμ⟩ := hh.clock (s,w) ⟨hs, hw⟩
    exact band_symm (H.setup a (s,w) ⟨hs, hw⟩) hz (hμ _ hz)
  have line := chart.lines sample
  refine transport (fun w hw => ?_) chart.radius.1.le line
  have hp : (s,w) ∈ box := ⟨hs, window_in chart.radius.2 hw⟩
  obtain ⟨_, hμ, hc⟩ := hh.clock _ hp
  have hst := H.steady a _ hp
  have hw' : Shoulders (G a (s,w)) L rim 0.16 0.18 stop :=
    ⟨H.setup a _ hp, L_pos, hst L, by norm_num [rim], by norm_num [rim],
      by norm_num, by norm_num [stop], H.shoulder a _ hp⟩
  refine ⟨hw', _, _, Neck.tilt_link b.C b.tilt (by norm_num) hμ
    (hh.steady _ hp) hst (line.setup _ hw) (inside hw') (fun z hz => ?_)⟩
  exact Filter.mem_of_superset (band_nhds hz) (fun _ hy => hc _ hy)

end Batch

lemma fixed_limit {gi : Hy Met} {g : Met} {U : Set (V 4)} {K : Set (V 3)} {ei : Hy Phase}
    (hK : IsCompact K) (hU : Pin.cage K ⊆ U)
    (hg : Lite uf @gi g U)
    (he : Ev (Pin.Up gi L K ei)) (hf : Ev (Clock.Fixed gi ei)) :
    ∃ e, Pin.Up g L K e ∧ Clock.Fixed g e ∧ Near (𝓝 e) ei ∧
      Near (𝓝 (mult g 0 e L)) (mult gi 0 ei L) := by
  obtain ⟨e, he, hn⟩ := Pin.Limits.up_limit hK hU hg he
  refine ⟨_, he, fun t => ?_, hn,
    Pin.Limits.near_mult hg ((he.stays L).mono hU) (.const _) hn (.const _)⟩
  exact (Pin.Limits.near_pRay hg ((he.stays t).mono hU) (.const _) hn (.const _)).eq_of_eq hn
    (hf.mono fun hf => hf t)

lemma Diagram.Trigger.detect {b : Diagram} {ρ t w : ℝ} {g : ℝ → Met}
    (ht : b.Trigger ρ g t) (hw : w ∈ Icc (-ρ) ρ)
    {e : Phase} (he : Pin.Up (g w) L b.K e) (hf : Clock.Fixed (g w) e)
    (hm : mult (g w) 0 e L = 1) :
    w = t := by
  rcases lt_trichotomy w t with h|h|h
  · obtain ⟨_, hu⟩ := (ht.left w ⟨hw.1, h⟩).upper
    obtain rfl := hu.uniq _ hf he
    exact (hu.lt.ne hm).elim
  · exact h
  · exact (ht.right w ⟨h, hw.2⟩ ⟨_, he.toTrapped⟩).elim

namespace Batch
open scoped RealArith

variable {b : Batch} {ρ ε : ℝ} {G : ℝ → ℝ × ℝ → Met} {U : Set (V 4)}

lemma tune_continuous (hr : ρ < 0.5)
    (H : Controls ε b.J b.n b.C G U)
    {t : ℝ → ℝ} (ht : ∀ a, b.full.Trigger ρ (fun w => G a (1,w)) (t a)) :
    Continuous t := by
  refine continuous_iff_continuousAt.mpr fun a => tendsto_iff_near.mpr fun x hx => ?_
  have hm (a) := Ioo_subset_Icc_self (ht a).mid
  obtain ⟨w, hw, ht'⟩ := isCompact_Icc.exists_near (x := t x) (by
    filter_upwards with _
    exact hm x)
  let gi : Hy Met := G x (1,t x)
  have hb (y) (hy : y ∈ Icc (-ρ) ρ) : (1,y) ∈ box :=
    ⟨right_mem_Icc.mpr zero_le_one, window_in hr hy⟩
  have hn : Near (𝓝[univ ×ˢ box] (a,1,w)) (x,1,t x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hx.prodMk ((Near.const _).prodMk ht'), ?_⟩
    filter_upwards with _
    exact ⟨trivial, hb _ (hm _)⟩
  have hp : Plus uf @gi (fun _ => Corr.unit) (G a (1,w)) U := by
    refine edge_strong H.op (fun _ hz => ?_) (H.sliced _ _ (hb _ hw)) ?_
    · exact ((H.cont a _ (hb _ hw) _ hz).of_le
        (by exact_mod_cast show 2 ≤ b.J + 5 by omega)).reindex hn
    · filter_upwards with _
      exact H.sliced _ _ (hb _ (hm _))
  have he : Ev (∃ e, Pin.Tangency gi L b.full.K e) := by
    filter_upwards with _
    exact (ht x).level.tangent
  obtain ⟨ei, he⟩ := ev_exists.mp he
  have hf : Ev (Clock.Fixed gi ei) := he.mono fun he =>
    (he.equilibrium (H.steady x _ (hb _ (hm _)))).stable_phase
  obtain ⟨_, hu, hf, -, hn⟩ := fixed_limit b.full_pinZone.compact (b.full_pinZone.sub.trans H.sub)
    hp.toLite (he.mono fun he => he.toUp) hf
  have h := (ht a).detect hw hu hf (hn.eq_of_eq (.const _) (he.mono fun he => he.neutral))
  rw [← h]
  exact ht'

/-! ## Executing a path in the diagram -/

namespace Stroke

/-- A clamped linear traversal from x to y. -/
def go (x y r : ℝ) : ℝ := x + max 0 (min r 1) * (y - x)

variable {x y r u v : ℝ}

lemma go_left (h : r ≤ 0) : go x y r = x := by
  rw [go, max_eq_left ((min_le_left ..).trans h), zero_mul, add_zero]

lemma go_right (h : 1 ≤ r) : go x y r = y := by
  rw [go, min_eq_right h, max_eq_right zero_le_one, one_mul, add_sub_cancel]

lemma go_mem (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) :
    go x y r ∈ Icc u v := by
  let q := max 0 (min r 1)
  have h : 0 ≤ q := le_max_left ..
  have h' : 0 ≤ 1 - q := sub_nonneg.mpr (max_le zero_le_one (min_le_right ..))
  change x + q*(y-x) ∈ Icc u v
  constructor
  · rarith [h' * (sub_nonneg.mpr hx.1), h * (sub_nonneg.mpr hy.1)]
  · rarith [h' * (sub_nonneg.mpr hx.2), h * (sub_nonneg.mpr hy.2)]

lemma go_lt (h : x < y) (hr : r < 1) : go x y r < y := by
  have h' : 0 < 1 - max 0 (min r 1) :=
    sub_pos.mpr (max_lt zero_lt_one ((min_le_left ..).trans_lt hr))
  unfold go; rarith [h' * (sub_pos.mpr h)]

lemma lt_go (h : x < y) (hr : 0 < r) : x < go x y r := by
  unfold go
  exact lt_add_of_pos_right _ (mul_pos ((lt_min hr zero_lt_one).trans_le (le_max_right ..))
    (sub_pos.mpr h))

def s (ρ r : ℝ) : ℝ :=
  go (go 0 (1 - ρ) (r+4)) 1 (2*r+5)

def w (ρ t r : ℝ) : ℝ :=
  go (go (go 0 (-ρ) (2*r+6)) t ((r+2)/2)) ρ r

variable {t : ℝ}

lemma s_mem (hr : ρ ∈ Ioo 0 0.5) : s ρ r ∈ Icc 0 1 :=
  go_mem (go_mem (left_mem_Icc.mpr zero_le_one)
    ⟨by linarith [hr.2], sub_le_self _ hr.1.le⟩) (right_mem_Icc.mpr zero_le_one)

lemma w_mem (ht : t ∈ Ioo (-ρ) ρ) : w ρ t r ∈ Icc (-ρ) ρ := by
  have h := (ht.1.trans ht.2).le
  exact go_mem (go_mem (go_mem ⟨by rarith [h], by rarith [h]⟩
    (left_mem_Icc.mpr h)) (Ioo_subset_Icc_self ht)) (right_mem_Icc.mpr h)

lemma late (hr : -2 ≤ r) : s ρ r = 1 := go_right (by rarith [hr])

lemma early (hr : r ≤ -3) : w ρ t r = 0 := by
  unfold w
  rw [go_left (by rarith [hr]), go_left (by rarith [hr]), go_left (by rarith [hr])]

variable {g : ℝ × ℝ → Met}
    (hb : ρ ∈ Ioo 0 0.5)
    (line : ∀ z ∈ Icc 0 1, b.full.Line ρ z (fun y => g (z,y)))
    (ht : b.full.Trigger ρ (fun y => g (1,y)) t)

include hb line

lemma lead (hr : r ≤ -3) : b.full.Lead (g (s ρ r, w ρ t r)) := by
  rw [early hr]
  refine (line _ (s_mem hb)).lead ?_
  rw [s, go_left (by rarith [hr])]
  have h : 0 ≤ 1 - ρ := by linarith [hb.2]
  exact (go_mem (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)).2

include ht

lemma left (hr : -3 ≤ r) (hn : r < 0) : b.full.Left (g (s ρ r, w ρ t r)) := by
  have h := line _ (s_mem (r := r) hb)
  have hm := w_mem (r := r) ht.mid
  rcases le_total r (-5/2) with hlo|hhi
  · refine h.turn ?_ _ ⟨hm.1, ?_⟩
    · rw [s, go_left (by rarith [hlo]), go_right (by rarith [hr])]
    · rw [w, go_left hn.le, go_left (by rarith [hlo])]
      have hp : -ρ ≤ 0 := neg_nonpos.mpr hb.1.le
      exact (go_mem (right_mem_Icc.mpr hp) (left_mem_Icc.mpr hp)).2
  rcases le_total r (-2) with hmid|hend
  · rw [w, go_left hn.le, go_left (by rarith [hmid]), go_right (by rarith [hhi])]
    apply h.low
    rw [s, go_right (r := r+4) (by rarith [hr])]
    have hp := sub_le_self 1 hb.1.le
    exact (go_mem (left_mem_Icc.mpr hp) (right_mem_Icc.mpr hp)).1
  · rw [late hend]
    refine ht.left _ ⟨hm.1, ?_⟩
    rw [w, go_left hn.le, go_right (r := 2*r+6) (by rarith [hhi])]
    exact go_lt ht.mid.1 (by rarith [hn])

lemma course :
    Course b.crease b.J b.full.K (Neck.locus b.δ) Neck.center r
      (g (s ρ r, w ρ t r)) where
  strict hc hr := by
    rcases le_total r (-3) with hl|hl
    · exact (lead hb line hl).strict hc
    · exact (left hb line ht hl hr).strict hc
  vertical hc hr := (lead hb line hr).vertical hc
  upper h := (left hb line ht h.1 h.2).upper
  hand hc hr := by
    have hl : s ρ r = 1 - ρ := by
      rw [hr, s, go_left (by rarith), go_right (by rarith)]
    rw [early hr.le]
    obtain ⟨e, he, ha⟩ := (line _ (s_mem hb)).hand hl hc
    intro f hf
    obtain rfl := he.uniq _ hf.fixed hf.up
    exact ha
  center hr := by
    rw [hr, late (by rarith), w, go_left le_rfl, go_right (by rarith)]
    exact ⟨ht.level.good, ht.level.tangent⟩
  free hr := by
    rw [late (by rarith [hr])]
    refine ht.right _ ⟨?_, (w_mem ht.mid).2⟩
    rw [w, go_right (r := (r+2)/2) (by rarith [hr])]
    exact lt_go ht.mid.2 hr

end Stroke

open Stroke

lemma Chart.schedule [Clock.API] [Lor.PathTheory] [EdgeFacts]
    (chart : b.Chart ε ρ) (H : Controls ε b.J b.n b.C G U) :
    ∃ f, Schedule b.W b.δ b.crease b.J G f := by
  choose t ht using fun a => (chart.fullLine H a (right_mem_Icc.mpr zero_le_one)).center rfl
  have hc := tune_continuous chart.radius.2 H ht
  refine ⟨fun y => (s ρ y.2, w ρ (t y.1) y.2), ?_⟩
  exact {
    cont := by unfold s w go; fun_prop
    mem := fun a _ => ⟨s_mem chart.radius, window_in chart.radius.2 (w_mem (ht a).mid)⟩
    small := fun a _ => lt_of_le_of_lt (abs_le.mpr (w_mem (ht a).mid)) chart.width
    anchor := fun _ => by
      dsimp only
      rw [early (by rarith), s, go_left (by rarith), go_left (by rarith)]
    late := fun _ _ => late
    course := fun a _ _ => Stroke.course chart.radius (fun _ hs => chart.fullLine H a hs) (ht a)
  }

end Batch

namespace Batch

/-! ## Limits of samples -/

abbrev params := Icc (0.2:ℝ) 0.3

variable (b : Batch) {c₀ s₀ w₀ : ℝ} {c s : Hy ℝ} {z : V 4}

lemma ideal_limit (hc : c₀ ∈ params) (hn : Near (𝓝 c₀) c) (hs : Near (𝓝 s₀) s)
    (w₀ : ℝ) (hz : sp z ≠ 0) :
    TendsCAt ∞ uf (fun _ => Function.uncurry (b.ideal c s))
      (Function.uncurry (b.ideal c₀ s₀)) (w₀,z) := by
  have ht := (tendsCAt_const (n := ∞) hn.tendsto).prodMk
    (tendsCAt_snd (p := (w₀, angle (sp z))))
  have h := Neck.tends_metric (k := ∞) (n := fun i _ => b.n (@c i)) (x := w₀)
    (n₀ := fun _ => b.n c₀)
    ((tendsCAt_const hn.tendsto).post (b.fam.cd_c _ hc)) (b.fam.valid _ hc).c_pos
    (tendsCAt_fixed (c := b.C)) (tendsCAt_const hs.tendsto) tendsCAt_id hz
    (ht.post (b.fam.cd_k _ _ hc (rad_angle _))) (ht.post (b.fam.cd_F _ _ hc (rad_angle _)))
    (ht.post (b.fam.cd_B _ _ hc (rad_angle _)))
  exact h

lemma band_ne (hz : z ∈ band) : sp z ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz.1)

lemma ideal_cd (hc : c₀ ∈ params) (s₀ w₀) (hz : sp z ≠ 0) :
    ContDiffAt ℝ (b.J+5 : ℕ) (Function.uncurry (b.ideal c₀ s₀)) (w₀,z) :=
  (b.ideal_limit hc (.const _) (.const _) w₀ hz).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

lemma ideal_sample (hc : c₀ ∈ params) (hs : s₀ ∈ Icc 0 1)
    {ε : ℝ} (hε : 0 ≤ ε) : b.Sample ε c₀ s₀ (b.ideal c₀ s₀) where
  coord := hc
  steering := hs
  steady _ _ := Neck.steady _ _ _ _
  symmetric _ _ _ _ := Neck.symm ..
  cd _ _ _ hz := b.ideal_cd hc _ _ (band_ne hz)
  error _ _ _ _ _ _ := by simpa using hε

/-- Sample sequence tending to ideal row parameters.
No continuity in steering is required in the samples. -/
structure Trial where
  ε : Hy ℝ
  c : Hy ℝ
  s : Hy ℝ
  h : Hy (ℝ → Met)
  c₀ : ℝ
  s₀ : ℝ
  sample : Ev (b.Sample ε c s h)
  tiny : Near (𝓝 0) ε
  coord : Near (𝓝 c₀) c
  steer : Near (𝓝 s₀) s

def model (b : Batch) (c s : ℝ) : ℝ → Met :=
  (b.n c).model b.C b.tilt s

namespace Trial

variable {b} (q : b.Trial)

lemma cmem : q.c₀ ∈ params :=
  q.coord.closed isClosed_Icc (q.sample.mono fun h => h.coord)

lemma smem : q.s₀ ∈ Icc 0 1 :=
  q.steer.closed isClosed_Icc (q.sample.mono fun h => h.steering)

def row : Hy (ℝ → Met) := b.view q.h
def ref : ℝ → Met := b.model q.c₀ q.s₀

lemma scaled (hw : w₀ ∈ interior boxW) (hz : z ∈ interior band) :
    TendsCAt (b.J+5 : ℕ) uf (fun _ => Function.uncurry q.h)
      (Function.uncurry (b.ideal q.c₀ q.s₀)) (w₀,z) := by
  have hid := (b.ideal_limit q.cmem q.coord q.steer w₀ (band_ne (interior_subset hz))).of_le
    (show ((b.J+5 : ℕ) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  refine TendsCAt.of_near_jet hid.contDiffAt (fun v hv => ?_)
  have hv₁ := hv.fst.mem (mem_interior_iff_mem_nhds.mp hw)
  have hv₂ := hv.snd.mem (mem_interior_iff_mem_nhds.mp hz)
  constructor
  · filter_upwards [q.sample, hv₁, hv₂] with _ hs h₁ h₂
    exact hs.cd _ h₁ _ h₂
  intro k hk
  apply (hid.near_jet hv hk).tendsto.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ q.tiny.tendsto
  filter_upwards [q.sample, hv₁, hv₂] with _ hs h₁ h₂
  have he := hs.error _ h₁ _ h₂ k (by exact_mod_cast hk)
  rw [iteratedFDeriv_sub_apply ((hs.cd _ h₁ _ h₂).of_le hk)
    ((b.ideal_cd hs.coord _ _ (band_ne h₂)).of_le hk)] at he
  rw [dist_comm, dist_eq_norm]
  exact he

end Trial

def region : Set (V 4) := {x | rad (sp x) ∈ Ioo 0.159 0.181}

lemma region_inner : region ⊆ interior band :=
  (isOpen_Ioo.preimage (continuous_rad.comp continuous_sp)).subset_interior_iff.mpr
    (fun _ hz => Ioo_subset_Icc_self hz)

lemma region_band : region ⊆ band := region_inner.trans interior_subset

lemma read_region (hz : z ∈ region) : Neck.tiltRead b.C b.tilt z ∈ region := by
  simpa only [region, mem_ofPred, Neck.tiltRead, Clock.read_sp]

lemma region_shell : shell 0.16 0.18 ⊆ region :=
  fun _ hz => ⟨lt_of_lt_of_le (by norm_num) hz.1, hz.2.trans_lt (by norm_num)⟩

lemma region_open : IsOpen region := isOpen_Ioo.preimage (continuous_rad.comp continuous_sp)

namespace Trial

variable {b} (q : b.Trial)

lemma joint (hw : w₀ ∈ interior boxW) (hz : z ∈ region) :
    TendsCAt (b.J+5 : ℕ) uf (fun _ => Function.uncurry q.row)
      (Function.uncurry q.ref) (w₀,z) := by
  have hi := q.scaled hw (region_inner (b.read_region hz))
  have hh := Neck.tends_tilt (g := @q.h) (g₀ := b.ideal q.c₀ q.s₀)
    (x := w₀) (tendsCAt_fixed (c := b.C)) (tendsCAt_fixed (c := b.tilt))
    (band_ne (region_band hz)) hi
  exact hh

lemma section_tends (hw : w₀ ∈ interior boxW) {w : Hy ℝ} (hn : Near (𝓝 w₀) w) :
    TendsCOn (b.J+5 : ℕ) uf (fun _ => q.row w) (q.ref w₀) region :=
  fun _ hz => ((tendsCAt_const hn.tendsto).prodMk tendsCAt_id).andThen (q.joint hw hz)

end Trial

lemma laws [Neck.API] (hc : c₀ ∈ params) (hs : s₀ ∈ Icc 0 1) :
    (b.n c₀).Laws b.δ b.crease b.J b.C b.tilt s₀ := by
  have hv := b.fam.valid _ hc
  have h := zero_lt_one.trans_le hv.size
  exact hv.laws (by convert b.high using 1; norm_num)
    ⟨by unfold tilt; positivity, le_rfl⟩ hs

lemma model_setup [Neck.API] (hc : c₀ ∈ params) (hs : s₀ ∈ Icc 0 1) (hw : |w₀| ≤ 1) :
    EdgeSetup (b.model c₀ s₀ w₀) L 0.16 0.18 b.J where
  pos := L_pos
  period := Neck.model_steady ..
  inner := by norm_num
  setup := (b.laws hc hs).setup hw
  large := b.large
  high _ hz := ((b.fam.valid _ hc).cd_model _ _ _ _
    (band_ne (region_band (region_shell hz)))).of_le (WithTop.coe_le_coe.mpr le_top)

section
variable {b}

lemma Sample.symmetric_view {ε : ℝ} {h : ℝ → Met} (q : b.Sample ε c₀ s₀ h)
    (hw : w₀ ∈ boxW) (hz : z ∈ region) :
    (b.view h w₀ z).IsSymm :=
  (q.symmetric _ hw _ (region_band (b.read_region hz))).pull _

lemma Sample.cd_view {ε : ℝ} {h : ℝ → Met} (q : b.Sample ε c₀ s₀ h)
    (hw : w₀ ∈ boxW) (hz : z ∈ region) :
    ContDiffAt ℝ (b.J+5 : ℕ) (b.view h w₀) z := by
  have hh := Neck.cd_tilt (g₀ := h) (x := w₀)
    (contDiffAt_const (c := b.C)) (contDiffAt_const (c := b.tilt))
    (band_ne (region_band hz)) (q.cd _ hw _ (region_band (b.read_region hz)))
  exact hh.comp z (contDiffAt_const.prodMk contDiffAt_id)

end

lemma boxW_small (hw : w₀ ∈ boxW) : |w₀| ≤ 1 := (abs_le.mpr hw).trans (by norm_num)

section
variable [Neck.API]

lemma model_sliced (hc : c₀ ∈ params) (hs : s₀ ∈ Icc 0 1) (hw : w₀ ∈ boxW)
    (hz : z ∈ region) :
    Sliced (b.model c₀ s₀ w₀ z) :=
  ((b.laws hc hs).regular (boxW_small hw) z (band_ne (region_band hz))).sliced

namespace Trial

variable {b} (q : b.Trial) (hw : w₀ ∈ interior boxW)

include hw in
lemma joint_sliced (hz : z ∈ region) :
    ∀ᶠ p in uf ×ˢ 𝓝 (w₀,z), @Sliced 4 _ ((@row b q p.1) p.2.1 p.2.2) := by
  refine (q.joint hw hz).tendsto.eventually_sliced
    (b.model_sliced q.cmem q.smem (interior_subset hw) hz) ?_
  have hm : ∀ᶠ p in 𝓝 (w₀,z), p.1 ∈ boxW ∧ p.2 ∈ region :=
    prod_mem_nhds (mem_interior_iff_mem_nhds.mp hw) (region_open.mem_nhds hz)
  filter_upwards [tendsto_fst.eventually q.sample, tendsto_snd.eventually hm] with _ hs h
  exact hs.symmetric_view h.1 h.2

end Trial

end

def core : Set (V 4) := interior (shell 0.1595 0.1805)

lemma core_open : IsOpen core := isOpen_interior

lemma core_sub : shell 0.16 0.18 ⊆ core :=
  fun _ hz => mem_interior_iff_mem_nhds.mpr ((continuous_rad.comp continuous_sp).continuousAt
    (Icc_mem_nhds (lt_of_lt_of_le (by norm_num) hz.1) (lt_of_le_of_lt hz.2 (by norm_num))))

lemma core_region' : shell 0.1595 0.1805 ⊆ region :=
  fun _ hz => ⟨lt_of_lt_of_le (by norm_num) hz.1, hz.2.trans_lt (by norm_num)⟩

lemma core_region : core ⊆ region := interior_subset.trans core_region'

lemma steady_setup [TubeAPI] {g : Met} {u v : ℝ} (hs : SteadyMetric g)
    (ht : Tube g u v {0}) : Setup g u v := by
  have hn (t : ℝ) : Tube g u v {t} := by
    rw [← hs (-t)]
    exact ht.shift (by simp)
  exact ⟨ht.inner_nonneg, ht.lt,
    fun x hx => (hn (x 0)).reg x ⟨rfl, hx.2⟩,
    fun h x hx => (hn (x 0)).inflow h x ⟨rfl, hx.2⟩,
    fun x hx => (hn (x 0)).outflow x ⟨rfl, hx.2⟩⟩

lemma steady_tx {g : Met} (hs : SteadyMetric g) (s t : ℝ) (x : V 3) :
    g (tx s x) = g (tx t x) := by
  have h := congrFun (hs (s-t)) (tx t x)
  rwa [shift, Sheet.tx_translate, add_sub_cancel] at h

namespace Trial

variable {b} (q : b.Trial) (hw : w₀ ∈ interior boxW)
    {w : Hy ℝ} (hn : Near (𝓝 w₀) w)

lemma steady (hm : Ev (w ∈ boxW)) : Ev (SteadyMetric (q.row w)) := by
  filter_upwards [q.sample, hm] with _ hs hm
  exact Neck.tilt_steady _ _ (hs.steady _ hm)

variable [Neck.API]
include hw hn

lemma core_sliced : Ev (∀ z ∈ core, Sliced (q.row w z)) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  obtain ⟨x, hx, hx'⟩ := (ring3_compact 0.1595 0.1805).exists_near (x := sp z)
    (hz.mono fun hz => show z ∈ shell 0.1595 0.1805 from interior_subset hz)
  have hz' : Near (𝓝 (tx 0 x)) (tx 0 (sp z)) :=
    ((Near.const _).prodMk hx').map_nhds (txCLE 3).continuous.continuousAt
  have hp := q.joint_sliced hw (core_region' ((shell_mem_tx 0 x).mpr hx))
  have hs : Ev (Sliced (q.row w (tx 0 (sp z)))) :=
    (tendsto_id.prodMk (hn.prodMk hz').tendsto).eventually hp
  filter_upwards [hs, q.steady (hn.mem (mem_interior_iff_mem_nhds.mp hw))] with _ hs ht
  rwa [steady_tx ht 0 (z 0), tx_sp] at hs

lemma limit [TubeAPI] :
    EdgeLimit uf (fun _ => q.row w) (q.ref w₀) L 0.16 0.18 b.J := by
  have seed := b.model_setup q.cmem q.smem (boxW_small (interior_subset hw))
  have hh := q.section_tends hw hn
  have hs := q.core_sliced hw hn
  refine ⟨seed, ?_, _, core_open, core_sub, fun _ hz => hh _ (core_region hz),
    fun _ hz => b.model_sliced q.cmem q.smem (interior_subset hw) (core_region hz), hs⟩
  have hm := hn.mem (mem_interior_iff_mem_nhds.mp hw)
  have hr : Ev (Tube (q.row w) 0.16 0.18 {0}) := by
    refine (seed.setup.mono (subset_univ _)).persists isCompact_singleton
      (hh.tendstoLocallyUniformlyOn.mono (fun _ h => region_shell h.2)) ?_
    filter_upwards [q.sample, hm, hs] with _ hq hm hs
    intro z hz
    refine ⟨(hq.cd_view hm (region_shell hz.2)).of_le ?_,
      Filter.mem_of_superset (core_open.mem_nhds (core_sub hz.2)) (fun _ hy => hs _ hy)⟩
    exact_mod_cast show 2 ≤ b.J+5 by omega
  filter_upwards [q.sample, hm, q.steady hm, hr] with _ hq hm hs hr
  exact ⟨L_pos, hs L, seed.inner, steady_setup hs hr, b.large,
    fun _ hz => hq.cd_view hm (region_shell hz)⟩

end Trial

/-! ## Trial around the tangent model -/

lemma boxW_zero : 0 ∈ interior boxW := by
  rw [boxW, interior_Icc]; constructor <;> norm_num

namespace Trial

variable {b} (q : b.Trial)

def pin : Phase := (b.n q.c₀).pin b.C q.s₀

variable [Neck.API]

lemma laws : (b.n q.c₀).Laws b.δ b.crease b.J b.C b.tilt q.s₀ :=
  b.laws q.cmem q.smem

lemma family_zero (hz : z ∈ region) : FamilyAt 2 q.ref (0,z) where
  cd := (q.joint boxW_zero hz).contDiffAt.of_le
    (by exact_mod_cast show 2 ≤ b.J+5 by omega)
  sliced_near := Filter.mem_of_superset (prod_mem_nhds
    (mem_interior_iff_mem_nhds.mp boxW_zero) (region_open.mem_nhds hz))
      fun _ h => b.model_sliced q.cmem q.smem h.1 h.2

variable (hs : q.s₀ = 1)
include hs

omit [Neck.API] in
lemma axis_pin : q.pin = (Neck.center, Neck.north) := by rw [pin, hs, Neck.pin_one]

lemma tangent : Pin.Tangency (q.ref 0) L b.small.K q.pin := q.laws.tangency hs L_pos

lemma axis (t w : ℝ) :
    bil (q.ref w (tx t Neck.center)) (tx 1 0) (tx 1 0) = 2*w := by
  have h : SteadyMetric (q.ref w) := Neck.model_steady _ _ _ _ _
  rw [steady_tx h t 0]
  exact (q.laws.axis w).trans (by rw [hs]; ring)

lemma axis_deriv (t : ℝ) :
    bil (varMet q.ref 0 1 (tx t Neck.center)) (tx 1 0) (tx 1 0) = 2 := by
  let z := tx t Neck.center
  have hh : DifferentiableAt ℝ (fun w => q.ref w z) 0 :=
    ((q.family_zero (region_shell ((shell_mem_tx t _).mpr center_narrow))).cd.differentiableAt
      (by decide)).comp (f := fun x : ℝ => (x,z)) 0
        (differentiableAt_id.prodMk (differentiableAt_const z))
  have hd := hasDerivAt_const (0 : ℝ) (tx 1 (0 : V 3))
  have hb := hh.hasFDerivAt.hasDerivAt.bil hd hd
  rw [show (fun w => bil (q.ref w z) (tx 1 0) (tx 1 0)) = _ from funext (q.axis hs t)] at hb
  have hu := hb.unique ((hasDerivAt_id (0:ℝ)).const_mul 2)
  simpa [bil, varMet] using hu

lemma warmer : Pin.Warmer q.ref 0 L q.pin := by
  intro t _
  have hp (u : ℝ) : (ray (q.ref 0) 0 q.pin u).1 = Neck.center :=
    (congrArg Prod.fst (q.laws.fixed u)).trans (congrArg Prod.fst (q.axis_pin hs))
  have hd := ((q.tangent hs).goes t).base_deriv
  have he : (fun u => tx u (ray (q.ref 0) 0 q.pin u).1) = (fun u => tx u Neck.center) := by
    funext; rw [hp]
  rw [he] at hd
  dsimp only [event]
  rw [hd.unique ((hasDerivAt_id t).tx (hasDerivAt_const t Neck.center)), hp, q.axis_deriv hs]
  exact two_pos

lemma ev_deriv [Pin.DeviceAPI] {D : Pin.Device}
    (hd : D.Centered (q.ref 0) L (Pin.cage b.small.K) q.pin)
    {w : Hy ℝ} (hn : Near (𝓝 0) w) :
    Ev (deriv (fun r => D.read (q.row r) L) w < 0) := by
  have hu : interior (Pin.cage b.small.K) ⊆ region :=
    interior_subset.trans (b.small_pinZone.sub.trans region_shell)
  have hf (z) (hz : z ∈ _) := q.family_zero (hu hz)
  have hd₀ := hd.deriv_neg L_pos hf (q.warmer hs)
  have ht := hd.tends_shot (g := q.ref) (gi := @q.row)
    (P := fun _ => L) (k := fun _ => 1) (n := 1) le_rfl
    (fun z hz => (hf z hz).sliced_near)
    (fun _ hz => q.joint_sliced boxW_zero (hu hz))
    (fun _ hz => (q.joint boxW_zero (hu hz)).of_le (by
      rw [Nat.cast_one]; exact_mod_cast show 1+1 ≤ b.J+5 by omega))
    tendsCAt_fixed tendsCAt_fixed
  rw [Nat.cast_one] at ht
  have h' := ((ht.snd.tendsto_fderiv le_rfl).comp
    (tendsto_id.prodMk hn.tendsto))
  have hc : Continuous (fun f : ℝ →L[ℝ] ℝ => f 1) := by fun_prop
  exact (hc.continuousAt.tendsto.comp h').eventually (gt_mem_nhds hd₀)

end Trial

/-! A gauge: signs have intrinsic meaning, so the profile witnessing the
gauge needn't be chosen continuously as other row parameters vary. -/

structure Dial (g : Met) (d : ℝ) : Prop where
  pos : 0 < d → ∃ e, Pin.Split g L b.small.K e
  zero : d = 0 → b.small.Level g
  neg : d < 0 → b.small.Free g
  upper : ∀ e, Pin.Split g L b.small.K e → Upper g b.small.K e ∧ b.small.Left g

namespace Dial

variable {b} {g : Met} {d : ℝ} (h : b.Dial g d) {e : Phase}
include h

lemma left (hpos : 0 < d) : b.small.Left g := by
  obtain ⟨_, he⟩ := h.pos hpos
  exact (h.upper _ he).2

lemma nonneg (hu : Pin.Up g L b.small.K e) : 0 ≤ d :=
  le_of_not_gt fun hn => h.neg hn ⟨_, hu.toTrapped⟩

lemma neutral (ht : Pin.Tangency g L b.small.K e) : d = 0 :=
  le_antisymm (le_of_not_gt fun hp => (h.pos hp).elim fun _ => ht.not_split) (h.nonneg ht.toUp)

lemma split (hu : Pin.Up g L b.small.K e) (hm : mult g 0 e L < 1) :
    0 < d ∧ Pin.Split g L b.small.K e := by
  rcases (h.nonneg hu).eq_or_lt with h0|hp
  · obtain ⟨_, ht⟩ := (h.zero h0.symm).tangent
    obtain rfl := ht.uniq _ hu.toTrapped
    exact (hm.ne ht.neutral).elim
  obtain ⟨_, hs⟩ := h.pos hp
  obtain rfl := hs.uniq _ hu
  exact ⟨hp, hs⟩

lemma warm (hs : ∃ e, Pin.Split g L b.small.K e) : 0 < d := by
  obtain ⟨_, hs⟩ := hs
  exact (h.split hs.toUp hs.lt).1

lemma cold (hc : Pin.Clear g L b.small.K) : d < 0 := by
  apply lt_of_not_ge
  intro h0
  rcases h0.eq_or_lt with h0|hp
  · obtain ⟨_, ht⟩ := (h.zero h0.symm).tangent
    exact ht.not_clear hc
  · obtain ⟨_, hs⟩ := h.pos hp
    exact hs.not_clear hc

end Dial

structure Gauge (ρ : ℝ) (g : ℝ → Met) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc (-ρ) ρ)
  anti : StrictAntiOn f (Icc (-ρ) ρ)
  dial : ∀ w ∈ Icc (-ρ) ρ, b.Dial (g w) (f w)

namespace Gauge

variable {b} {ρ : ℝ} {g : ℝ → Met} {f : ℝ → ℝ}

lemma of_deriv (h : ∀ w ∈ Icc (-ρ) ρ, b.Dial (g w) (f w) ∧ deriv f w < 0) :
    b.Gauge ρ g f := by
  have hc : ContinuousOn f (Icc (-ρ) ρ) := fun x hx =>
    (differentiableAt_of_deriv_ne_zero (h x hx).2.ne).continuousAt.continuousWithinAt
  exact ⟨hc, strictAntiOn_of_deriv_neg (convex_Icc ..) hc
    (fun x hx => (h x (interior_subset hx)).2), fun x hx => (h x hx).1⟩

lemma trigger (h : b.Gauge ρ g f) (hρ : 0 < ρ) (hp : 0 < f (-ρ)) (hn : f ρ < 0) :
    ∃ t, b.small.Trigger ρ g t := by
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' (neg_le_self hρ.le) h.cont ⟨hn,hp⟩
  have ht' := Ioo_subset_Icc_self ht
  refine ⟨t, ht, fun w hw => ?_, (h.dial t ht').zero he, fun w hw => ?_⟩
  · have hw' : w ∈ Icc (-ρ) ρ := ⟨hw.1, (hw.2.trans ht.2).le⟩
    exact (h.dial _ hw').left (he ▸ h.anti hw' ht' hw.2)
  · have hw' : w ∈ Icc (-ρ) ρ := ⟨(ht.1.trans hw.1).le, hw.2⟩
    exact (h.dial _ hw').neg (he ▸ h.anti ht' hw' hw.1)

end Gauge

/-- Endpoint and turning-point tests; with gauge these suffice. -/
structure Test (ρ s : ℝ) (g : ℝ → Met) : Prop where
  setup : ∀ w ∈ Icc (-ρ) ρ, Setup (g w) b.small.a b.small.b
  lead : s ≤ 1 - ρ → b.small.Lead (g 0)
  low : 1 - ρ ≤ s → ∃ e, Pin.Split (g (-ρ)) L b.small.K e
  high : s = 1 → Pin.Clear (g ρ) L b.small.K
  turn : s = 1 - ρ → ∃ e, Pin.Split (g 0) L b.small.K e ∧
    ∃ t, (Lor.ofSlice (g 0)).Chron (shell 0.16 0.18) (tx 0 e.1) (tx t Neck.center)

/-- Detuning window on which gauges always exist on the required lines. -/
structure Window (ρ : ℝ) : Prop where
  radius : ρ ∈ Ioo 0 0.5
  width : ρ < b.W
  gauge {c s h} : b.Sample ρ c s h → 1 - ρ ≤ s → ∃ f, b.Gauge ρ (b.view h) f

namespace Window

variable {b} {ρ : ℝ} (u : b.Window ρ)
include u

lemma pos : 0 < ρ := u.radius.1

lemma zero : 0 ∈ Icc (-ρ) ρ := ⟨neg_nonpos.mpr u.pos.le, u.pos.le⟩

lemma low : -ρ ∈ Icc (-ρ) ρ := ⟨le_rfl, neg_le_self u.pos.le⟩

lemma high : ρ ∈ Icc (-ρ) ρ := ⟨u.low.2, le_rfl⟩

lemma turn : 1 - ρ < 1 := sub_lt_self _ u.pos

lemma line {h : ℝ → Met} (hs : b.Sample ρ c₀ s₀ h) (t : b.Test ρ s₀ (b.view h)) :
    b.small.Line ρ s₀ (b.view h) where
  setup := t.setup
  lead := t.lead
  hand he _ := by
    obtain ⟨_, hf⟩ := u.gauge hs he.ge
    obtain ⟨_, hp, hh⟩ := t.turn he
    exact ⟨_, ((hf.dial _ u.zero).upper _ hp).1, hh⟩
  turn he _ hw := by
    obtain ⟨_, hf⟩ := u.gauge hs he.ge
    obtain ⟨_, hp, -⟩ := t.turn he
    have h0 := (hf.dial _ u.zero).warm ⟨_, hp⟩
    exact (hf.dial _ ⟨hw.1, hw.2.trans u.zero.2⟩).left
      (h0.trans_le (hf.anti.antitoneOn ⟨hw.1, hw.2.trans u.zero.2⟩ u.zero hw.2))
  low he := by
    obtain ⟨_, hf⟩ := u.gauge hs he
    exact (hf.dial _ u.low).left ((hf.dial _ u.low).warm (t.low he))
  center he := by
    have he' := u.turn.le.trans he.ge
    obtain ⟨_, hf⟩ := u.gauge hs he'
    exact hf.trigger u.pos ((hf.dial _ u.low).warm (t.low he'))
      ((hf.dial _ u.high).cold (t.high he))

lemma box (hw : w₀ ∈ Icc (-ρ) ρ) : w₀ ∈ interior boxW := by
  rw [boxW, interior_Icc]
  have h : ρ < 0.8 := u.radius.2.trans (by norm_num)
  exact ⟨(neg_lt_neg h).trans_le hw.1, hw.2.trans_lt h⟩

end Window

lemma Sample.mono {b : Batch} {h : ℝ → Met} {ε ε' : ℝ} (q : b.Sample ε c₀ s₀ h) (he : ε ≤ ε') :
    b.Sample ε' c₀ s₀ h :=
  { q with error := fun _ hw _ hz _ hi => (q.error _ hw _ hz _ hi).trans he }

/-- Uniformize a conclusion by testing on trials with arbitrarily small error. -/
lemma extract (P : ℝ → ℝ → (ℝ → Met) → Prop)
    (ok : ∀ q : b.Trial, Ev (P q.ε q.s q.row))
    {a : ℝ} (ha : 0 < a) :
    ∃ ε ∈ Ioo 0 a, ∀ c s h, b.Sample ε c s h → P ε s (b.view h) := by
  obtain ⟨ε, he⟩ := exists_near (𝓝[>] (0 : ℝ))
  have h : Ev (∀ c s h, b.Sample ε c s h → P ε s (b.view h)) := by
    refine ev_forall.mpr fun c => ev_forall.mpr fun s =>
      ev_forall.mpr fun h => ev_imp.mpr fun q => ?_
    obtain ⟨_, -, hc⟩ := isCompact_Icc.exists_near (x := c) (q.mono fun q => q.coord)
    obtain ⟨_, -, hs⟩ := isCompact_Icc.exists_near (x := s) (q.mono fun q => q.steering)
    exact ok ⟨_, _, _, _, _, _, q, he.of_within, hc, hs⟩
  obtain ⟨_, hm, ht⟩ := ((he.mem (Ioo_mem_nhdsGT ha)).and h).exists
  exact ⟨_, hm, ht⟩

lemma dial [EdgeFacts] {g : Met} {D : Pin.Device}
    (hs : SteadyMetric g) (hd : D.Signed g L b.small.K)
    (hg : EGood g L 0.16 0.18 b.crease b.J b.small.K (Neck.locus b.δ))
    (hh : ∀ e, Pin.Root g L b.small.K e → Pin.HyperSide g L e) :
    b.Dial g (D.read g L) where
  pos hp := (hd.pos hp).imp fun _ h => h.split
  zero hz := ⟨hg, _, hd.zero hz⟩
  neg := hd.neg
  upper e he := by
    let := Pin.roots_api
    have hu : Upper g b.small.K e :=
      ⟨hg.crossing.fixed_of_stationary he.toUp hs, he.toUp, he.enclosed, he.lt, hh e he.toRoot,
        fun _ _ => he.uniq _⟩
    refine ⟨hu, fun hc => ?_, _, hu⟩
    change b.crease = false at hc
    rw [hc] at hg
    exact hg.strictEdge_of_split L_pos (hs _) he

variable [Neck.API]

namespace Trial

variable {b} (q : b.Trial)

lemma up : Pin.Up (q.ref 0) L b.small.K q.pin := q.laws.up L_pos

lemma good (hs : q.s₀ = 1) :
    EGood (q.ref 0) L 0.16 0.18 b.crease b.J b.small.K (Neck.locus b.δ) where
  crossing := .inr (.inr ⟨_, q.tangent hs⟩)
  north _ hu := (q.tangent hs).uniq _ hu.toTrapped ▸ q.laws.north hs
  localized _ hu := by
    obtain rfl := (q.tangent hs).uniq _ hu.toTrapped
    refine ⟨hu.unit, fun _ => ⟨hu.goes _, fun t _ => (Pin.cage_tx ..).mpr ?_⟩⟩
    have hf : pRay (q.ref 0) 0 q.pin t = q.pin := q.laws.fixed t
    change (pRay (q.ref 0) 0 q.pin t).1 ∈ _
    rw [hf, q.axis_pin hs]
    exact Neck.center_mem_interior_locus (b.fam.valid _ q.cmem).radius.1
  bounds _ _ hc _ _ := Ioo_subset_Ioo (by norm_num) le_rfl ((q.laws.north hs hc).bounds ..)

variable [Pin.SignAPI]
variable [EdgeFacts] [Lor.PathTheory] [ReachAPI] [Sheet.RayAPI]
    [Sheet.TransferAPI] [Sheet.DynamicsAPI] [Sheet.BridgeAPI]
    [Pin.WrapAPI] [TubeAPI]

lemma ev_dial (hs : q.s₀ = 1) {D : Pin.Device}
    (hd : D.Centered (q.ref 0) L (Pin.cage b.small.K) q.pin)
    {w : Hy ℝ} (hn : Near (𝓝 0) w) :
    Ev (b.Dial (q.row w) (D.read (q.row w) L)) := by
  have h := q.limit boxW_zero hn
  have hK := b.small_pinZone
  obtain ⟨_, hU, hp⟩ := h.plus
  have ht := q.tangent hs
  have hd' := Pin.SignAPI.signed hd (h.seed.pin hK) ht
    (h.setup.mono fun _ hs => hs.pin hK) tendsto_const_nhds (hK.sub.trans hU) hp
  have hs' := q.steady (hn.mem (mem_interior_iff_mem_nhds.mp boxW_zero))
  filter_upwards [hs', hd', h.absolute.good hK (q.good hs), (h.wrapped hK ht).wrap.hyper]
    with _ hs hd hg hh
  exact b.dial hs hd hg hh

lemma ev_gauge [Pin.DeviceAPI] :
    Ev (1 - q.ε ≤ q.s → ∃ f, b.Gauge q.ε q.row f) := by
  refine ev_imp.mpr fun hs' => ?_
  have hs : q.s₀ = 1 := le_antisymm q.smem.2 (by
    simpa using ((Near.const 1).sub q.tiny).le q.steer hs')
  obtain ⟨D, hd⟩ := (q.tangent hs).device
  let f : Hy (ℝ → ℝ) := fun w => D.read (q.row w) L
  have h : Ev (∀ w ∈ Icc (-q.ε) q.ε, b.Dial (q.row w) (f w) ∧ deriv f w < 0) := by
    refine ev_forall.mpr fun w => ev_imp.mpr fun hw => ?_
    have hlo := q.tiny.neg
    rw [neg_zero] at hlo
    have hn : Near (𝓝 0) w :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo.tendsto q.tiny.tendsto
        (hw.mono fun h => h.1) (hw.mono fun h => h.2)
    exact (q.ev_dial hs hd hn).and (q.ev_deriv hs hd hn)
  exact h.mono fun h => ⟨_, Gauge.of_deriv h⟩

end Trial

namespace Trial

variable {b} (q : b.Trial)

lemma vertical (hs : q.s₀ < 1) :
    Ev (Vertical (q.row 0) Neck.center) := by
  have hz := region_shell ((shell_mem_tx 0 _).mpr center_narrow)
  have hn := (q.section_tends boxW_zero (.const _) _ hz).near (.const _)
  have hb := (q.laws.vertical hs 0).1
  have ht := (hn.tendsto.bil tendsto_const_nhds tendsto_const_nhds).eventually (gt_mem_nhds hb)
  filter_upwards [ht, q.steady (ev_const.mpr (interior_subset boxW_zero))] with _ ht hs'
  refine ⟨narrow center_narrow, fun t => ⟨?_, (q.laws.vertical hs 0).2⟩⟩
  rw [steady_tx hs' t 0]
  exact ht

variable {ρ : ℝ} (u : b.Window ρ)
include u

omit [Neck.API] in
lemma ideal (hs : 1 - ρ ≤ q.s₀) :
    ∃ f, b.Gauge ρ q.ref f :=
  u.gauge (b.ideal_sample q.cmem q.smem u.pos.le) hs

variable [TubeAPI]

lemma low :
    Ev (1 - ρ ≤ q.s → ∃ e, Pin.Split (q.row (-ρ)) L b.small.K e) := by
  refine ev_imp.mpr fun hs => ?_
  obtain ⟨_, hf⟩ := q.ideal u ((Near.const _).le q.steer hs)
  have h0 := (hf.dial _ u.zero).nonneg q.up
  obtain ⟨_, ht⟩ := (hf.dial _ u.low).pos (h0.trans_lt
    (hf.anti u.low u.zero (neg_lt_zero.mpr u.pos)))
  exact (q.limit (u.box u.low) (.const _)).split b.small_pinZone ht

lemma high :
    Ev (q.s = 1 → Pin.Clear (q.row ρ) L b.small.K) := by
  refine ev_imp.mpr fun hs => ?_
  have hs₀ := q.steer.eq_of_const hs
  obtain ⟨_, hf⟩ := q.ideal u (u.turn.le.trans hs₀.ge)
  have h0 := (hf.dial _ u.zero).neutral (q.tangent hs₀)
  have hn := (hf.dial _ u.high).neg ((hf.anti u.zero u.high u.pos).trans_eq h0)
  apply (q.limit (u.box u.high) (.const _)).clear b.small_pinZone
  rintro ⟨_, hu⟩
  exact hn ⟨_, hu.toTrapped⟩

lemma turn [Lor.PathTheory] :
    Ev (q.s = 1 - ρ → ∃ e, Pin.Split (q.row 0) L b.small.K e ∧
      ∃ t, (Lor.ofSlice (q.row 0)).Chron (shell 0.16 0.18) (tx 0 e.1) (tx t Neck.center)) := by
  refine ev_imp.mpr fun hs => ?_
  have hs₀ := q.steer.eq_of_const hs
  have hlt := hs₀.trans_lt u.turn
  obtain ⟨_, hf⟩ := q.ideal u hs₀.ge
  obtain ⟨-, he⟩ := (hf.dial _ u.zero).split q.up (q.laws.mult_lt hlt _ L_pos)
  have h := q.limit boxW_zero (.const _)
  obtain ⟨e, he'⟩ := ev_exists.mp (h.split b.small_pinZone he)
  obtain ⟨_, hu, hn⟩ := h.upper_limit b.small_pinZone (he'.mono fun he => he.toUp)
  obtain rfl := he.uniq _ hu
  obtain ⟨_, ht⟩ := q.laws.sends hlt
  have ht' : Near (𝓝 (tx 0 q.pin.1)) (tx 0 e.1) :=
    ((Near.const _).prodMk hn.fst).map_nhds (txCLE 3).continuous.continuousAt
  have hh := q.section_tends boxW_zero (.const _)
  have hh' := hh.tendstoLocallyUniformlyOn.mono (interior_subset.trans region_shell)
  have hb := TubeAPI.chron_open isOpen_interior
    (fun z hz => ((hh z (region_shell
      (interior_subset hz))).contDiffAt.continuousAt).continuousWithinAt)
    hh' ht ht'.tendsto tendsto_const_nhds
  filter_upwards [he', hb] with _ he hb
  exact ⟨_, he, _, hb.mono interior_subset⟩

variable [EdgeFacts] [Lor.PathTheory] [ReachAPI] [Sheet.RayAPI]
    [Sheet.TransferAPI] [Sheet.DynamicsAPI] [Sheet.BridgeAPI] [Pin.WrapAPI]

lemma lead :
    Ev (q.s ≤ 1 - ρ → b.small.Lead (q.row 0)) := by
  refine ev_imp.mpr fun hs => ?_
  have hs' := (q.steer.le (.const _) hs).trans_lt u.turn
  have he : Ev (b.crease = false → StrictEdge (q.row 0) 0.16 0.18 b.J) := by
    refine ev_imp.mpr fun hc => ?_
    exact ((q.limit boxW_zero (.const _)).absolute.strict
      (q.laws.strict hs' (ev_const.mp hc))).1
  filter_upwards [he, q.vertical hs'] with _ hs hv
  exact ⟨hs, fun _ => hv⟩

lemma test :
    Ev (b.Test ρ q.s q.row) := by
  have hs : Ev (∀ w ∈ Icc (-ρ) ρ, Setup (q.row w) 0.16 0.18) := by
    refine ev_forall.mpr fun w => ev_imp.mpr fun hw => ?_
    obtain ⟨_, hw, hn⟩ := isCompact_Icc.exists_near hw
    exact (q.limit (u.box hw) hn).setup.mono fun _ h => h.setup
  filter_upwards [hs, q.lead u, q.low u, q.high u, q.turn u] with _ hs ha hb hc ht
  exact ⟨hs, ha, hb, hc, ht⟩

end Trial

variable [Pin.DeviceAPI] [Pin.SignAPI]
variable [EdgeFacts] [Lor.PathTheory] [ReachAPI] [Sheet.RayAPI]
    [Sheet.TransferAPI] [Sheet.DynamicsAPI] [Sheet.BridgeAPI]
    [Pin.WrapAPI] [TubeAPI]

/-- Fix window by testing with infinitesimal window-and-error around ideal tangency;
then fix error by testing with infinitesimal error. -/
lemma chart :
    ∃ ε ρ, 0 < ε ∧ b.Chart ε ρ := by
  obtain ⟨ρ, hr, hg⟩ := b.extract (fun ρ s g => 1 - ρ ≤ s → ∃ f, b.Gauge ρ g f)
    (fun q => q.ev_gauge) (lt_min (by norm_num : (0:ℝ) < 0.5) b.width)
  have u : b.Window ρ :=
    ⟨⟨hr.1, (lt_min_iff.mp hr.2).1⟩, (lt_min_iff.mp hr.2).2, hg _ _ _⟩
  obtain ⟨ε, he, ht⟩ := b.extract (fun _ => b.Test ρ) (fun q => q.test u) u.pos
  exact ⟨ε, ρ, he.1, u.radius, u.width,
    fun hs => u.line (hs.mono he.2.le) (ht _ _ _ hs)⟩

end Batch

variable [Neck.API] [Clock.API] [Pin.DeviceAPI] [Pin.SignAPI]
variable [EdgeFacts] [Lor.PathTheory] [ReachAPI] [Sheet.RayAPI]
    [Sheet.TransferAPI] [Sheet.DynamicsAPI] [Sheet.BridgeAPI]
    [Pin.WrapAPI] [TubeAPI]

theorem schedule_api : ScheduleAPI where
  tolerance h hJ hC hW := by
    obtain ⟨_, _, he, hu⟩ := Batch.chart ⟨_, _, _, _, _, _, _, h, hJ, hC, hW⟩
    exact ⟨_, he, fun _ _ => hu.schedule⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Tuning.schedule_api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Tuning
