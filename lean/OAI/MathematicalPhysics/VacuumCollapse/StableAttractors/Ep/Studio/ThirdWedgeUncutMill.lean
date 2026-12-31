module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutOffers
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Assembly on input/output plots; the feedback estimate

A mill runs the ribbon tape construction given plots of loom data and incoming
data on a common set of marked parameter values. It *fills* if the same plot of
ribbon fields can be used to give full reels at all marked values. This is a
convenient unit for assembly in parameter-dependent problems; e.g.,
* given a small change of slow draft and knob, producing a mill along the
  segment filling with prescribed endpoints gives sharp control on the
  difference of outputs — in particular the small-Lipschitz estimate for the
  slow force, used for the coupling;
* to vary a single solution we need only fill at a single point (retarded
  problem).

To hit prescribed fields at an endpoint, we use approximate uniqueness of the inner
graph to add small corrections to a plot supplied by inner existence.
Specifically they are made out of differences of graph solutions; once
lifted as constant plots these are still differences of graph solutions.

* `Mill`: basic setup; `patch`: adjust a plot to hit given fields.
* `Link`: filling along a path and difference estimates.
* `Recorded`: periodicity.
* Making the requests: `StudioOK.linked`, using bidding and loom geometry.
* `StudioOK.engines` plugs into the coupling argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance EvRW

open Ribbon ER Wedge
open scoped Accelerate FastAdditive

variable [Epoch]

/-- Input stage of a reel: plots with `n` parameters and common reed data,
not yet focused at a particular parameter. -/
structure Mill (n : ℕ) where
  R : ℋ ℝ
  L : ℋ (X n → Loom)
  pc : ℋ (ℝ → X n)
  seed : ℋ (Kit.Lens → X n → Seed)
  inc : ℋ (Kit.Lens → X n → Incoming)

variable {n : ℕ}

/-- The complementary data: plots of ribbon fields. -/
abbrev Fabric (n : ℕ) := Kit.Lens → X n → Fields

namespace Mill

variable (m : Mill n)

def reel (p : ℋ (X n)) (Q : ℋ (Fabric n)) : Reel n where
  R := m.R
  L _ := m.L
  pc _ := m.pc
  seed := m.seed
  inc := m.inc
  p := p
  Q := Q

def reed (p : ℋ (X n)) : Reed n := ⟨m.L, p, m.R, m.pc⟩
def test (i : ℋ Kit.Lens) := (m.reed 0).test (rail i)
def tube : ℋ (Kit.Lens → X n → Tube) :=
  fun i p => (rail i).build (m.L p) (m.seed i p)

/-- Resulting plot of noise in aligned coordinates. -/
def output (Q : ℋ (Fabric n)) : ℋ (X n → TenF) :=
  fun q => (m.reel 0 Q).noise q ∘ (m.L q).chart

/-- Resulting plot of waves in lab coordinates. -/
def signal (Q : ℋ (Fabric n)) : ℋ (X n → TenF) := (m.reel 0 Q).waves

/-- Mill fit at parameter `p`: in particular giving reel readiness. -/
structure Ready (p : ℋ (X n)) : Prop extends ReedFit (m.reed p) where
  loaded {i : ℋ Kit.Lens} (h : Ev i.Ok) : (m.reed p).Loaded (rail i) (m.seed i)
  incoming {i : ℋ Kit.Lens} (h : Ev i.Ok) : (m.test i).IncomingOK p (m.inc i)

/-- Ready, with `Q` providing solutions. -/
structure Filled (p : ℋ (X n)) (Q : ℋ (Fabric n)) : Prop extends m.Ready p where
  graph {i : ℋ Kit.Lens} (h : Ev i.Ok) : (m.test i).Graph p (m.tube i) (m.inc i) (Q i)

variable {m} {p : ℋ (X n)} {Q : ℋ (Fabric n)} {i : ℋ Kit.Lens}

theorem Ready.center (h : m.Ready p) (Q : ℋ (Fabric n)) :
    (m.reel p Q).Center m.L m.pc :=
  ⟨h.pose, fun _ => .all rfl⟩

theorem paid (m : Mill n) (p : ℋ (X n)) (Q : ℋ (Fabric n)) (x : ℋ (X 4)) :
    (m.reel p Q).Paid m.pc x :=
  fun _ _ _ _ => Gauge.Dom.refl

theorem Ready.product (h : m.Ready p) (gw : Workshop) (hi : Ev i.Ok) :
    (m.reed p).InnerProduct (rail i) (m.seed i) :=
  gw.inner hi (h.inner hi) (h.loaded hi)

theorem Ready.valid (h : m.Ready p) (gw : Workshop) (hi : Ev i.Ok) :
    (m.test i).Valid :=
  (h.product gw hi).test

theorem Ready.reel (h : m.Ready p) (Q : ℋ (Fabric n)) : (m.reel p Q).Ready :=
  ⟨⟨h.count, h.cap, h.inner, h.loaded⟩, h.incoming⟩

theorem Filled.full (h : m.Filled p Q) : (m.reel p Q).Full :=
  ⟨h.reel Q, h.graph⟩

theorem Filled.support (h : m.Filled p Q) (g : Reels) :
    (m.reel p Q).Support m.L :=
  g.support h.full.toValid (h.center Q)

theorem Filled.ledger (h : m.Filled p Q) (g : Reels) :
    (m.reel p Q).Ledger m.L m.pc :=
  g.ledger h.full (h.center Q)

theorem Filled.output (h : m.Filled p Q) (g : Reels) :
    SplitsPlot K.g (roll m.R).slow ⊤ nTail (fun _ => Reel.gain) m.pc (m.output Q) 0 p :=
  fun _ => (h.ledger g).noise (paid ..)

/-- Low order everywhere; all orders on the sky. -/
theorem Filled.signal [Climate] [Ladder] (h : m.Filled p Q) (g : Reels)
    {c : ℕ∞} {z : ℋ (X 4)} (hc : c ≤ kRem ∨ Sky z) :
    K.g.Sym c (Function.uncurry (m.signal Q)) (p, z)
      (Sum.elim (Reel.speed • m.pc (z 0)) (fun _ => Reel.speed)) Reel.gain Mask.simple.left := by
  have clear : ClearAll m.R (m.L p).pose :=
    ⟨fun t => ⟨Modest.of_R h.cap, (h.pose t).onFiber⟩⟩
  let w : ℋ (X 4) := Source.unchart (m.L p).pose z
  have e : Ev ((m.L p).chart w = z) := clear.right.mono fun hi => hi z
  have a := (h.ledger g).waves (x := w) (paid ..)
  evrw [← e]
  rcases hc with hc | hc
  · exact a.lab_low.lower hc
  · exact (a.macro_lab (hc.inland (clear.at_ _)).lo.norm).lower le_top

variable (m)

def record (s : ℋ (Set (X n))) : ℋ (Fabric n) :=
  fun i => Studio.record i m.R m.pc s (m.tube i) (m.inc i)

/-- Automatic filling by selection (works when ready on whole indicated set). -/
theorem filled_record (gw : Workshop) {s : ℋ (Set (X n))}
    (hs : ∀ p : ℋ (X n), Ev (p ∈ s) → m.Ready p) (hp : Ev (p ∈ s)) :
    m.Filled p (m.record s) :=
  ⟨hs p hp, fun hi => Test.graph_selector ((hs p hp).valid gw hi)
    (fun q hq => ⟨((hs q hq).product gw hi).geometry, (hs q hq).incoming hi⟩) hp⟩

end Mill

/-- Data of `Pick` as a mill without plot parameters. `rollup` for its fields. -/
def raw (k : ℋ Knob) (x : ℋ Draft) : Mill 0 where
  R := RI
  L _ := loom x
  pc := 1
  seed i _ := seed k x i
  inc i _ := inc k x i

def rollup (k : ℋ Knob) (x : ℋ Draft) : ℋ (Fabric 0) :=
  fun i _ => fields k x i

abbrev RawFilled (k : ℋ Knob) (x : ℋ Draft) := (raw k x).Filled 0 (rollup k x)

variable {k : ℋ Knob} {x : ℋ Draft}

theorem raw_filled (gw : Workshop) (h : (raw k x).Ready 0) : RawFilled k x := by
  have r : (rollup k x : ℋ (Fabric 0)) =
      ((raw k x).record {0} : ℋ (Fabric 0)) := by
    funext _ i p; rw [Subsingleton.elim p 0]; rfl
  unfold RawFilled
  rw [r]
  refine (raw k x).filled_record gw (fun p _ => ?_) (.all (Set.mem_singleton _))
  rw [Subsingleton.elim (p : ℋ (X 0)) (0 : ℋ (X 0))]
  exact h

/-! ## Patching through prescribed data -/

namespace Mill
variable (m : Mill n)

/-- Input plots give data of `raw k x` at parameter `p`. -/
structure Visits (p : ℋ (X n)) (k : ℋ Knob) (x : ℋ Draft) : Prop where
  loom : Ev (m.L p = Studio.loom x)
  seed : Ev (∀ i, m.seed i p = Studio.seed k x i)
  inc : Ev (∀ i, m.inc i p = Studio.inc k x i)

/-- Also the fields at `p` are those of `raw k x`. -/
structure Hits (p : ℋ (X n)) (Q : ℋ (Fabric n)) (k : ℋ Knob) (x : ℋ Draft) : Prop
    extends m.Visits p k x where
  fields : Ev (∀ i, Q i p = Studio.fields k x i)

variable {m} {p : ℋ (X n)} {Q : ℋ (Fabric n)}

theorem Visits.tube (h : m.Visits p k x) :
    Ev (∀ i, m.tube i p = Studio.tube k x i) := by
  evt [h.loom, h.seed] with a b
  intro i
  exact congrArg₂ (rail i).build a (b i)

theorem Hits.output (h : m.Hits p Q k x) : Ev (m.output Q p = noise k x) := by
  evt [h.loom, h.tube, h.fields] with a b c
  exact congrArg₂ (fun g L => g ∘ Loom.chart L)
    (congrArg₂ album.noise (funext b) (funext c)) a

theorem Hits.signal (h : m.Hits p Q k x) : Ev (m.signal Q p = waves k x) := by
  evt [h.tube, h.fields] with b c
  exact congrFun (congrArg₂ album.waves (funext b) (funext c)) 0

theorem Ready.raise (h : m.Ready p) : K.g.Dom RI m.R := by
  apply Gauge.Dom.of_le
  evt [h.cap] with hc
  rw [Real.norm_of_nonneg (show 0 ≤ RI from Real.rpow_nonneg H.pos.le σI)]
  exact hc.1.trans (le_abs_self _)

theorem staticSlice {d : ℕ} {r : Mill d} (hr : K.g.Dom m.R r.R) (p : ℋ (X n)) (i : ℋ Kit.Lens) :
    (m.test i).Slice (r.test i) (fun _ : X d => p) (fun _ => none) := by
  refine ⟨rfl, .all rfl, .all le_rfl, hr, fun _ => Gauge.Dom.refl, fun h => (by cases h),
    ?_, fun _ _ _ _ h => by cases h⟩
  apply Ev.all
  intro
  exact ⟨0, by simp⟩

/-- Freeze the fields at `p`; test against any other mill with high enough rate. -/
theorem Filled.freeze {d : ℕ} {r : Mill d} {q : ℋ (X d)} (hf : m.Filled p Q)
    (gw : Workshop) (hq : r.Ready q) (hr : K.g.Dom m.R r.R)
    {i : ℋ Kit.Lens} (hi : Ev i.Ok) :
    (r.test i).Graph q (fun _ => m.tube i p) (fun _ => m.inc i p) (fun _ => Q i p) :=
  (hf.graph hi).slice (hf.valid gw hi) (hq.valid gw hi) (staticSlice hr p i) (.all rfl)

open Classical in
/-- Correct by a multiple of a discrepancy; on active tapes restore mean zero.
Doing this last step conditionally keeps `splice_one` / `splice_zero` true
everywhere, not just where we have graph properties (so we can get equality
of all fields in `Hits`). -/
private def splice (a : ℝ) (u v w : Fields) : Fields :=
  let f := u - Fields.scale a (v - w)
  if Cyc.mean u.h = 0 ∧ Cyc.mean w.h = 0 then
    { f with h := Cyc.osc f.h }
  else f

omit [Epoch] in
private theorem field_sub (u v : Fields) : u - v = ⟨u.h - v.h, u.p - v.p, u.η - v.η⟩ := rfl

omit [Epoch] in
private theorem splice_one (u v : Fields) : splice 1 u u v = v := by
  simp +contextual [splice, field_sub, Fields.scale, Cyc.osc_eq_self]

omit [Epoch] in
private theorem splice_zero (u v w : Fields) : splice 0 u v w = u := by
  simp +contextual [splice, field_sub, Fields.scale, Cyc.osc_eq_self]

variable {q : ℋ (X n)}

-- Cache the congruence used several times in patch.

omit [Epoch] in
@[local ev_congr] private theorem bounds_congr (T : Test (Fin n))
    (p : ℋ (X n)) (U V : ℋ (X n → Fields)) (z : ℋ ℝ) (h : Ev (U = V)) :
    T.Bounds p U z ↔ T.Bounds p V z := by
  evrw [h]; rfl

/-- `Q` fills at `p` and `q`; and `p` visits given data. Splice towards
hitting the given fields at `p`: still fills at `q` if coefficient controlled
there. Uses `Graph.patch_scaled` with the two sets of fields frozen from `p`. -/
private theorem patch (gw : Workshop)
    (hr : RawFilled k x) (hp : m.Visits p k x)
    (hpQ : m.Filled p Q) (hqQ : m.Filled q Q)
    {a : ℋ (X n → ℝ)} (ha : ∃ N : ℕ, ∀ t : ℋ ℝ,
      K.g.Sym ⊤ a q (m.pc t) (K.val ^ N) Mask.simple) :
    m.Filled q (fun i r => splice (a r) (Q i r) (Q i p) (fields k x i)) := by
  refine ⟨hqQ.toReady, ?_⟩
  intro i hi
  have hu := hqQ.graph hi
  have hv := hpQ.freeze gw hqQ.toReady Gauge.Dom.refl hi
  have hw : (m.test i).Graph q (fun _ => Studio.tube k x i) (fun _ => Studio.inc k x i)
      (fun _ => fields k x i) := hr.freeze gw hqQ.toReady hqQ.raise hi
  evrw [← hp.tube.mono (fun e => e i), ← hp.inc.mono (fun e => e i)] at hw
  have e : Ev ((fun r => splice (a r) (Q i r) (Q i p) (fields k x i)) =
      fun r =>
        let w := Q i r - Fields.scale (a r) (Q i p - fields k x i)
        { w with h := Cyc.osc w.h }) := by
    evt [hu.mean, hw.mean] with h₁ h₂
    funext r; simp [splice, h₁ r, h₂ r]
  evrw [e]
  exact hu.patch_scaled (hqQ.valid gw hi) hv hw (ha.imp fun _ h t _ => h _)

/-- Patch at `p` with constant coefficient. -/
private theorem patch_one (gw : Workshop)
    (hr : RawFilled k x) (hp : m.Visits p k x) (hpQ : m.Filled p Q) :
    ∃ Q' : ℋ (Fabric n), (∀ q, m.Filled q Q → m.Filled q Q') ∧ m.Hits p Q' k x := by
  refine ⟨_, fun _ hqQ => patch gw hr hp hpQ hqQ (a := fun _ => 1) ?_,
    hp, .all fun _ => splice_one ..⟩
  exact ⟨0, fun _ => by simpa using Gauge.Sym.fixed (1 : ℝ)⟩

/-- Hit at a single parameter. -/
theorem Ready.through (hq : m.Ready p) (g : Reels) (gw : Workshop)
    (hr : RawFilled k x) (hp : m.Visits p k x) :
    ∃ Q : ℋ (Fabric n), m.Filled p Q ∧ m.Hits p Q k x := by
  obtain ⟨Q, hQ⟩ := g.select (hq.reel (fun _ _ => default))
  have hf : m.Filled p Q := ⟨hq, hQ.graph⟩
  obtain ⟨Q', hf', hit⟩ := patch_one gw hr hp hf
  exact ⟨Q', hf' p hf, hit⟩

end Mill

/-! ## Linking -/

abbrev bar := axis (X 1) 0
def channel : Set (X 1) := {q | q 0 ∈ Set.Icc (0 : ℝ) 1}

omit [Epoch] in
theorem bar_at : bar 0 = 1 := by simp [bar]

omit [Epoch] in
theorem zero_channel : Ev ((0 : X 1) ∈ channel) := .all ⟨le_rfl, zero_le_one⟩

omit [Epoch] in
theorem bar_channel : Ev (bar ∈ channel) := by
  apply Ev.all; intro; constructor <;> simp

def rowPC (b : ℝ) : ℋ (ℝ → X 1) := fun _ _ => ε (b-0.05)

namespace Mill

/-- A plot connecting given inputs, ready on the unit interval (`channel`),
with parameter price `ε (b - 0.05)`. Used with drafts `x`, `y` differing by `ε b`. -/
structure Link (m : Mill 1) (b : ℝ) (k : ℋ Knob) (x : ℋ Draft)
    (l : ℋ Knob) (y : ℋ Draft) : Prop where
  left : m.Visits 0 k x
  right : m.Visits bar l y
  rate : (@Mill.R _ _ m) = (RI : ℋ ℝ)
  pc : (@Mill.pc _ _ m) = (rowPC b : ℋ (ℝ → X 1))
  ready (p : ℋ (X 1)) : Ev (p ∈ channel) → m.Ready p

variable {m : Mill 1} {b : ℝ} {l : ℋ Knob} {y : ℋ Draft}

/-- Fill through both given solutions: first hit on left, then patch to hit on
right, this time with linear coefficient to preserve left. -/
theorem Link.fills (h : m.Link b k x l y) (gw : Workshop)
    (hk : RawFilled k x) (hl : RawFilled l y) :
    ∃ Q : ℋ (Fabric 1), (∀ p : ℋ (X 1), Ev (p ∈ channel) → m.Filled p Q) ∧
      m.Hits 0 Q k x ∧ m.Hits bar Q l y := by
  obtain ⟨Q, h', hkQ⟩ := patch_one gw hk h.left (m.filled_record gw h.ready zero_channel)
  have hQ p hp := h' p (m.filled_record gw h.ready hp)
  refine ⟨_, fun p hp => patch gw hl h.right (hQ _ bar_channel) (hQ p hp)
    (a := fun q => q 0) ?_, ⟨h.left, ?_⟩, h.right, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (a * (b-0.05))
    refine ⟨N, fun t => ?_⟩
    rw [h.pc]
    have hi := dom_unit hp
    have hu : K.g.Dom (1 : ℋ ℝ) (K.val ^ N * ε (b-0.05)) := by
      unfold ε
      dominance only [hN]
    exact (Gauge.Drift.coord_self (0 : Fin 1) hu).sym
      (hi.trans (by dominance only))
  · evt [hkQ.fields] with e
    intro i; exact (splice_zero ..).trans (e i)
  · apply Ev.all
    intro _ i
    rw [bar_at, splice_one]

omit [Epoch] in
private theorem edge_channel (t : ℋ ℝ) (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1)) :
    Ev (t • bar ∈ channel) := by simpa [bar, channel]

/-- Ledger noise estimate on the filled plot ⇒ difference gains over step. -/
theorem Link.diff_noise [Climate] (h : m.Link b k x l y) (gw : Workshop) (g : Reels)
    (hk : RawFilled k x) (hl : RawFilled l y) (guide : spool.Ok) :
    Error (b+0.54) (noise l y - noise k x) := by
  obtain ⟨Q, hQ, h₀, h₁⟩ := h.fills gw hk hl
  have res := Snap.tick.splits (.inr ⟨rfl, Mask.mem_simple.mpr (by simp)⟩)
    (fun t ht => (hQ _ (edge_channel t ht)).output g) (l := kAcc) le_top
  rw [h.pc, h.rate] at res
  evrw [← h₁.output, ← h₀.output]
  exact (res.split.mono (fun _ => by
    change K.g.Dom (Reel.gain * ε (b-0.05)) (ε (b+0.54))
    unfold Reel.gain ε
    dominance only)).order (guide.good Climate.rim) (.all (sub_le_self _ zero_le_one))

/-- Analogous weaker result on waves, used for stability. -/
theorem Link.diff_signal [Climate] [Ladder] (h : m.Link b k x l y) (gw : Workshop) (g : Reels)
    (hk : RawFilled k x) (hl : RawFilled l y)
    {c : ℕ∞} {z : ℋ (X 4)} (hc : c + 1 ≤ kRem ∨ Sky z) :
    K.g.Sym c (waves l y - waves k x) z (fun _ => Reel.speed) (ε (b-4)) := by
  obtain ⟨Q, hQ, h₀, h₁⟩ := h.fills gw hk hl
  have joint (p : ℋ (X 1)) (hp : Ev (p ∈ channel)) :
      K.g.Sym (c+1) (Function.uncurry (m.signal Q)) (p, z)
        (Sum.elim (fun _ => Reel.speed * ε (b-0.05)) (fun _ => Reel.speed))
        Reel.gain Mask.simple.left := by
    have a := (hQ p hp).signal g hc
    rw [h.pc] at a
    exact a
  have diff := Snap.tick_sym (Mask.mem_simple.mpr (by simp))
    (fun t ht => joint _ (edge_channel t ht)) le_rfl
  evrw [← h₁.signal, ← h₀.signal]
  exact diff.mono (by unfold Reel.gain Reel.speed ε; dominance only)

end Mill

/-! ## Periodicity of tape data and assembly -/

section

theorem mark_one : mark 1 = Δ := by simp [mark]

theorem mark_period {E : Type*} {f : ℝ → E} (h : Function.Periodic f Δ) (j : ℤ) :
    Function.Periodic f (mark j) := by simpa [mark] using h.zsmul j

private theorem kick_cons (t : ℝ) (j : ℤ) (a : X 3) :
    X.cons (t + mark j) a = X.cons t a + X.cons (mark j) 0 := by simp [← X.cons_add]

theorem center_kick {L : Loom} (hz : Function.Periodic L.pose Δ)
    (hG : Cyl.Periodic L.G Δ) (ha : Cyl.Periodic L.a Δ) (c : ℝ) (j : ℤ) :
    L.center (c + mark j) = L.center c := by
  unfold Loom.center
  simp only [kick_cons, ← add_assoc]
  congr 1
  · funext x; exact hG.int_mul j _
  · funext x; exact ha.int_mul j _
  · funext t; exact mark_period hz j _

variable [Cur]

theorem lens_t_shift (i : Kit.Lens) (j : ℤ) : (i.shift j).t = i.t + mark j := by
  change (((wire i.track).leg i.index).t + mark (i.epoch + j)) =
    ((wire i.track).leg i.index).t + mark i.epoch + mark j
  rw [mark_add, add_assoc]

abbrev snapshot (x : Draft) (i : Kit.Lens) : Stitch.Dot :=
  button x ((album i).s.lo + i.t)

theorem snap_kick {x : Draft} (hp : x.Periodic) (hs : Function.Periodic x.slots Δ)
    (i : Kit.Lens) (j : ℤ) :
    snapshot x (i.shift j) = snapshot x i := by
  have e : (album (i.shift j)).s = (album i).s := rfl
  simp only [snapshot, button, e, lens_t_shift, ← add_assoc, mark_period hs j (_)]
  exact congrArg (fun g => (g, x.slots _)) ((hp.rem.int_mul j).cons _ _)

/-- Invariance under shifting by `j` periods, with corresponding change of offset. -/
structure EchoAt (k : Knob) (x : Draft) (i : Kit.Lens) (j : ℤ) : Prop where
  span : (album (i.shift j)).s = (album i).s
  hi : (album (i.shift j)).hi = (album i).hi
  offset : (album (i.shift j)).offset = (album i).offset + X.cons (mark j) 0
  shot : snapshot x (i.shift j) = snapshot x i
  seed : seed k x (i.shift j) = seed k x i
  tube : tube k x (i.shift j) = tube k x i
  inc : inc k x (i.shift j) = inc k x i
  fields : fields k x (i.shift j) = fields k x i

private theorem echo_at (k : Knob) (x : Draft) (i : Kit.Lens) (j : ℤ)
    (hc : (loom x).center (i.shift j).t = (loom x).center i.t)
    (hm : (rail (i.shift j)).mast = (rail i).mast)
    (hk : (rail (i.shift j)).key = (rail i).key)
    (hh : (rail (i.shift j)).c.hi = (rail i).c.hi)
    (shot : snapshot x (i.shift j) = snapshot x i)
    (w : Cyl.Periodic (wireGlass x) Δ) :
    EchoAt k x i j := by
  change (loom x).center (rail (i.shift j)).c.center = (loom x).center (rail i).c.center at hc
  have hl : lift x (i.shift j) = lift x i := congrArg Stitch.Dot.lift shot
  have hb : bid k x (i.shift j) = bid k x i := by
    change (i.shift j).bid k.1 (((i.shift j).txLeg k.1).before (wireGlass x)) _ =
      i.bid k.1 ((i.txLeg k.1).before (wireGlass x)) _
    rw [before_shift _ _ _ w 0, before_shift i _ _ w 0, hl]
    rfl
  have hp : plan k x (i.shift j) = plan k x i := by
    simp only [plan, Kit.Lens.plan, hb, hm, hk, hh, hc]
    rfl
  have hs : seed k x (i.shift j) = seed k x i := by unfold seed; rw [hp]
  have ht : tube k x (i.shift j) = tube k x i := by
    simp only [tube, Rail.build, hs, hm, hh, hc]
    rfl
  have hi : inc k x (i.shift j) = inc k x i := by
    let f (l : Kit.Lens) :=
      (plan k x l).ann.incoming (album i).s (tube k x l) (bid k x l).2.2
    change f (i.shift j) = f i
    unfold f; rw [hp, ht, hb]
  refine ⟨rfl, hh, ?_, shot, hs, ht, hi, ?_⟩
  · change X.cons (i.shift j).t 0 = X.cons i.t 0 + X.cons (mark j) 0
    rw [lens_t_shift, kick_cons]
  · change (album (i.shift j)).hi = (album i).hi at hh
    simp only [fields, record, ht, hi, hh]
    rfl

theorem written_periodic {k : Knob} {x : Draft} {F : Type} [Zero F] [MulActionWithZero ℝ F]
    (hs : album.Sound (tube k x))
    (he : ∀ i : Kit.Lens, i.Ok → EchoAt k x i 1)
    {f : Kit.Lens → X 4 → F} (hp : ∀ i : Kit.Lens, i.Ok → f (i.shift 1) = f i) :
    Cyl.Periodic (album.write (tube k x) f) Δ := by
  apply hs.periodic (fun i j => i.shift 1 = j)
  · exact fun i hi => ⟨i.shift 1, hi, rfl⟩
  · exact fun i hi => ⟨i.shift (-1), hi, by simp [Kit.Lens.shift]⟩
  · rintro i hi _ _ rfl
    have h := he i hi
    exact ⟨h.span, h.hi, mark_one ▸ h.offset, h.tube, hp i hi⟩

end

/-- Data at `k,x` works and respects the echo structure. -/
structure Recorded (k : ℋ Knob) (x : ℋ Draft) : Prop where
  filled : RawFilled k x
  echo : Ev (∀ i : Kit.Lens, i.Ok → ∀ j, EchoAt k x i j)

/-- Periodic inputs: ready ⇒ recorded. In particular, note that
`Studio.record` takes in center time through a parameter weight;
here constant, so the center shift won't affect selection (`echo_at`). -/
theorem recorded [Climate] (gw : Workshop)
    {x : ℋ Sample} (s : Seat spool x) (hx : Ev x.1.Periodic) (hr : (raw k x.1).Ready 0) :
    Recorded k x.1 := by
  refine ⟨raw_filled gw hr, ?_⟩
  evt [s.wire hx, aux_per, gw.echo, s.fixed, s.proper.periodic, hx] with w a e fix h hp
  rw [fix] at h
  obtain ⟨_, _, hg, _, hs⟩ := h hp
  intro i hi j
  obtain ⟨hm, hk, hh, _⟩ := e i hi j
  refine echo_at _ _ _ _ ?_ hm hk hh (snap_kick hp hs ..) w
  rw [lens_t_shift]
  exact center_kick (L := loom x.1) (pose_periodic hp) hg a _ _

namespace Recorded

variable (h : Recorded k x)
include h

theorem sound (g : Reels) : Ev (album.Sound (tube k x)) :=
  (h.filled.support g).sound.mono fun hs => hs.sound

theorem periodic (g : Reels) :
    Ev (Cyl.Periodic (album.noise (tube k x) (fields k x)) Δ ∧ Cyl.Periodic (waves k x) Δ) := by
  evt [h.sound g, h.echo] with s e
  unfold Album.noise waves Album.waves
  constructor <;> apply written_periodic s (fun i hi => e i hi 1) <;> intro i hi
  · rw [(e i hi 1).tube, (e i hi 1).fields]
  · rw [(e i hi 1).span, (e i hi 1).tube, (e i hi 1).fields]

theorem periodic_noise (g : Reels) (hp : Ev x.Periodic) :
    Ev (Cyl.Periodic (noise k x) Δ) := by
  evt [hp, h.periodic g] with a b
  intro y
  exact (congrArg (album.noise (tube k x) (fields k x))
    (shift_echo .fwd (pose_periodic a) y)).trans (b.1 _)

end Recorded

theorem RawFilled.noise [Climate] (hk : RawFilled k x) (g : Reels) (guide : spool.Ok) :
    Error 0.75 (noise k x) :=
  ((((hk.output g).at_param.split.lower le_top).order (guide.good Climate.rim)
    (.all (sub_le_self _ zero_le_one))).mono fun _ => by
      unfold Reel.gain ε; dominance only)

/-! ## The requests

Given Loom geometry on the same class of slow plots we used for Taylor
estimates, together with estimates of bid sizes and differences, we construct
all needed requests of the Workshop. For a path joining two inputs we
linearly interpolate their bids. -/

/-- Mill made from bids via planning (`raw` is a special case). -/
def dispatch (L : ℋ (X n → Loom)) (pc : ℋ (ℝ → X n))
    (b : ℋ (Kit.Lens → X n → Bid)) : Mill n where
  R := RI
  L := L
  pc := pc
  seed i p := (i.plan (L p) (b i p)).seed
  inc i p := i.impress (L p) (b i p)

theorem dispatch_ready (hp : Plannable) {L : ℋ (X n → Loom)} {pc : ℋ (ℝ → X n)}
    {b : ℋ (Kit.Lens → X n → Bid)} {p : ℋ (X n)}
    (hf : ReedFit ⟨L, p, RI, pc⟩)
    (hr : ∀ {i : ℋ Kit.Lens}, Ev i.Ok → Reed.Request ⟨L, p, RI, pc⟩ i (b i)) :
    (dispatch L pc b).Ready p :=
  ⟨hf, fun hi => (hp.works hi (hr hi)).loaded,
    fun hi => (hp.works hi (hr hi)).inc⟩

theorem dispatch_visits {L : ℋ (X n → Loom)} {pc : ℋ (ℝ → X n)}
    {b : ℋ (Kit.Lens → X n → Bid)} {p : ℋ (X n)}
    (h : Ev (L p = loom x)) (e : Ev (∀ i, b i p = bid k x i)) :
    (dispatch L pc b).Visits p k x := by
  refine ⟨h, ?_, ?_⟩
  · evt [h, e] with hx hb
    intro i; change (i.plan (L p) (b i p)).seed = _; rw [hx, hb]; rfl
  · evt [h, e] with hx hb
    intro i; change i.impress (L p) (b i p) = _; rw [hx, hb]; rfl

/-- Aggregate of inputs for the coupling. Discharged by `Day`. -/
structure StudioOK : Prop extends Desk where
  workshop : Workshop
  reels : Reels
  inv : Inversion
  msg : Letters

theorem baseRate [Ladder] : Ev (RI ≤ RI ∧ RI ≤ RSolver) := by
  apply Ev.and (.all le_rfl)
  unfold RSolver
  dominance only

theorem StudioOK.ok [Ladder] (g : StudioOK) : spool.Ok := g.reels.roll_ok baseRate

namespace StudioOK

private theorem lift_cost : K.g.Dom (1 : ℋ ℝ) (RI ^ (10^5 : ℝ)) := by
  unfold RI σI
  dominance only [Epoch.tiny_pos 100_000_000]

variable [Climate] [Ladder] (g : StudioOK)
include g

/-- Constant plot for planning. -/
theorem request (hk : GoodKnob k) {x : ℋ Sample} (s : Seat spool x)
    (p : Ev x.1.Periodic) {i : ℋ Kit.Lens} (hi : Ev i.Ok) :
    ((raw k x.1).reed 0).Request i (fun _ => bid k x.1 i) := by
  obtain ⟨hp, hb, hl⟩ := g.basic hk hi s p
  have hf := s.fit g.workshop.toCatalogued baseRate
  exact ⟨hf.inner hi, .all fun _ => rfl, hf.grounded hi, by decide,
    hp.proper hk, Gauge.Sym.const hb, Gauge.Drift.const _, Gauge.Sym.const (hl.trans lift_cost)⟩

/-- For each admissible trial and admissible knob we get a recording. -/
theorem single (hk : GoodKnob k) (hx : Admits x) : Recorded k x := by
  obtain ⟨_, s⟩ := hx.seat g.ok
  have hf := s.fit g.workshop.toCatalogued baseRate
  exact recorded g.workshop s hx.periodic
    (dispatch_ready (b := fun i _ => bid k x i) g.planner hf
      (fun hi => g.request hk s hx.periodic hi))

end StudioOK

/-! ## Interpolation

`row` for straight interpolation in any real vector space. We use `row`
simultaneously on slow samples and on bids at every tape. The bids need not
be produced from the samples at intermediate points (`linked`). -/

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def row (x y : E) (p : X 1) := x + p 0 • (y - x)

omit [Epoch]

theorem row_zero (x y : E) : row x y 0 = x := by simp [row]
theorem row_bar (x y : E) : row x y bar = y := by simp [row, bar]
theorem row_affine (x y : E) (p q : X 1) :
    row x y q = row x y p + ∑ i, (q i - p i) • (y-x) := by
  simp [row, sub_smul]

end

theorem Segment.row_plot {S : Spool} {b : ℝ} {x y : ℋ Sample} (h : Segment S b x y)
    {p : ℋ (X 1)} (hp : Ev (p ∈ channel)) :
    Canvas S (rowPC b) p (row x y) := by
  refine ⟨h.left.ok, fun _ => .const (ε_pos _), (h.left.lerp h.right (dom_unit hp)).loose,
    fun _ => y.1-x.1, fun _ => y.2-x.2, ?_, ?_, fun _ => ?_⟩
  · exact .all fun q => row_affine x.1 y.1 p q
  · exact .all fun q => row_affine x.2 y.2 p q
  · exact Spool.Tiny.mono h.step fun _ => by unfold rowPC ε trimSmall; dominance only

section Link

variable [Ladder]
variable {b : ℝ} {p : ℋ (X 1)}

-- The affine plot has room for weights at pc' = salt · rowPC.

private theorem row_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℋ E} {d : ℋ ℝ} (hb : 0.60 ≤ b)
    (hp : Ev (p ∈ channel)) (hd : K.g.Dom (v - u) d) :
    K.g.Dom (row u v p - u) d ∧
      K.g.Sym ⊤ (fun q : X 1 => q 0 • (v - u)) p
        (salt • rowPC b 0) (ε (-(b-0.02)) * d) Mask.simple := by
  refine ⟨by simpa [row] using (dom_unit hp).smul hd, Gauge.Sym.smul ?_ (.const hd)⟩
  refine (Gauge.Drift.coord_self (0 : Fin 1) ?_).sym ((dom_unit hp).trans ?_)
  · change K.g.Dom (1 : ℋ ℝ) (ε _ * (salt * ε _))
    unfold ε salt
    dominance only
  · unfold ε; dominance only [hb]

namespace StudioOK

variable {l : ℋ Knob} {x y : ℋ Sample} {i : ℋ Kit.Lens}
  (g : StudioOK) (s : CoupleCase b k l x y)
include g s

variable [Climate]

theorem pair_fit (hp : Ev (p ∈ channel)) :
    ReedFit ⟨inked (row x y), p, RI, rowPC b⟩ :=
  reader g.workshop.toCatalogued (by decide) baseRate
    (fun _ => .const (ε_pos _)) (s.row_plot hp) _ (.all rfl)

/-- Planning on interpolated data with parameter price `ε (b-0.05)`.
* Bid change costs `ε (b-0.02)`, so the bid remains admissible, the icon and
  lift fulfill the requisite plot estimates (even using the slightly cheaper
  `salt` fee).
* Label change negligible — thus its plot derivatives can additionally gain
  a waist factor. -/
theorem pair_request (hp : Ev (p ∈ channel)) (hi : Ev i.Ok) :
    Reed.Request ⟨inked (row x y), p, RI, rowPC b⟩ i (row (bid k x.1 i) (bid l y.1 i)) := by
  obtain ⟨hb, ho, hl⟩ := g.basic s.leftKnob hi s.seat s.per
  have hd := g.diff s hi
  have hf := g.pair_fit s hp
  obtain ⟨hrow, hv⟩ := row_step s.short hp hd
  have h := hv.mono (t := 1) (by unfold ε; dominance only)
  refine ⟨hf.inner hi, .all fun _ => rfl, hf.grounded hi, by decide,
    (hb.perturb ?_).proper s.leftKnob, (Gauge.Sym.const ho).add h.fst, ?_, ?_⟩
  · exact hrow.trans (by unfold shutter ε dr; dominance only [s.short])
  · have d := row_step s.short hp (g.label_rate s hi (b+1))
    refine (Gauge.Drift.const _).add (d.2.drift.mono ?_)
    change K.g.Dom _ (waist (lensPrice i.track))
    unfold ε
    dominance only [Tariff.waist_lo (Tariff.lens i.track)]
  · exact (((Gauge.Sym.const hl).add h.snd.snd).mono lift_cost).cost (fun _ => by
      change K.g.Dom (salt * ε _) (ε _)
      unfold salt ε; dominance only)

/-- Create link by dispatching interpolated bids with loom of interpolated samples. -/
theorem linked : ∃ m : Mill 1, m.Link b k x.1 l y.1 := by
  refine ⟨dispatch (inked (row x y)) (rowPC b) (fun i => row (bid k x.1 i) (bid l y.1 i)),
    dispatch_visits ?_ (.all fun _ => row_zero ..),
    dispatch_visits ?_ (.all fun _ => row_bar ..), rfl, rfl, ?_⟩
  · evt [s.fixed] with h
    rw [inked, row_zero, h]
  · evt [s.fixed'] with h
    rw [inked, row_bar, h]
  · exact fun p hp => dispatch_ready g.planner (g.pair_fit s hp) fun hi => g.pair_request s hp hi

end StudioOK

end Link

/-! ## Feedback and coupling -/

namespace StudioOK
variable [Climate] [Ladder] (g : StudioOK)
include g

theorem feedback : Feedback where
  size hk hx := (g.single hk hx).filled.noise g.reels g.ok
  periodic hk hx := (g.single hk hx).periodic_noise g.reels hx.periodic
  diff {_ x y k l} hk hl hn hx hy hb hd := by
    obtain ⟨B, C, t⟩ := passage g.ok hx hy hb hd
    obtain ⟨m, h⟩ := g.linked (k := k) (l := l) (x := (x, B)) (y := (y, C))
      ⟨t, hx.periodic, hy.periodic, hk, hl, hn⟩
    exact h.diff_noise g.workshop g.reels (g.single hk hx).filled (g.single hl hy).filled g.ok

theorem engines : Engines :=
  ⟨Climate.rim, g.ok, Climate.fw, g.inv, g.msg, slowTaylor g.ok, g.feedback⟩

end StudioOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
