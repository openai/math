module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicHopAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lane.Lane
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendAfterglowCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFinalKitDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.API
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Target
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFitOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistScreenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitPageCore

/-!
# Single-lane tree

Gate and relay estimates, cap, plot, scan through the tree, and
receipt tube support. The pointwise address argument (for early senders)
and the realization on actual circuit hardware occupy LaneExec.lean, of
which this file is an implementation module.

* `Uses` indexes lanes; `Slot` indexes chains on those lanes;
  `Station` indexes hops in a chain.
* `Node` is a generic gate for a report. `Branch` adds a prescription
  of input feeds from lane parameters and proves disk+plot hypotheses
  there. `Moving` upgrades this for scan estimates.
* `badge`: the label at a station on a chain. A **single screen**
  covers all these labels, with the projections along each hop
  composing into the pull of the chain (`Slot.path`).
* Also propagate tube localization: `Focus` is a ball of width
  exponent `radius`. The key step is that a point of support at
  output (non-negligible at some harmonic) is undetectable by any
  compatible frequency probe testing inactive input points
  (`Echo.probe`). `Echo.single` uses the chirp; `Echo.paired`
  uses two slots per row.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lane

set_option autoImplicit false

open scoped EvRW Price VDom

open Ep Scale
open scoped Accelerate

variable [Epoch]

/-- Background kits in force throughout the tree argument. -/
class Ready [Ladder] : Prop extends Designed, FinalKit, LetterKit, Printers, Afterglow,
    PriceCells, ExportPricing where
  twist : GateTwist
  token (t : ℋ Token) : Token.Valid t → Installed t.layout → Token.Active t
  reg (c : ℋ Cell) : (Cell.view c).Reg a
attribute [instance] Ready.twist

variable {k : Bool} {i : ℋ Fibre} {j : ℋ Addr} {n : ℋ ℤ} {s' : ℋ ℕ}
variable {x y : ℝ} {L : ℋ Letter} {f : ℋ LF} {d : ℋ HTrace}
variable {g : ℋ Gate} {C : ℋ Cell} {u : ℋ Feed}

/-! ## Generic node -/

/-- Range used through the node estimates (including actual executions). -/
abbrev Span (x : ℝ) := e ≤ x ∧ x ≤ 0.051

/-- Common node hypotheses. -/
structure Node (k : Bool) (g : ℋ Gate) : Prop where
  board : OnBoard g
  zone : Ev (g.zone = .send k)
  key : Ev ([] ∈ g.recipe.keys)
  screen {j : ℋ Addr} : Ev (j ∈ g.recipe.keys) → SingleScreen 0 g j finalScreen
  tx : Ev (∀ j, g.tx j = ⟨Mat.one 3, 0, Mat.one 2⟩)

abbrev Disk (x : ℝ) := StepData x (-stepBudget)

theorem cell [PriceCells] (hc : OverGate C g) : StepCellRule g C :=
  PriceCells.cell hc.gate hc.ok hc.vertex

theorem Node.ok (h : Node k g) : ScreenOK g finalScreen :=
  (h.screen h.key).toScreenOK

local notation:max "toll " k:arg => (Zone.floor (Zone.send k))

section
variable [Ladder]

theorem Input.span (h : Input x L f d) : Span x :=
  ⟨h.range.1, h.range.2.trans (by price only)⟩

theorem Span.lo (hx : Span x) : a ≤ x := (show a ≤ e by price only).trans hx.1
theorem Span.width (hx : Span x) : 0 ≤ x-a := sub_nonneg.mpr hx.lo
theorem Span.start (hx : Span x) : 1.1*z ≤ x := by price only [hx.1]
theorem Span.twist (hx : Span x) : TwistRange g x := ⟨hx.lo, .inl hx.start⟩

theorem Node.glide (h : Node k g) (hx : Span x) : Glide (x-a) g finalScreen :=
  ⟨h.ok, fun hj => ((h.screen hj).mono hx.width).glideRow⟩

theorem Node.after (h : Node k g) (hc : OverGate C g) (hx : Span x) : AfterGate C x g where
  range := hx
  ok := hc.ok
  vertex := hc.vertex
  send := h.zone.mono (fun hz => ⟨_, hz⟩)
  glide := h.glide hx

theorem toll_range (k : Bool) : Ep.b ≤ toll k ∧ toll k ≤ s ^ 2 := by
  cases k <;> simp only [Zone.floor] <;> constructor <;> price only

theorem fee_ge : 30 ≤ fee k := by
  unfold fee; price only [(toll_range k).1]

variable [Ready]

theorem Node.power (h : Node k g) : PowerLevel (toll k) g C :=
  PriceCells.floor h.board (by evt [h.zone] with hz; rw [hz])

end

/-! ## Final gate -/

theorem final_out [Cur] (i : Fibre) : [] ∈ (finalGate i).outs := by
  simp [finalGate, i.outs]

theorem final_print [Cur] (i : Fibre) : (finalGate i).Printing [] :=
  ⟨_, final_out i, rfl⟩

theorem final_receipt : Receipt (finalGate i) [] z id id :=
  .printing (.all (final_print i))

/-- Physical step. -/
abbrev finish [Cur] (i : Fibre) (n : ℤ) (f : LF) (u : Feed) : HTrace :=
  step f (finalGate i) n ((finalGate i).unprice u) []

namespace Uses

variable [Ladder] [Ready]

theorem law (h : Uses k i) : FinalLaw i := FinalKit.law h.mem

theorem node (h : Uses k i) : Node k (finalGate i) where
  board := final_onBoard h.mem
  zone := h.sender.mono fun hk => congrArg Zone.send hk
  key := .all i.nil_mem
  screen := h.law.screen
  tx := .all (fun _ => rfl)

theorem quoted (h : Uses k i) : Quoted (finalGate i) [] (toll k) where
  slot := .all (final_out i)
  range := .all (toll_range k)
  rows := by
    have hn : 0 ≤ toll k := by price only [(toll_range k).1]
    evt [h.node.board.discipline, h.node.zone] with hd hz
    intro j hj _
    have delay0 : delay ((finalGate i).shift []) = 0 := by
      change delay 0 = 0
      simp [delay, mark_zero]
    rw [delay0, add_zero]
    apply le_add_of_le_of_nonneg _ (by price only)
    let p := fun l => ((finalGate i).consumes (i.starGate.leaf j l)).price
    have hp (l) : toll k ≤ p l := by
      have hm := i.mem_ins.mpr ⟨j, hj, l, rfl⟩
      simpa only [hz] using (hd.input _ hm).floor (hd.printer_weak _ (final_print i) _ hm)
    exact (hp 0).trans (Finset.single_le_sum (f := p)
      (fun l _ => hn.trans (hp l)) (Finset.mem_univ 0))

theorem rule (h : Uses k i) (n : ℋ ℤ) : ExportRule (finalGate i) n [] (toll k) :=
  ExportPricing.rule h.node.board n h.quoted

omit [Ready] [Ladder] in
theorem cancel [Cur] (k : Bool) (i : Fibre) (n : ℤ) (f : LF) (u : Feed) :
    K.val ^ (-toll k) • (finalGate i).expLetter (toll k) f n u [] = finish i n f u := by
  rw [Gate.expLetter, smul_smul, ← Real.rpow_add K.pos, neg_add_cancel, Real.rpow_zero, one_smul]

omit [Ready] [Ladder] in
theorem discount (k : Bool) : K.Bd (-toll k) (K.val ^ (-toll k)) := by vdom

theorem safe (h : Uses k i) (hx : Span x) (du : Disk x (finalGate i) f u) :
    Ep.Safe (x-a) (fee k) (finish i n f u) := by
  have h₀ := (h.rule n).safe du.core_top core_cap (by price only)
  refine (GateTwist.cap du hx.twist (h.node.glide hx) n).cap_step final_receipt
    (((h₀.smul (discount k)).congr (.all (cancel ..))).mono le_rfl ?_)
  unfold fee; price only [(toll_range k).1]

theorem plot (h : Uses k i) {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)}
    (du : ∀ t : ℋ ℝ, K.Bd 0 t → Disk x (finalGate i) (f t) (u t))
    (hf : lfView.Plot .arc f)
    (hu : ∀ j : ℋ Addr, Ev (j ∈ (finalGate i).ins) → K.TrPlots .arc (fun t => u t j)) :
    K.TrPlots .arc (fun t => finish i n (f t) (u t)) :=
  (((h.rule n).plot (m := .arc) du hf hu).smul (.const (discount k).modt)).congr
    fun _ _ => .all (cancel ..)

end Uses

/-! ## Relay chain -/

structure Slot (k : Bool) (i : ℋ Fibre) (j : ℋ Addr) : Prop extends Uses k i where
  slot : Ev (j ∈ i.slots)

abbrev FeedAt := Letter → LF → HTrace → Feed

section
variable [Cur]

abbrev line (i : Fibre) (j : Addr) := (senderToken i j).line
abbrev hop (i : Fibre) (j : Addr) (s : ℕ) := (line i j).hop s

/-- Drive at requested epoch of final gate. -/
def seed (i : Fibre) (j : Addr) (n : ℤ) (L : Letter) (f : LF) : HTrace :=
  fundamental ((senderToken i j).drive f n (letterPayload i L j))

def flow (i : Fibre) (j : Addr) (n : ℤ) (L : Letter) (f : LF) (s : ℕ) : HTrace :=
  (line i j).flow f (n - Token.ticks) (seed i j n L f) s

/-- Epoch at this station. -/
def tick (i : Fibre) (j : Addr) (s : ℕ) (n : ℤ) : ℤ :=
  n - Token.ticks + (line i j).elapsed s

def hopFeed (i : Fibre) (j : Addr) (s : ℕ) (n : ℤ) : FeedAt :=
  fun L f _ => (hop i j s).feed f (tick i j s n) (flow i j n L f s)

def finalFeed (i : Fibre) (n : ℤ) : FeedAt :=
  fun L f d => letterFeed i L f n d

def derate (d : HTrace) := K.val ^ (-(qbar*s)) • d

theorem flow_next (i : Fibre) (j : Addr) (s : ℕ) (n : ℤ) (L : Letter) (f : LF) (d : HTrace) :
    flow i j n L f (s+1) =
      (hop i j s).gate.step f (tick i j s n) (hopFeed i j s n L f d) Relay.row.out :=
  Relay.Line.flow.eq_2 ..

end

theorem Uses.cases (h : Uses k i) (hj : Ev (j ∈ (finalGate i).ins)) :
    Slot k i j ∨ Ev (j = driveLeaf) := by
  refine or_iff_not_imp_right.mpr fun he => ⟨h, ?_⟩
  rw [← Ev.not_iff] at he
  evt [he, hj]; exact Finset.mem_erase.mpr ⟨he, hj⟩

omit [Epoch] in
theorem Slot.ne (h : Slot k i j) : Ev (j ≠ driveLeaf) :=
  h.slot.mono fun hj => (Finset.mem_erase.mp hj).1

theorem Slot.mem_in (h : Slot k i j) : Ev (j ∈ (finalGate i).ins) :=
  h.slot.mono fun hj => (Finset.mem_erase.mp hj).2

theorem final_slot [Cur] (i : Fibre) {j : Addr} (hj : j ≠ driveLeaf)
    (n : ℤ) (L : Letter) (f : LF) (d : HTrace) :
    finalFeed i n L f d j = flow i j n L f (line i j).count := by
  rw [finalFeed, letterFeed, ite_eq_right hj]
  rfl

theorem Slot.feed (h : Slot k i j) :
    Ev (finalFeed i n L f d j = flow i j n L f (line i j).count) :=
  h.ne.mono fun hj => final_slot i hj n L f d

/-- A hop station on the lane. -/
structure Station (k : Bool) (i : ℋ Fibre) (j : ℋ Addr) (s : ℋ ℕ) : Prop extends Slot k i j where
  lt : Ev (s < (line i j).count)

theorem Station.le (h : Station k i j s') : Ev (s' ≤ (line i j).count) :=
  h.lt.mono fun hs => hs.le

section
variable [Ladder] [Ready]

theorem Slot.active (h : Slot k i j) : Token.Active (senderToken i j) :=
  Ready.token _ (h.law.valid h.slot) (h.law.installed h.slot)

theorem Slot.chain (h : Slot k i j) : Relay.ActiveLine (line i j) := h.active.chain

theorem Station.activeHop (h : Station k i j s') : Relay.ActiveHop (hop i j s') :=
  h.chain.hop h.lt

end

/-! ## Caps and plots -/

theorem Span.top (hx : Span x) : x-a ≤ Relay.topCap :=
  sub_le_sub_right hx.2 _

theorem Input.sharp (h : Input x L f d) : Dac.SharpLF (x-a) f := by
  simpa only [Dac.SharpLF, sub_add_cancel] using h.lf

theorem Input.light (h : Input x L f d) : Relay.Light (x-a) f :=
  h.sharp.mono le_rfl le_rfl (by norm_num)

section
variable [Ladder]

theorem Input.light' (h : Input x L f d) : Relay.Light Relay.topCap f :=
  h.light.weaken h.span.top

theorem dac_low (hx : e ≤ x ∧ x ≤ ceiling) : Dac.Low (x-a) :=
  ⟨by price only [hx.1], by price only [hx.2]⟩

theorem derating : K.Bd 0 (K.val ^ (-(qbar*s))) := by vdom

theorem derate_safe (hd : TraceOK x 0 d) : Ep.Safe (x-a) (-stepBudget) (derate d) :=
  (hd.safe.smul derating).mono le_rfl (by price only)

variable [Ready]

theorem Slot.payload (h : Slot k i j) (hL : LetterBand flashTop L) :
    Token.Target Token.band letterFloor (letterPayload i L j) :=
  (LetterKit.payload h.mem (by unfold flashTop; price only) hL h.slot).mono
    (by unfold flashTop; price only) le_rfl

theorem Slot.seed_safe (h : Slot k i j) (hL : Input x L f d) :
    Relay.Allowed (x-a) (seed i j n L f) := by
  obtain ⟨c, hc, hb, hc', ht⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ Token.band ∧ c ≤ x-a ∧
      Token.Target c letterFloor (letterPayload i L j) := by
    rcases le_total (x-a) Token.band with lo | hi
    · exact ⟨_, hL.span.width, lo, le_rfl,
        LetterKit.payload h.mem hL.span.lo hL.low h.slot⟩
    · exact ⟨_, by price only, le_rfl, hi, h.payload hL.text⟩
  exact (h.active.drive.fit (dac_low hL.range) hL.sharp n hc hb ht).fundamental.safe.mono
    (max_le hc' le_rfl) (by unfold letterFloor; price only)

theorem Slot.flow_any (h : Slot k i j) (hx : Span x) (hf : Relay.Light (x-a) f)
    {v : ℋ HTrace} (hv : Relay.Allowed (x-a) v) (hs : Ev (s' ≤ (line i j).count)) :
    Ep.Safe (x-a) (-stepBudget) ((line i j).flow f n v s') :=
  ((h.chain.transport n).safe hx.width hx.top
    (.inl (by rw [sub_add_cancel]; exact hx.start)) hf hv hs).mono le_rfl (by price only)

theorem Slot.flow_safe (h : Slot k i j) (hL : Input x L f d) (hs : Ev (s' ≤ (line i j).count)) :
    Ep.Safe (x-a) (-stepBudget) (flow i j n L f s') :=
  h.flow_any hL.span hL.light (h.seed_safe hL) hs

theorem Slot.final_safe (h : Slot k i j) (hL : Input x L f d) :
    Ep.Safe (x-a) (-stepBudget) (finalFeed i n L f d j) := by
  exact (h.flow_safe hL (.all le_rfl)).congr (h.feed.mono fun e => e.symm)

theorem Uses.disk (h : Uses k i) (hL : Input x L f d) :
    Disk x (finalGate i) f (finalFeed i n L f d) := by
  refine ⟨h.node.board, hL.span.2, le_rfl, hL.lf.mono le_rfl le_rfl (by norm_num), fun hj => ?_⟩
  rcases h.cases hj with st | hd
  · exact st.final_safe hL
  · evrw [hd]
    exact derate_safe hL.drive

end

section
variable {L : ℋ (ℝ → Letter)} {f : ℋ (ℝ → LF)} {d : ℋ (ℝ → HTrace)}

omit [Epoch] in
private theorem piece {F G : ℋ (ℝ → ℂ)} (P : ℋ Prop) [∀ [Cur], Decidable P]
    (h : Ev P → K.Plot .arc F) (h' : K.Plot .arc G) :
    K.Plot .arc (fun t => if P then F t else G t) := by
  by_cases hp : Ev P
  · exact (h hp).congr fun _ _ => hp.mono fun p => (ite_eq_left p).symm
  · rw [← Ev.not_iff] at hp
    exact h'.congr fun _ _ => hp.mono fun p => (ite_eq_right p).symm

omit [Epoch] in
theorem reads_at {j key : Addr} (hs : isSignal j) (he : key = j.tail) : j = 1 :: key := by
  subst key
  cases j <;> simp_all [isSignal]

omit [Epoch] in
theorem ink_plot (Y : ℋ (ℝ → X 3))
    (ht : ∀ b, Ev (j = 1 :: i.key b) → K.Plot .arc (fun t => (L t).text b (Y t)))
    (hm : K.Plot .arc (fun t => (L t).mask (Y t))) :
    K.Plot .arc (fun t => letterInk i (L t) j (Y t)) := by
  simp only [letterInk, Letter.line, ite_apply, Pi.smul_apply, Pi.add_apply,
    Pi.zero_apply, Pi.one_apply]
  refine piece _ (fun hs => (Plot.const ?_).smul
    ((piece _ (fun he => ht false ?_) .zero).add
      (piece _ (fun he => ht true ?_) .zero))) (piece _ (fun _ => hm) (.const ?_))
  · vdom
  · evt [hs, he]; exact reads_at hs he
  · evt [hs, he]; exact reads_at hs he
  · vdom

variable [Ladder] [Ready]

theorem Slot.seed_plot (h : Slot k i j) (hL : InputPlot L f d) :
    K.TrPlots .arc (fun t => seed i j n (L t) (f t)) := by
  have low : Dac.Low (ceiling - a) := dac_low ⟨by price only, le_rfl⟩
  refine (h.active.drive.plot low (m := .arc) (fun t ht => (hL.ok t ht).sharp) hL.lf n
    (fun t ht => h.payload (hL.ok t ht).text) (fun x => ?_)).fundamental
  exact ink_plot _ (fun b _ => hL.text b _) (hL.mask _)

theorem Slot.flow_plot (h : Slot k i j) (hL : InputPlot L f d) (hs : Ev (s' ≤ (line i j).count)) :
    K.TrPlots .arc (fun t => flow i j n (L t) (f t) s') :=
  (h.chain.transport _).plot (m := .arc) (fun t ht => (hL.ok t ht).light') hL.lf
    (fun t ht => (h.seed_safe (hL.ok t ht)).mono (by price only) le_rfl)
    (h.seed_plot hL) hs

end

structure Branch (k : Bool) (g : ℋ Gate) (U : ℋ FeedAt) : Prop extends Node k g where
  disk {x : ℝ} {L : ℋ Letter} {f : ℋ LF} {d : ℋ HTrace} (h : Input x L f d) :
    Disk x g f (U L f d)
  plot {L : ℋ (ℝ → Letter)} {f : ℋ (ℝ → LF)} {d : ℋ (ℝ → HTrace)} (h : InputPlot L f d)
      (j : ℋ Addr) (hj : Ev (j ∈ g.ins)) :
    K.TrPlots .arc (fun t => U (L t) (f t) (d t) j)

theorem Uses.branch [Ladder] [Ready] (h : Uses k i) (n : ℋ ℤ) :
    Branch k (finalGate i) (finalFeed i n) where
  toNode := h.node
  disk := h.disk
  plot hL _ hj := by
    rcases h.cases hj with slot | hd
    · exact (slot.flow_plot hL (.all le_rfl)).congr fun _ _ =>
        slot.feed.mono fun e => e.symm
    · evrw [hd]
      exact hL.drive.smul (.const derating.modt)

theorem receipt_plot [Ladder] [Ready] (hi : Uses k i)
    {L : ℋ (ℝ → Letter)} {f : ℋ (ℝ → LF)} {d : ℋ (ℝ → HTrace)} (h : InputPlot L f d) :
    K.TrPlots .arc (fun t => letterOut i (L t) (f t) n (d t)) :=
  hi.plot (fun t ht => hi.disk (h.ok t ht)) h.lf ((hi.branch n).plot h)

/-! ## Screen paths -/

/-- A label on the final screen. -/
structure Icon (L : ℋ Label) : Prop where
  reg : Label.Reg K L
  bd : K.Bd 0 (L.screen finalScreen)
  transverse : Ev (finalScreen ⬝ᵥ L.ray ≠ 0)

/-- Induction through a standard-finite number of hops. -/
theorem Slot.travel [Ladder] [Ready] (h : Slot k i j) {motive : (ℋ ℕ) → Prop}
    (congr : ∀ s s' : ℋ ℕ, Ev (s = s') → motive s → motive s')
    (zero : motive 0)
    (next : ∀ s : ℋ ℕ, Station k i j s → motive s → motive (s+1)) :
    ∀ s : ℋ ℕ, Ev (s ≤ (line i j).count) → motive @s := by
  intro s hs
  have st : Relay.Stocked (line i j) := ⟨h.chain.pass, h.chain.installed⟩
  obtain ⟨m, e, hm⟩ := st.index hs
  refine congr _ _ (e.mono fun eq => eq.symm) ?_
  clear e
  induction m with
  | zero => exact zero
  | succ m ih => exact next _ ⟨h, hm⟩ (ih hm.pred)

theorem Node.icon [Ladder] [Ready] (h : Node k g) (hj : Ev (j ∈ g.ports)) :
    Icon (g.label j) :=
  let r := h.board.valid.clear.label hj
  ⟨r, r.screen_bd h.ok.bd (h.ok.lo hj), (h.ok.pos hj).mono fun hp => hp.ne'⟩

theorem Node.input [Ladder] [Ready] (h : Node k g) (hj : Ev (j ∈ g.ins)) :
    Icon (g.label j) :=
  h.icon (hj.mono fun hj => Finset.mem_union_left _ hj)

namespace Icon

variable {L : ℋ Label}

theorem tangent (h : Icon L) (w : ℋ (X 3)) :
    Ev (finalScreen ⬝ᵥ (L.screen finalScreen).mv w = 0) :=
  h.transverse.mono fun hp => Label.dot_screen hp w

theorem proj_screen (h : Icon L) (w : ℋ (X 3)) :
    Ev (L.proj.mv ((L.screen finalScreen).mv w) = w) :=
  h.reg.ok.mono fun ho => ho.proj_screen finalScreen w

theorem screen_proj (h : Icon L) {v : ℋ (X 4)} (hv : Ev (finalScreen ⬝ᵥ v = 0)) :
    Ev ((L.screen finalScreen).mv (L.proj.mv v) = v) := by
  evt [h.reg.ok, h.transverse, hv] with ho hp hv
  exact ho.screen_proj_zero hp hv

theorem congr (h : Icon L) {L' : ℋ Label} (he : Ev (L = L')) : Icon L' := by
  evrw [← he]
  exact h

end Icon

/-- Signal slot in the first row of the final gate. -/
def red : Addr := [1]

omit [Epoch] in
theorem Uses.redSlot (h : Uses k i) : Slot k i red := by
  refine ⟨h, .all (Finset.mem_erase.mpr ⟨?_, ?_⟩)⟩
  · decide
  · exact i.mem_ins.mpr ⟨[], i.nil_mem, 0, i.leaf [] 0⟩

/-- Label at station `s` in this token's relay line. -/
def badge [Cur] (i : Fibre) (j : Addr) (s : ℕ) :=
  if ((line i j).count - s) % 2 = 0 then quartet.leaf 0 else quartet.out

open Relay (leaf row)

theorem badge_end [Cur] (i : Fibre) (j : Addr) :
    badge i j (line i j).count = quartet.leaf 0 := by simp [badge]

theorem badge_succ [Cur] (i : Fibre) (j : Addr) (s : ℕ) :
    badge i j (s+1) = (hop i j s).gate.label row.out := by
  let n := (line i j).count - (s+1)
  change (if n % 2 = 0 then quartet.leaf 0 else quartet.out) = (senderRelay n).P.out
  simp only [senderRelay]; split <;> rfl

theorem Station.badge_in (h : Station k i j s') :
    Ev (badge i j s' = (hop i j s').gate.label (leaf 0)) := by
  evt [h.lt] with hs
  let n := (line i j).count - (s'+1)
  change badge i j s' = (senderRelay n).P.leaf 0
  simp only [badge, senderRelay]
  split <;> split <;> first | rfl | omega

section
variable [Ladder] [Ready]

theorem Uses.red_eq (h : Uses k i) : Ev ((finalGate i).label red = quartet.leaf 0) := by
  evt [h.law.signal] with hm
  specialize hm 0; rw [i.leaf] at hm; exact hm

theorem Uses.hero (h : Uses k i) : Icon (quartet.leaf 0) :=
  (h.node.input h.redSlot.mem_in).congr h.red_eq

theorem Uses.eye (h : Uses k i) : Icon quartet.out :=
  (h.node.icon (.all (Finset.mem_union_right _ (final_out i)))).congr h.law.out

theorem Uses.icon (h : Uses k i) (j : ℋ Addr) (s : ℋ ℕ) : Icon (badge i j s) := by
  by_cases m : Ev (((line i j).count - s) % 2 = 0)
  · exact h.hero.congr (m.mono fun a => (ite_eq_left a).symm)
  · rw [← Ev.not_iff] at m
    exact h.eye.congr (m.mono fun a => (ite_eq_right a).symm)

/-- A point of the screen projects consistently along all the hops. -/
theorem Slot.path (h : Slot k i j) {v : ℋ (X 4)} (hv : Ev (finalScreen ⬝ᵥ v = 0)) :
    Ev ((line i j).pull.mv ((quartet.leaf 0).proj.mv v) =
      (badge i j 0).proj.mv v) := by
  suffices ∀ s : ℋ ℕ, Ev (s ≤ (line i j).count) →
      Ev (((line i j).pulls s).mv ((badge i j s).proj.mv v) = (badge i j 0).proj.mv v) by
    simpa only [badge_end, Relay.Line.pull] using this _ (.all le_rfl)
  refine h.travel ?_ ?_ ?_
  · intro s s' e; evrw [e]; exact id
  · evt []; rw [Relay.Line.pulls, Mat.one_mv]
  · intro s st ih
    evt [ih, st.badge_in, (h.icon j (s+1)).screen_proj hv] with ih h0 he
    rw [badge_succ] at he
    rw [Relay.Line.pulls, badge_succ, Mat.mm_mv, ← ih, h0]
    let g := (hop i j s).gate
    change ((line i j).pulls s).mv
      (((g.label (leaf 0)).proj.mm
        (((g.label row.out).screen finalScreen).mm (Mat.one 3).inv)).mv
        ((g.label row.out).proj.mv v)) = _
    rw [Mat.mm_mv, Mat.mm_mv, Mat.inv_one, Mat.one_mv, he]
end

theorem width_mag : K.Mag a H.val := by
  change K.Mag a (K.val^a)
  vdom

theorem narrow : K.Bd (-a) H.val⁻¹ := by vdom [width_mag]

section
variable [Ladder] [Ready]

theorem Slot.ink_fine (h : Slot k i j) {w : ℋ (X 3)} (hw : K.Fine (y-a) w) :
    K.Fine y (inkLabel i j w) := by
  have icon := h.node.input h.mem_in
  simpa only [inkLabel, sub_neg_eq_add, sub_add_cancel] using
    narrow.smul_fine (h.eye.reg.proj.mvFine (icon.bd.mvFine hw))

theorem Slot.ink_proj (h : Slot k i j) {v : ℋ (X 4)} (hv : Ev (finalScreen ⬝ᵥ v = 0)) :
    Ev (inkLabel i j (((finalGate i).label j).proj.mv v) =
      H.val⁻¹ • quartet.out.proj.mv v) := by
  evt [(h.node.input h.mem_in).screen_proj hv] with e
  rw [inkLabel, e]

end

/-! ## Scans -/

theorem ink_add [Cur] (i : Fibre) (j : Addr) (w w' : X 3) :
    inkLabel i j (w+w') = inkLabel i j w + inkLabel i j w' := by
  simp only [inkLabel, Mat.mv_add, smul_add]

theorem ink_smul [Cur] (i : Fibre) (j : Addr) (t : ℝ) (w : X 3) :
    inkLabel i j (t • w) = t • inkLabel i j w := by
  simp only [inkLabel, Mat.mv_smul]
  exact smul_comm ..

omit [Epoch] in
theorem trace_plain {v : ℋ (X 3)} {u : ℋ (ℝ → HTrace)} :
    K.TrTwists v 0 u ↔ K.TrPlots .arc (fun t n y => u t n (y + t • v)) := by
  simp only [TrTwists, Pi.zero_apply, mul_zero]
  exact forall_congr' fun _ => twists_plain

omit [Epoch] in
theorem fundamental_eval (A : Profile) (n : ℤ) (y : X 3) :
    fundamental A n y = if n = 1 then A y else if n = -1 then star (A y) else 0 := by
  split
  · subst n; rw [fundamental_one]
  split
  · subst n; rw [fundamental_neg_one]; rfl
  · rw [fundamental_of_ne] <;> first | rfl | assumption

omit [Epoch] in
theorem fundamental_twist {v : ℋ (X 3)} {F : ℋ (ℝ → Profile)}
    (h : K.Plots .arc (fun t y => F t (y + t • v))) :
    K.TrTwists v 0 (fun t => fundamental (F t)) := by
  refine trace_plain.mpr (h.fundamental.congr fun t _ => ?_)
  evt []
  funext n y
  rw [fundamental_eval, fundamental_eval]

theorem lf_plot {c : ℝ} (h : LFGood x c f) : lfView.Plot .arc (fun _ => f) :=
  fun z hz => Plot.const (View.Bd.bare_val (d := lfView) h.bd z hz).modt

section
variable {L : ℋ (ℝ → Letter)} {F : ℋ (X 3)} {δ : ℋ ℝ}

theorem Scan.freeze (h : Scan y F δ L f d) (t : ℋ ℝ) (ht : K.Bd 0 t) :
    Scan y F 0 (fun _ => L t) f d := { h with
  ok _ _ := h.ok t ht
  fixed := .all (fun _ => ⟨rfl, rfl⟩)
  bias := by
    have e := h.fixed.mono fun h => (h t).1
    evrw [e]
    exact h.bias
  mask := by
    have e := h.fixed.mono fun h => (h t).2
    evrw [e]
    exact h.mask
  fine := .zero
  reads := h.frozen t ht
  frozen _ _ := h.frozen t ht
}

theorem Scan.light (h : Scan y F δ L f d) : Relay.Light (y-a) f := by
  unfold Relay.Light
  rw [sub_add_cancel]
  exact h.lf.mono le_rfl le_rfl (by norm_num)

variable [Ladder]

theorem Scan.span (h : Scan y F δ L f d) : Span y :=
  ⟨h.range.1, h.range.2.trans (by price only)⟩

variable [Ready]

theorem Slot.payload_twist (h : Slot k i j) (hs : Scan y F δ L f d)
    (w : ℋ (X 3)) (hw : K.Fine (y-a) w)
    (hread : Ev (j = red) → Ev (F ⬝ᵥ inkLabel i j w = δ)) :
    K.Plots .arc (fun t z => letterPayload i (L t) j (z + t • w)) := by
  have hv := h.ink_fine hw
  intro z
  simp only [letterPayload, ink_add, ink_smul]
  apply ink_plot
  · intro b hj
    cases b
    · refine (plot_shift (x := inkLabel i j z) (fun x _ => hs.bias x) hv).congr fun t _ => ?_
      evt [hs.fixed] with e; rw [(e t).1]
    · exact hs.reads _ hv (hread (by simpa [Fibre.key, red] using hj)) _
  · refine (plot_shift (x := inkLabel i j z) (fun x _ => hs.mask x) hv).congr fun t _ => ?_
    evt [hs.fixed] with e; rw [(e t).2]

theorem Slot.seed_twist (h : Slot k i j) (hs : Scan y F δ L f d)
    (w : ℋ (X 3)) (hw : K.Fine (y-a) w)
    (hread : Ev (j = red) → Ev (F ⬝ᵥ inkLabel i j w = δ)) :
    K.TrTwists ((line i j).pull.mv w) 0 (fun t => seed i j n (L t) f) := by
  have low := dac_low ⟨hs.range.1, hs.range.2.trans (by price only)⟩
  have sharp : Dac.SharpLF (y-a) f := by simpa only [Dac.SharpLF, sub_add_cancel] using hs.lf
  exact fundamental_twist (h.active.drive.translate low (fun _ _ => sharp)
    (lf_plot hs.lf) n (fun t ht => h.payload (hs.ok t ht).text)
    w hw (h.payload_twist hs w hw hread))

end

/-- Admissible screen slide (width units). -/
structure Slide (y : ℝ) (v : ℋ (X 4)) : Prop where
  fine : K.Fine (y-a) v
  tangent : Ev (finalScreen ⬝ᵥ v = 0)

def matchForm (F : ℋ (X 3)) (δ : ℋ ℝ) (v : ℋ (X 4)) : Prop :=
  Ev (F ⬝ᵥ (H.val⁻¹ • quartet.out.proj.mv v) = δ)

structure Moving (k : Bool) (g : ℋ Gate) (U : ℋ FeedAt) : Prop extends Branch k g U where
  move {y : ℝ} {F : ℋ (X 3)} {δ : ℋ ℝ}
      {L : ℋ (ℝ → Letter)} {f : ℋ LF} {d : ℋ HTrace} (hs : Scan y F δ L f d)
      {v : ℋ (X 4)} (hv : Slide y v) (he : matchForm F δ v) :
    GateMoves y g (fun _ => f) (fun t => U (L t) f d) v 0
  foreign {y : ℝ} {F : ℋ (X 3)} {δ : ℋ ℝ}
      {L : ℋ (ℝ → Letter)} {f : ℋ LF} {d : ℋ HTrace} (hs : Scan y F δ L f d)
      (t : ℋ ℝ)
      (j : ℋ Addr) (hj : Ev (j ∈ g.ins)) (hz : Ev ((g.consumes j).zone ≠ g.zone)) :
    Ep.Safe (y-a) (-stepBudget) (U (L t) f d j)

section
variable {L : ℋ (ℝ → Letter)} {F : ℋ (X 3)} {δ : ℋ ℝ}
  {U : ℋ FeedAt} {v : ℋ (X 4)}

def pullForm (F : X 3) := quartet.out.proj.tp.mv F

theorem match_of_pair (he : Ev (pullForm F ⬝ᵥ v = H.val*δ)) : matchForm F δ v := by
  unfold pullForm at he
  evt [he]
  rw [dotProduct_comm, Mat.dot_tp_mv] at he
  rw [dotProduct_smul, he, smul_eq_mul, inv_mul_cancel_left₀ H.pos.ne']

theorem Scan.bd_form (h : Scan y F δ L f d) : K.Bd 0 (pullForm F) := by
  unfold pullForm
  simpa only [zero_add] using (K.const_bd quartet.out.proj.tp).mv h.bd

variable [Ladder] [Ready]

/-- Two applications of motion through the node. One velocity works on
each frozen scan to sharpen caps; the other follows the scan itself. -/
theorem Moving.scan (h : Moving k g U) (hc : OverGate C g) (hs : Scan y F δ L f d) :
    (Cell.view C).Plot .arc (fun t => LFRun g f (U (L t) f d) C .rem) ∧
    ∀ t : ℋ ℝ, K.Bd 0 t → (Cell.view C).Cap y (LFRun g f (U (L t) f d) C .rem) := by
  obtain ⟨⟨V, v, hp, hq⟩, ⟨W, bw, wp, wq⟩⟩ :=
    AG.screen.double hs.bd_form hs.screen_pos hs.screen_lo
  have gate := h.after hc hs.span
  have sharp (t : ℋ ℝ) (ht : K.Bd 0 t) :
      (Cell.view C).Cap y (LFRun g f (U (L t) f d) C .rem) := by
    refine Afterglow.gate gate ⟨h.foreign hs t, _, v, fun _ hv =>
      h.move (hs.freeze t ht) ⟨hv, ?_⟩ (match_of_pair ?_)⟩
    · evt [hp]; simp [dotProduct_smul, hp]
    · evt [hq]; simp [dotProduct_smul, hq]
  have slide : Slide y ((H.val * δ) • W) := ⟨
    by simpa using (width_mag.1.smul_fine hs.fine).smul_bd bw,
    by evt [wp]; rw [dotProduct_smul, wp, smul_zero]⟩
  refine ⟨Afterglow.gate_plot gate (h.move hs slide (match_of_pair ?_)) sharp, sharp⟩
  evt [wq]; rw [dotProduct_smul, wq, smul_eq_mul, mul_one]

omit [Ready] in
theorem make_moves (hy : Span y) {u : ℋ (ℝ → Feed)}
    (hu : ∀ t : ℋ ℝ, K.Bd 0 t → Disk x g f (u t))
    (hf : LFGood y 1.004 f) (hv : K.Fine (y-a) v)
    {ω : ℋ (Addr → X 3 → ℝ)} (hshift : ShiftGate g v ω)
    (htwist : ∀ j : ℋ Addr, Ev (j ∈ g.ins) →
      K.TrTwists ((g.label j).proj.mv v) (ω j) (fun t => u t j)) :
    GateMoves y g (fun _ => f) u v ω :=
  ⟨hy.2, hy.twist, fun t ht => ⟨_, (hu t ht).core_top⟩,
    fun _ _ => hf.mono le_rfl le_rfl (by norm_num),
    lf_plot hf, hv, hshift, fun hj => htwist _ hj⟩

omit [Ready] in
theorem Branch.moves (h : Branch k g U) (hs : Scan y F δ L f d)
    (hv : Slide y v)
    (htwist : ∀ j : ℋ Addr, Ev (j ∈ g.ins) →
      K.TrTwists ((g.label j).proj.mv v) 0 (fun t => U (L t) f d j)) :
    GateMoves y g (fun _ => f) (fun t => U (L t) f d) v 0 :=
  make_moves hs.span (fun t ht => h.disk (hs.ok t ht))
    (hs.lf.mono le_rfl le_rfl (by norm_num)) hv.fine
    ((h.glide hs.span).shift hv.fine hv.tangent) htwist

/-- Basic cap transmission through a node: any fine slide along the screen
is afforded by the sharp inputs, so use a timelike trial velocity. -/
theorem Node.band (h : Node k g) (hc : OverGate C g) (hx : Span x) (du : Disk x g f u) :
    (Cell.view C).Band 0 x (-fee k) (LFRun g f u C .rem) := by
  obtain ⟨V, v, hp⟩ := AG.screen.single
  refine ((Ready.reg C).mono hx.lo).renew_bd (Afterglow.gate (h.after hc hx)
    ⟨fun _ hj _ => du.input hj, _, v, ?_⟩)
    (((cell hc).bd du h.power (tag := .rem) trivial).mono
      (by unfold fee; price only [(toll_range k).1]))
  intro _ hv
  refine make_moves hx (fun _ _ => du) du.lf hv
    ((h.glide hx).shift hv ?_) (fun _ hj => ?_)
  · evt [hp]; simp [dotProduct_smul, hp]
  · exact (du.input hj).trTwists hx.width ((h.input hj).reg.proj.mvFine hv)

end

/-! ## Tube localization by affine-frequency probes -/

@[price_unfold] def radius : ℝ := a + -r/2

/-- Localization of a trace to a ball in width coordinates. -/
def Focus (Z : ℋ (X 3)) (u : ℋ HTrace) : Prop :=
  ∀ n : ℋ ℤ, ∀ w : ℋ (X 3), ¬ K.Negl (u n w) → K.Bd radius (w - Z)

/-- An admissible receipt (possibly priced) from a single gate
(freeze `f`, `u` and `n`). -/
structure Echo (k : Bool) (g : ℋ Gate) (f : ℋ LF) (u : ℋ Feed)
    (i : ℋ Addr) (out : ℋ HTrace) : Prop extends Node k g where
  slot : Ev (i ∈ g.outs)
  data : Disk p g f u
  safe : ∃ c, Ep.Safe (p-a) c out
  twist {v : ℋ (X 4)} {ω : ℋ (Addr → X 3 → ℝ)}
      (h : GateMoves p g (fun _ => f) (fun _ => u) v ω) :
    K.TrTwists ((g.label i).proj.mv v) (ω i) (fun _ => out)

theorem span_p [Ladder] : Span p := ⟨by price only, by price only⟩

namespace Echo
open scoped Dominance

variable {o : ℋ Addr} {out : ℋ HTrace} {w : ℋ (X 3)}

theorem tone_active {c : ℝ} (h : Ep.Safe x c out) (hn : ¬ K.Negl (out n w)) : Tone n := by
  by_contra he
  exact hn (h.tight n he w)

variable [Ladder] [Ready]

/-- A fixed echo tests whether given frequencies are power-small at
its position, if we know the same for inputs around the shift. -/
theorem probe (h : Echo k g f u o out) (hn : ¬ K.Negl (out n w))
    {v : ℋ (X 4)} (hv : K.Fine (p-a) v)
    {ω : ℋ (Addr → X 3 → ℝ)} (hs : ShiftGate g v ω)
    (hi : ∀ j : ℋ Addr, Ev (j ∈ g.ins) →
      ∀ (m : ℋ ℤ) (y z : ℋ (X 3)), K.Bd radius (y-z) →
      ¬ K.Negl (u j m z) → K.Fine 0 (ω j y)) :
    K.Fine 0 (ω o w) := by
  -- Hypothesis on input support gives twists: payload itself fixed in t;
  -- may look at a translated argument; twisting frequency is small where needed.
  have move : GateMoves p g (fun _ => f) (fun _ => u) v ω := by
    refine make_moves span_p (fun _ _ => h.data) h.data.lf hv hs (fun j hj m => ?_)
    have safe := h.data.input hj
    have vel := (h.input hj).reg.proj.mvFine hv
    refine ((safe.rapid m).twists span_p.width vel).shift (fun y t ht hy => ?_)
    have hd := (vel.smul ht).bd.mono (show -(p-a) ≤ radius by price only)
    have hf := hi j hj m y _ (by simpa using hd.neg) hy
    simpa only [smul_eq_mul, Pi.zero_apply, zero_sub] using
      (hf.smul (tone_active safe hy).mag.bd).neg
  obtain ⟨_, safe⟩ := h.safe
  -- Thus same for output, testing at w instead of input y. Both twists and
  -- plain plots here (by `Safe`). Compare: output frequency times n is small.
  have vel := (h.icon (h.slot.mono fun ho => Finset.mem_union_right _ ho)).reg.proj.mvFine hv
  have hf := (h.twist move n w).rigid_plain
    (twists_plain.mp ((safe.rapid n).twists span_p.width vel) w)
    (by simpa using hn)
  dominance only [hf, (tone_active safe hn).mag]

end Echo

/-- Center as a point on the screen, in width units. -/
structure Center (Z : ℋ (X 4)) : Prop where
  bd : K.Bd 0 Z
  tangent : Ev (finalScreen ⬝ᵥ Z = 0)

theorem Icon.center {L : ℋ Label} (h : Icon L) {Y : ℋ (X 3)} (hy : K.Bd 0 Y) :
    Center ((L.screen finalScreen).mv Y) :=
  ⟨(h.bd.mv hy).mono (by simp), h.tangent Y⟩

variable {Z : ℋ (X 4)}

theorem Center.small (h : Center Z) {L : ℋ Label} (hl : Icon L) : K.Bd 0 (L.proj.mv Z) :=
  (hl.reg.proj.mv h.bd).mono (by simp)

omit [Epoch] in
theorem dot_test {w : ℋ (X 3)} {c : ℝ}
    (h : ∀ (q : ℝ) (B : ℋ (X 3)), q < -c → K.Bd q B → K.Fine 0 (B ⬝ᵥ w)) :
    K.Bd c w := by
  apply Bd.pi
  intro i
  by_contra hi
  obtain ⟨b, hb, hw⟩ := not_bd_iff.mp hi
  have hp := K.pow_mag (-b)
  have hv := hp.1.smul (K.const_bd (Pi.single i 1 : X 3))
  rw [add_zero] at hv
  have hf := h _ _ (neg_lt_neg hb) hv
  simp only [smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at hf
  exact hf ((hp.2.mul hw).mono (by simp))

/-- A single row. Lift the desired output frequency via the chirp,
so that the only nonzero input frequency is on the designated leaf. -/
theorem Echo.single [Ladder] [Ready] {o : ℋ Addr} {out : ℋ HTrace}
    (h : Echo k g f u o out)
    (hk : Ev (g.recipe.keys = {[]}))
    (ho : Ev ((g.recipe.row []).out = o))
    (hj : Ev (j ∈ (g.recipe.row []).inputs))
    (hc : Center Z) (hs : Focus ((g.label j).proj.mv Z) (u j)) :
    Focus ((g.label o).proj.mv Z) out := by
  intro n w hn
  refine dot_test (fun q B hq hb => ?_)
  -- Probe for output frequency `B ⬝ᵥ (w - projection Z)`.
  have lo := h.icon (h.slot.mono fun ho => Finset.mem_union_right _ ho)
  have sc := (h.screen h.key).mono (show 0 ≤ χ/4 by price only)
  obtain ⟨v, ω, shift, hv, -, eo, ej, ez⟩ :=
    sc.shift h.board.valid h.key hj (hb.mono (by price only [hq]))
      ((hb.dot (hc.small lo)).neg.modt)
  have sh : ShiftGate g v ω := by
    refine ⟨fun {a} ha => ?_, shift.stable⟩
    have eq : Ev (a = []) := by
      evt [hk, ha]; rwa [hk, Finset.mem_singleton] at ha
    evrw [eq]; exact shift.twist
  refine (h.probe hn (hv.fine (by price only)) sh ?_).congr
    (by evt [eo, ho]; rw [ho] at eo; rw [eo, dotProduct_sub, sub_eq_add_neg])
  intro i hi
  have wf := h.board.valid.clear.wf
  by_cases e : Ev (i = j)
  · revert hi; evrw [e]; intro hi m y z hy hz
    -- Only slot j carries frequency. Here y is near a support point z
    -- so near the projected center. Pull its displacement back to
    -- the output label via the screen. Up to sign, ω j y is exactly
    -- B on this pulled displacement (since Z lies on the screen).
    have lj := h.input hi
    have dy := hy.add (hs m z hz)
    simp only [sub_add_sub_cancel] at dy
    have bd := hb.dot (lo.reg.proj.mv (lj.bd.mv dy))
    refine (bd.fine (by price only [hq])).mono_left ?_
    evt [ej, eo, ho, lj.screen_proj hc.tangent, wf, h.key, hj] with ej eo ho he wf key hj
    rw [ej, eo, ho, Mat.mv_sub, he, Mat.mv_sub, dotProduct_sub, sub_eq_add_neg]
    rcases (wf.row _ key).tone_cases hj 1 with t | t <;> rw [norm_mul, t] <;> simp
  · intro m y z _ _
    refine Fine.zero.congr ?_
    rw [← Ev.not_iff] at e
    evt [ez, e, hi, h.slot, wf, ho] with ez e hi slot wf ho
    rw [ho] at ez
    rw [ez i e (Finset.disjoint_iff_ne.mp wf.disjoint i hi o slot)]
    rfl

/-! Doubled gate: pair two slots on each row. -/

/-- Testable on any input of this gate, at this frequency. -/
structure Probe (u : ℋ HTrace) (ω : ℋ (X 3 → ℝ)) : Prop where
  stable : K.StableFreq ω
  near (m : ℋ ℤ) (y z : ℋ (X 3)) :
    K.Bd radius (y-z) → ¬ K.Negl (u m z) → K.Fine 0 (ω y)

theorem Probe.zero (u : ℋ HTrace) : Probe u 0 :=
  ⟨.zero, fun _ _ _ _ _ => .zero⟩

def spectra (ω : X 3 → ℝ) (A B : Addr → X 3 → ℝ) : Addr → X 3 → ℝ
  | [] => ω
  | 1 :: j => A j
  | 3 :: j => B j
  | _ => 0

def Key (i : ℋ Fibre) (j : ℋ Addr) : Prop := Ev (j ∈ i.starGate.keys)

theorem Key.ins (hj : Key i j) (l : Fin 3) :
    Ev (((l.val+1) :: j) ∈ (finalGate i).ins) :=
  hj.mono fun hm => i.mem_ins.mpr ⟨_, hm, l, i.leaf j l⟩

theorem final_ins (hj : Ev (j ∈ (finalGate i).ins)) :
    ∃ k : ℋ Addr, Key i k ∧ ∃ l : Fin 3, Ev (j = (l.val+1) :: k) := by
  refine ⟨j.tail, ?_⟩
  unfold Key
  rw [← Ev.exists_finite, ← Ev.and_iff]
  evt [hj]
  obtain ⟨k, hk, l, e⟩ := i.mem_ins.mp hj
  rw [← e, i.leaf]
  exact ⟨hk, l, rfl⟩

theorem final_row [Cur] (i : Fibre) (j : Addr) :
    (finalGate i).recipe.row j = ⟨3, fun l => (l.val+1) :: j, []⟩ := by
  change i.starGate.row j = _
  rw [Far.StarGate.row, funext (i.leaf j), i.out]

/-- Signal frequency A and mask frequency B encoding output frequency ω.
No shift in spacetime is needed in this case. -/
structure Spectrum (g : ℋ Gate) (u : ℋ Feed) (j : ℋ Addr)
    (ω A B : ℋ (X 3 → ℝ)) : Prop where
  signal : Probe (u (1 :: j)) A
  mask : Probe (u (3 :: j)) B
  law : Ev (∀ v, A ((g.label (1 :: j)).proj.mv v) - B ((g.label (3 :: j)).proj.mv v)
    = ω ((g.label []).proj.mv v))

/-- Separate rows reassemble, since they share only output. -/
theorem Echo.spectral [Ladder] [Ready] {out : ℋ HTrace}
    (h : Echo k (finalGate i) f u [] out)
    {w : ℋ (X 3)} (hn : ¬ K.Negl (out n w))
    {ω : ℋ (X 3 → ℝ)} (hw : K.StableFreq ω)
    (A B : ℋ (Addr → X 3 → ℝ))
    (hs : ∀ j : ℋ Addr, Key i j → Spectrum (finalGate i) u j ω (A j) (B j)) :
    K.Fine 0 (ω w) := by
  have pi : ∀ j : ℋ Addr, Ev (j ∈ (finalGate i).ins) →
      Probe (u j) (spectra ω A B j) := by
    intro j hj
    obtain ⟨l, hl, a, e⟩ := final_ins hj
    evrw [e]
    fin_cases a
    · exact (hs _ hl).signal
    · exact Probe.zero _
    · exact (hs _ hl).mask
  refine h.probe hn .zero (ω := spectra ω A B) ⟨?_, ?_⟩ (fun j hj => (pi j hj).near)
  · intro j hj x _ t _
    refine Fine.zero.congr ?_
    evt [(hs j hj).law] with e
    rw [final_row]
    simp only [smul_zero, add_zero, sub_self, zero_add, Fin.sum_univ_three]
    change 0 = t * ((1 : ℤ) • A j _ + (1 : ℤ) • (0 : ℝ) + (-1 : ℤ) • B j _ - ω _)
    simp only [one_smul, neg_smul, add_zero, ← sub_eq_add_neg]
    exact (mul_eq_zero_of_right t (sub_eq_zero.mpr (e x))).symm
  · intro j hj
    by_cases he : Ev (j = [])
    · evrw [he]; exact hw
    refine (pi j ?_).stable
    rw [← Ev.not_iff] at he
    evt [he, hj]
    exact (Finset.mem_union.mp hj).resolve_right (by simpa [finalGate, i.outs])

theorem Echo.blank [Ladder] [Ready] {out : ℋ HTrace}
    (h : Echo k (finalGate i) f u [] out)
    (hs : ∀ j : ℋ Addr, Key i j → K.TrVanish (u (1 :: j))) :
    K.TrVanish out := by
  intro n w
  by_contra hn
  have one : K.StableFreq (fun _ : X 3 => 1) := .const (K.const_bd 1).modt
  have bad : K.Lo (-0) (1 : ℋ ℝ) := by
    simpa using (K.const_mag (one_ne_zero (α := ℝ))).2
  exact h.spectral hn one (fun _ _ => 1) 0 (fun j hj =>
    ⟨⟨one, fun _ _ _ _ he => False.elim (he (hs j hj _ _))⟩,
      Probe.zero _, .all (fun _ => sub_zero _)⟩) bad

/-- Linear frequency centered on the probe point of a label. -/
def freq (Z : X 4) (L : Label) (F : X 3) (w : X 3) : ℝ :=
  F ⬝ᵥ (w - L.proj.mv Z)

/-- Enter a spacetime linear frequency through a slot. -/
def slotFreq [Cur] (Z : X 4) (L : Label) (F : X 4) : X 3 → ℝ :=
  freq Z L ((L.screen finalScreen).tp.mv F)

omit [Epoch] in
theorem freq_proj (Z : X 4) (L : Label) (F : X 3) (v : X 4) :
    freq Z L F (L.proj.mv v) = L.proj.tp.mv F ⬝ᵥ (v-Z) := by
  symm
  rw [dotProduct_comm, Mat.dot_tp_mv, Mat.mv_sub]
  rfl

namespace Icon

variable {L : ℋ Label} {q : ℝ}

theorem slot_proj (h : Icon L) {F : ℋ (X 4)} (hp : Ev (F ⬝ᵥ L.ray = 0))
    (Z : ℋ (X 4)) :
    Ev (∀ v, slotFreq Z L F (L.proj.mv v) = F ⬝ᵥ (v-Z)) := by
  evt [hp, h.reg.ok, h.transverse] with hp ok ht
  intro v
  rw [slotFreq, freq, dotProduct_comm, Mat.dot_tp_mv, ← Mat.mv_sub, ok.screen_proj ht,
    dotProduct_sub, dotProduct_smul, hp, smul_zero, sub_zero]

variable [Ladder]

theorem stable (h : Icon L) (hc : Center Z) (hq : q < -radius)
    {F : ℋ (X 3)} (hb : K.Bd q F) :
    K.StableFreq (freq Z L F) := by
  refine ((StableFreq.dot (hb.mono (by price only [hq]))).add
    (.const (hb.dot (hc.small h)).neg.modt)).congr ?_
  evt []; funext w; rw [freq, dotProduct_sub]; rfl

theorem probe (h : Icon L) (hc : Center Z) (hq : q < -radius)
    {F : ℋ (X 4)} (hb : K.Bd q F) (hd : Focus (L.proj.mv Z) d) :
    Probe d (slotFreq Z L F) := by
  have b := h.bd.tp.mv hb
  rw [zero_add] at b
  refine ⟨h.stable hc hq b, fun m y z hy hz => ?_⟩
  have dy := hy.add (hd _ _ hz)
  simp only [sub_add_sub_cancel] at dy
  exact (b.dot dy).fine (by price only [hq])

end Icon

/-- Negative portion in a decomposition of an output frequency
into a frequency entering signal minus one entering mask.
Use the mask carrier itself for this component. -/
def minusPart (S M : Label) (F : X 4) : X 4 :=
  (-(F ⬝ᵥ S.ray) / (M.cov ⬝ᵥ S.ray)) • M.cov

theorem minusPart_ok {S M : ℋ Label} {F : ℋ (X 4)} {q : ℝ} (s : Icon S) (m : Icon M)
    (gap : K.Lo 0 (M.cov ⬝ᵥ S.ray)) (bf : K.Bd q F) :
    let Y : ℋ (X 4) := minusPart S M F
    K.Bd q Y ∧ Ev ((F + Y) ⬝ᵥ S.ray = 0) ∧ Ev (Y ⬝ᵥ M.ray = 0) := by
  intro Y
  refine ⟨(((bf.dot s.reg.ray.1).neg.div gap).smul m.reg.cov.1).mono (by simp), ?_, ?_⟩
  · evt [gap.ne_zero] with g
    dsimp only [Y, minusPart]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ g, add_neg_cancel]
  · evt [m.reg.ok] with ok
    dsimp only [Y, minusPart]
    rw [smul_dotProduct, ok.orth, smul_zero]

/-- Probe for localization using two slots per row in the final gate.
On spacetime displacements from the center, the desired linear frequency
`F` is split as `(F + Y) - Y` via `minusPart`. -/
theorem Echo.paired [Ladder] [Ready] {out : ℋ HTrace}
    (h : Echo k (finalGate i) f u [] out) (hc : Center Z)
    (hs : ∀ j : ℋ Addr, Key i j →
      Focus (((finalGate i).label (1 :: j)).proj.mv Z) (u (1 :: j)) ∧
      Focus (((finalGate i).label (3 :: j)).proj.mv Z) (u (3 :: j))) :
    Focus (((finalGate i).label []).proj.mv Z) out := by
  intro n w hn
  refine dot_test (fun q B hq hb => ?_)
  let O : ℋ Label := (finalGate i).label []
  let S : ℋ (Addr → Label) := fun j => (finalGate i).label (1 :: j)
  let M : ℋ (Addr → Label) := fun j => (finalGate i).label (3 :: j)
  let F : ℋ (X 4) := O.proj.tp.mv B
  let Y : ℋ (Addr → X 4) := fun j => minusPart (S j) (M j) F
  have outIcon : Icon O := h.icon (h.slot.mono fun ho => Finset.mem_union_right _ ho)
  have bf : K.Bd q F := (outIcon.reg.proj.tp.mv hb).mono (by simp)
  refine h.spectral (ω := freq Z O B) hn (outIcon.stable hc hq hb)
    (fun j => slotFreq Z (S j) (F + Y j)) (fun j => slotFreq Z (M j) (Y j)) (fun j hj => ?_)
  have s : Icon (S j) := h.input (hj.ins 0)
  have m : Icon (M j) := h.input (hj.ins 2)
  have gap := m.reg.bil_cov s.reg (h.board.valid.clear.sep (3 :: j) (1 :: j) (by
    evt [hj.ins 0, hj.ins 2] with j1 j3
    exact ⟨Finset.mem_union_left _ j3, Finset.mem_union_left _ j1, by simp⟩))
  simp only [Mat.bil_eq_dot, Label.mv_cov] at gap
  obtain ⟨by', et, eu⟩ := minusPart_ok s m gap bf
  refine ⟨s.probe hc hq (bf.add by') (hs j hj).1, m.probe hc hq by' (hs j hj).2, ?_⟩
  evt [s.slot_proj et Z, m.slot_proj eu Z] with e e'
  intro v
  rw [e, e', freq_proj, add_dotProduct, add_sub_cancel_right]

/-! ## Applying the node lemmas along the tree -/

section
variable [Ladder] [Ready]

namespace Station

variable (h : Station k i j s')
include h

theorem hopNode : Node k (hop i j s').gate where
  board := h.activeHop.gate
  zone := by
    evt [h.sender] with e
    change ((line i j).station (s'+1)).zone = _
    rw [(line i j).station_zone (Nat.succ_pos _)]
    exact congrArg Zone.send e
  key := h.activeHop.link.key
  screen := by
    intro j' hj
    have he : Ev (j' = []) := by
      simpa only [Relay.Hop.keys, Finset.mem_singleton] using hj
    evrw [he]
    exact h.activeHop.screen 0
  tx := .all (fun _ => rfl)

theorem disk_any (hx : Span x) (hf : Relay.Light (x-a) f)
    {v : ℋ HTrace} (hv : Ep.Safe (x-a) (-stepBudget) v) :
    Disk x (hop i j s').gate f ((hop i j s').feed f n v) := by
  simpa only [sub_add_cancel] using
    h.activeHop.data n ⟨hx.width, hx.top⟩ hf hv le_rfl (by price only)

theorem hopBranch (n : ℋ ℤ) : Branch k (hop i j s').gate (hopFeed i j s' n) where
  toNode := h.hopNode
  disk hL := h.disk_any hL.span hL.light (h.flow_safe hL h.le)
  plot hL := h.activeHop.plots _ (m := .arc)
    (fun t ht => (hL.ok t ht).light') hL.lf (h.flow_plot hL h.le)

/-- Hop twist through its wire. -/
theorem next {L : ℋ (ℝ → Letter)} {v : ℋ (X 4)} {ω : ℋ (Addr → X 3 → ℝ)}
    (moves : GateMoves y (hop i j s').gate (fun _ => f)
      (fun t => hopFeed i j s' n (L t) f d) v ω) :
    K.TrTwists ((badge i j (s'+1)).proj.mv v) (ω row.out)
      (fun t => flow i j n (L t) f (s'+1)) := by
  have tw := (GateTwist.law moves (tick i j s' n)).twist_priced (Relay.hlink _)
  refine ((tw.vel ?_).freq ?_).congr fun t _ => Ev.all (flow_next i j s' n (L t) f d).symm
  · evt [h.hopNode.tx] with eq
    simp [eq, badge_succ]
  · evt [h.hopNode.tx] with eq
    simp [eq, Tx.back]

theorem echo (hL : Input p L f d) :
    Echo k (hop i j s').gate f (hopFeed i j s' n L f d)
      row.out (flow i j n L f (s'+1)) where
  toNode := h.hopNode
  slot := by evt []; simp [Relay.Hop.outs]
  data := (h.hopBranch n).disk hL
  safe := ⟨_, h.flow_safe hL h.lt⟩
  twist moves := by
    simpa only [badge_succ] using h.next (L := fun _ => L) moves

end Station

theorem Uses.echo (h : Uses k i) (hL : Input p L f d) :
    Echo k (finalGate i) f (finalFeed i n L f d) [] (letterOut i L f n d) where
  toNode := h.node
  slot := .all (final_out i)
  data := h.disk hL
  safe := ⟨_, h.safe span_p (h.disk hL)⟩
  twist moves := (GateTwist.law moves n).twist_step final_receipt

/-! ### Flow slides -/

variable {L : ℋ (ℝ → Letter)} {F : ℋ (X 3)} {δ : ℋ ℝ} {v : ℋ (X 4)}

theorem Station.fuel (h : Station k i j s') (hs : Scan y F δ L f d) (b : Bool) :
    Ep.Safe (y-a) (-stepBudget) ((hop i j s').fuel b f n) :=
  (h.activeHop.fit_fuel n ⟨hs.span.width, hs.span.top⟩ hs.light b).safe.mono le_rfl (by price only)

theorem Station.moves (h : Station k i j s') (hs : Scan y F δ L f d) (hv : Slide y v)
    (ht : K.TrTwists ((badge i j s').proj.mv v) 0 (fun t => flow i j n (L t) f s')) :
    GateMoves y (hop i j s').gate (fun _ => f)
      (fun t => hopFeed i j s' n (L t) f d) v 0 := by
  refine (h.hopBranch n).moves hs hv (fun l hl => ?_)
  rcases Relay.leaf_cases hl with he | ⟨b, he⟩
  · evrw [he, ← h.badge_in]
    exact ht
  · evrw [he]
    simp only [hopFeed, Relay.Hop.feed_leg]
    exact (h.fuel hs b).trTwists hs.span.width
      ((h.hopNode.input (Relay.leaf_in ..)).reg.proj.mvFine hv.fine)

/-- On every chain follow velocities on a single screen through all hops.
Only on the red chain do we need these velocities to respect the scan: there
`matchForm` (in the final gate) ensures `hread`, since the chain ends at
`quartet.leaf 0`, also the slot's label at that gate. -/
theorem Slot.flow_twist (h : Slot k i j) (hs : Scan y F δ L f d)
    (hv : Slide y v)
    (hread : Ev (j = red) →
      Ev (F ⬝ᵥ inkLabel i j ((quartet.leaf 0).proj.mv v) = δ)) :
    ∀ s : ℋ ℕ, Ev (s ≤ (line i j).count) →
      K.TrTwists ((badge i j s).proj.mv v) 0 (fun t => flow i j n (L t) f s) := by
  refine h.travel ?_ ?_ fun _ st ht => st.next (st.moves hs hv ht)
  · intro s s' e; evrw [e]; exact id
  · exact (h.seed_twist hs _ (h.hero.reg.proj.mvFine hv.fine) hread).vel
      (h.path hv.tangent)

theorem Slot.read (h : Slot k i j) (hv : Slide y v) (he : matchForm F δ v) :
    Ev (F ⬝ᵥ inkLabel i j (((finalGate i).label j).proj.mv v) = δ) := by
  evt [h.ink_proj hv.tangent, he] with ink he
  rwa [ink]

theorem Station.hopMoving (h : Station k i j s') (hpos : Ev (0 < s')) (n : ℋ ℤ) :
    Moving k (hop i j s').gate (hopFeed i j s' n) where
  toBranch := h.hopBranch n
  move hs := by
    intro v hv he
    refine h.moves hs hv (h.flow_twist hs hv (fun hj => ?_) s' h.le)
    evt [hj, h.red_eq, h.read hv he] with hj label read
    rw [hj, label] at read
    rwa [hj]
  foreign hs t l hl hz := by
    rcases Relay.leaf_cases hl with e | ⟨b, e⟩
    · exfalso
      apply Ev.not_iff.mp hz
      evt [e, hpos]
      rw [e, Relay.Hop.consumes_zero, Relay.Hop.zone]
      exact ((line i j).station_zone hpos).trans
        ((line i j).station_zone (Nat.succ_pos s')).symm
    · evrw [e]
      simp only [hopFeed, Relay.Hop.feed_leg]
      exact h.fuel hs b

/-- For general chains, we don't assume label alignment to the final gate.
To test a velocity at token output we lift via the chain's own end label. -/
theorem Slot.gain_twist (h : Slot k i j) (hs : Scan y F δ L f d)
    {w : ℋ (X 3)} (hw : K.Fine (y-a) w) (he : Ev (F ⬝ᵥ inkLabel i j w = δ)) :
    K.TrTwists w 0 (fun t => finalFeed i n (L t) f d j) := by
  have hv : Slide y (((quartet.leaf 0).screen finalScreen).mv w) :=
    ⟨h.hero.bd.mvFine hw, h.hero.tangent w⟩
  refine ((h.flow_twist (n := n) hs hv (fun _ => ?_) _ (.all le_rfl)).vel ?_).congr
    (fun t _ => h.feed.mono fun e => e.symm)
  · evt [h.hero.proj_screen w, he] with p he; rwa [p]
  · simpa only [badge_end] using h.hero.proj_screen w

omit [Ladder] [Ready] in
theorem Slot.socket (h : Slot k i j) :
    Ev ((finalGate i).consumes j = finalSocket i j) :=
  h.ne.mono fun e => ite_eq_right e

theorem Uses.moving (h : Uses k i) (n : ℋ ℤ) :
    Moving k (finalGate i) (finalFeed i n) where
  toBranch := h.branch n
  move hs := by
    intro v hv he
    refine (h.branch n).moves hs hv (fun j hj => ?_)
    have hw := (h.node.input hj).reg.proj.mvFine hv.fine
    rcases h.cases hj with slot | hd
    · exact slot.gain_twist hs hw (slot.read hv he)
    · revert hw; evrw [hd]
      exact (derate_safe hs.drive).trTwists hs.span.width
  foreign hs t j hj hz := by
    rcases h.cases hj with slot | hd
    · exfalso
      apply Ev.not_iff.mp hz
      evt [slot.socket] with eq; rw [eq]; rfl
    · evrw [hd]; exact derate_safe hs.drive

theorem receipt_scan (h : Uses k i) (hs : Scan y F δ L f d)
    (w : ℋ (X 3)) (hw : K.Fine (y-a) w) (he : Ev (F ⬝ᵥ (H.val⁻¹ • w) = δ))
    (m : ℋ ℤ) :
    K.Plots .arc (fun t z => letterOut i (L t) f n d m (z + t • w)) := by
  have hv : Slide y ((quartet.out.screen finalScreen).mv w) :=
    ⟨h.eye.bd.mvFine hw, h.eye.tangent w⟩
  have match' : matchForm F δ ((quartet.out.screen finalScreen).mv w) := by
    evt [he, h.eye.proj_screen w] with he p; rwa [p]
  have tw := (GateTwist.law ((h.moving n).move hs hv match') n).twist_step final_receipt
  have fin : K.TrTwists w 0 (fun t => letterOut i (L t) f n d) := tw.vel (by
    evt [h.eye.proj_screen w, h.law.out] with p e; rw [e, p, id_eq])
  exact trace_plain.mp fin m

end

/-! ### Flow localization

As with velocities, each chain has one screen center throughout. We lift at
the chain's end label. At the final gate itself, we use the center `point Y`
on the screen given by the prescribed physical target label. -/

omit [Epoch] in
theorem fundamental_local {A : ℋ Profile} {w : ℋ (X 3)} (h : K.Negl (A w)) (n : ℋ ℤ) :
    K.Negl (fundamental A n w) := by
  refine fun b => (h b).mono_left ?_
  evt []
  rw [fundamental_eval]
  split
  · exact le_rfl
  · split <;> simp

theorem Focus.center {Y Y' : ℋ (X 3)} (h : Focus Y d) (he : Ev (Y = Y')) : Focus Y' d :=
  fun n w hw => (h n w hw).congr (by evt [he]; rw [he])

def Local (Y : ℋ (X 3)) (P : ℋ Token.Scalar) : Prop :=
  ∀ w : ℋ (X 3), ¬ K.Negl (P w) → K.Bd radius (w-Y)

section
variable [Ladder] [Ready]

/-- The full pull maps some payload label to any requested leaf label. -/
theorem Slot.pull_surj (h : Slot k i j) (w : ℋ (X 3)) :
    ∃ z : ℋ (X 3), Ev ((line i j).pull.mv z = w) := by
  refine ⟨(line i j).pull.inv.mv w, ?_⟩
  evt [h.chain.mask.det.ne_zero] with hd
  rw [← Mat.mm_mv, Mat.mm_inv hd, Mat.one_mv]

theorem Slot.seed_focus (h : Slot k i j) (hL : Input p L f d) {Y : ℋ (X 3)}
    (hl : Local Y (letterPayload i L j)) :
    Focus ((line i j).pull.mv Y) (seed i j n L f) := by
  intro m w
  obtain ⟨z, e⟩ := h.pull_surj w
  evrw [← e]
  intro hw
  have hz : K.Bd radius (z - Y) := by
    by_contra hz
    apply hw
    refine fundamental_local (h.active.drive.local_zero (dac_low hL.range) hL.sharp n
      (h.payload hL.text) z (fun y hy => ?_)) m
    by_contra hn
    apply hz
    have dy := hy.mono (show -Dac.M ≤ radius by price only)
    simpa only [neg_sub, sub_add_sub_cancel] using dy.neg.add (hl y hn)
  simpa only [zero_add, Mat.mv_sub] using h.chain.mask.pull.mv hz

theorem Slot.flow_focus (h : Slot k i j) (hL : Input p L f d) (hc : Center Z)
    (hl : Local ((quartet.leaf 0).proj.mv Z) (letterPayload i L j)) :
    ∀ s : ℋ ℕ, Ev (s ≤ (line i j).count) →
      Focus ((badge i j s).proj.mv Z) (flow i j n L f s) := by
  refine h.travel ?_ ((h.seed_focus hL hl).center (h.path hc.tangent)) ?_
  · intro s s' e; evrw [e]; exact id
  intro s st ih
  simp only [badge_succ]
  refine (st.echo hL).single (.all rfl) (.all rfl) (j := leaf 0) ?_ hc
    (ih.center (by evt [st.badge_in] with e; rw [e]))
  change Ev (leaf 0 ∈ row.inputs)
  evt []; decide

theorem Slot.final_focus (h : Slot k i j) (hL : Input p L f d) {Y : ℋ (X 3)}
    (hy : K.Bd 0 Y) (hl : Local Y (letterPayload i L j)) :
    Focus Y (finalFeed i n L f d j) := by
  have e := h.hero.proj_screen Y
  have ff := h.flow_focus (n := n) hL (h.hero.center hy)
    (by evrw [e]; exact hl) _ (.all le_rfl)
  simp only [badge_end] at ff
  evrw [h.feed (n := n) (L := L) (f := f) (d := d)]
  exact ff.center e

/-- Empty signal follows every probe, hence gives no trace. -/
theorem Slot.blank (h : Slot k i j) (hL : Input p L f d) (he : Ev (letterPayload i L j = 0)) :
    K.TrVanish (finalFeed i n L f d j) := by
  intro m w
  by_contra hn
  have every (Y : X 3) : K.Bd radius (w - Y) :=
    h.final_focus hL (K.const_bd Y)
      (by evrw [he]; exact fun _ he => (he Negl.zero).elim) m w hn
  have one : K.Bd radius (1 : ℋ (X 3)) := by
    simpa using (every 0).sub (every 1)
  have bd : K.Bd radius (1 : ℋ ℝ) := one.coord 0
  vdom [bd]

end

theorem Uses.signal (h : Uses k i) (hj : Key i j) : Slot k i (1 :: j) :=
  ⟨h, (hj.ins 0).mono fun he => Finset.mem_erase.mpr ⟨by simp [driveLeaf], he⟩⟩

theorem Uses.mask (h : Uses k i) (hj : Key i j) : Slot k i (3 :: j) :=
  ⟨h, (hj.ins 2).mono fun he => Finset.mem_erase.mpr ⟨by simp [driveLeaf], he⟩⟩

omit [Epoch] in
theorem signal_ink [Cur] (i : Fibre) (L : Letter) (j : Addr) (y : X 3) :
    letterInk i L (1 :: j) y = K.val⁻¹ • L.line i j y := rfl

theorem receipt_blank [Ladder] [Ready] (h : Uses k i) (hL : Input p L f d) (h0 : Ev (L.text = 0)) :
    K.TrVanish (letterOut i L f n d) := by
  refine (h.echo hL).blank (fun j hj => (h.signal hj).blank hL ?_)
  evt [h0]
  funext w
  simp [letterPayload, signal_ink, Letter.line, h0]

omit [Epoch] in
theorem signal_negl (i : ℋ Fibre) (L : ℋ Letter) (j : ℋ Addr) (y : ℋ (X 3))
    (h : ∀ b : Bool, K.Negl (L.text b y)) :
    K.Negl (letterInk i L (1 :: j) y) := by
  have part (b : Bool) : K.Negl ((if i.key b = j then L.text b else 0) y) := by
    refine fun q => (h b q).mono_left ?_
    evt []; split <;> simp
  have line : K.Negl (L.line i j y) := (part false).add (part true)
  have inv : K.Bd 0 K.val⁻¹ := by vdom
  intro q
  simp only [signal_ink]
  exact (inv.smul (line q)).mono (by simp)

/-- The screen center for physical label Y. -/
def point [Cur] (Y : X 3) : X 4 :=
  (quartet.out.screen finalScreen).mv (H.val • Y)

variable {Y : ℋ (X 3)}

theorem Uses.point_proj [Ladder] [Ready] (h : Uses k i) (Y : ℋ (X 3)) :
    Ev (((finalGate i).label []).proj.mv (point Y) = H.val • Y) := by
  evt [h.law.out, h.eye.proj_screen (H.val • Y)] with e he
  rw [e]; exact he

section
variable [Ladder] [Ready]

theorem Slot.point_ink (h : Slot k i j) (w : ℋ (X 3)) :
    Ev (((finalGate i).label j).proj.mv (point (inkLabel i j w)) = w) := by
  have icon := h.node.input h.mem_in
  evt [h.eye.screen_proj (icon.tangent w), icon.proj_screen w] with h₀ h₁
  rw [inkLabel, point, smul_inv_smul₀ H.pos.ne', h₀, h₁]

theorem Slot.focus_ink (h : Slot k i j) (hL : Input p L f d) (hc : Center (point Y))
    (hs : ∀ y : ℋ (X 3), ¬ K.Bd (-r/2) (y-Y) → K.Negl (letterInk i L j y)) :
    Focus (((finalGate i).label j).proj.mv (point Y)) (finalFeed i n L f d j) := by
  have icon := h.node.input h.mem_in
  refine h.final_focus hL (hc.small icon) (fun w hn => ?_)
  have bw : K.Bd (-r/2) (inkLabel i j w - Y) :=
    of_not_not fun e => hn (hs _ e)
  refine ((icon.reg.proj.mv (h.eye.bd.mv (width_mag.1.smul bw))).mono
    (by simp [radius])).congr ?_
  evt [h.point_ink w] with he
  unfold point at *
  rw [smul_sub, Mat.mv_sub, Mat.mv_sub, he]

theorem Uses.focus (h : Uses k i) (hL : Input p L f d) (hb : Brief i Y L) :
    Focus (((finalGate i).label []).proj.mv (point Y)) (letterOut i L f n d) := by
  have hc : Center (point Y) :=
    h.eye.center ((width_mag.1.smul hb.small).mono (by price only))
  have sigs (j : ℋ Addr) (hj : Key i j) :=
    (h.signal hj).focus_ink (n := n) hL hc fun y hy =>
      signal_negl i L j y (fun b => hb.text b y hy)
  by_cases dbl : Ev i.doubled
  · exact (h.echo hL).paired hc fun j hj =>
      ⟨sigs j hj, (h.mask hj).focus_ink hL hc (hb.mask dbl)⟩
  rw [← Ev.not_iff] at dbl
  refine (h.echo hL).single ?_ ?_ ?_ hc (sigs [] (.all i.nil_mem))
  · evt [dbl]
    change i.starGate.keys = {[]}
    ext
    simp [i.mem_keys, dbl]
  · evt []; rw [final_row]
  · evt []; rw [final_row]; decide

theorem receipt_tube (h : Uses k i) (hL : Input p L f d) (hb : Brief i Y L)
    (w : ℋ (X 3)) (hw : ¬ K.Bd (-r/2) (H.val⁻¹ • w - Y)) (m : ℋ ℤ) :
    K.Negl (letterOut i L f n d m w) := by
  by_contra hn
  refine hw (((narrow.smul (h.focus hL hb m w hn)).mono (by price only)).congr ?_)
  evt [h.point_proj Y] with e
  rw [e, smul_sub, inv_smul_smul₀ H.pos.ne']

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lane
