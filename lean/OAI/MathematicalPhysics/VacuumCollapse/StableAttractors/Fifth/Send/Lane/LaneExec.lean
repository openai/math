module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlantSupplyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lane.LaneTree
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.GateRoot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamFlow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistInvariant
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras

/-!
# Single-lane laws

Assemble the tree estimates of LaneTree. Two further arguments:

* Actual execution: combine token programs and use their delivery guarantees.
  At high cap control all actual inputs; at ceiling cap the tree outputs
  approximate actual through order `s`. Use zero instead of the tree reading
  at first hop (actual is small enough there). See `Source.report` for
  dispatch.
* Scalar address (early fibres): propagates through the tree because the
  whole quartet shares a coordinate. Inside gates, a spacetime slice over
  one address coset is stable along every ray, so supports a local propagation
  argument.

`solved` for use by LaneAPI.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lane

set_option autoImplicit false

open scoped EvRW Price

open Ep Scale
open scoped Accelerate

variable [Epoch]
variable {k : Bool} {i : ℋ Fibre} {j : ℋ Addr} {n : ℋ ℤ} {s' : ℋ ℕ}
variable {f : ℋ LF} {C : ℋ Cell} {g : ℋ Gate} {U : ℋ FeedAt}

section Actual

/-! ## The program -/

abbrev Letters := Fibre → Letter

section
variable [Cur]

def planSlot (L : Letters) (i : Fibre) (j : Addr) : Witness :=
  (senderToken i j).program (fun _ => letterPayload i (L i) j)

def planBlock (L : Letters) (i : Fibre) : Witness :=
  Witness.assemble i.slots (fun j => (senderToken i j).layout) (planSlot L i)

/-- Parallel program from all the sender tokens. -/
def plan (L : Letters) : Witness := Witness.assemble fibres fibreBlock (planBlock L)

end

abbrev Texts (L : ℋ Letters) :=
  ∀ i : ℋ Fibre, Ev (i ∈ fibres) → LetterBand flashTop (L i)

/-- Run with this program installed, in the regime of the `Staged` estimates. -/
structure Planned (L : ℋ Letters) (k : Bool) (x : ℝ) (W : ℋ Witness) (f : ℋ LF) (d : ℋ Cuts) : Prop
    extends SetUp (plan L) k x W f d where
  texts : Texts L

variable {x : ℝ} {L : ℋ Letters} {d : ℋ Cuts} {W : ℋ Witness}

theorem cert_final (i : ℋ Fibre) (w : ℋ Witness) : Cert {finalGate i} w := by
  refine Cert.empty ?_
  evt []
  simp [Layout.gives, Gate.give, Gate.links, finalGate]

section
variable [Ladder] [Ready]

theorem Slot.target (h : Slot k i j) (hl : Texts L) :
    Token.Target Token.band Token.minimum (letterPayload i (L i) j) :=
  (h.payload (hl i h.mem)).mono le_rfl (by norm_num [Token.minimum, letterFloor])

theorem built : Installed (∑ i ∈ fibres, fibreBlock i) :=
  installed_sender.sub (FinalKit.layout.mono fun e => e.ge)

theorem plan_cert (hl : Texts L) : Cert senderLayout (plan L) := by
  evrw [FinalKit.layout]
  refine Cert.assemble built ?_
  intro i hi
  obtain ⟨k, hk⟩ := Ev.exists_const i.sender
  refine (Cert.assemble (built.item hi).left ?_).pair (cert_final _ _) .refl .refl
  intro j hj
  have slot : Slot k i j := ⟨⟨hi, hk⟩, hj⟩
  exact slot.active.cert fun _ => slot.target hl

theorem Slot.delivery [SupplyKit] (h : Slot k i j) (hs : Planned L k x W f d) :
    Token.Delivery (senderToken i j) (fun _ => letterPayload i (L i) j) (plantRun W f d) := by
  apply h.active.delivers (fun _ => h.target hs.texts)
  have supply := (SupplyKit.stats hs.ok).supply.sub installed_sender hs.stores
  have block := supply.sub (hv := Stores.item (V := planBlock L) built h.mem) (by
    evrw [FinalKit.layout]
    evt [h.mem] with hi
    exact Finset.single_le_sum (fun _ _ => zero_le) hi)
  exact block.sub (by
    evt [h.slot] with hj
    exact (Finset.single_le_sum (f := fun j => (senderToken i j).layout)
      (fun _ _ => zero_le) hj).trans le_self_add)
    (Stores.item (built.item h.mem).left h.slot)

end

/-! ## Actual feeds -/

abbrev roof (x : ℝ) := max x (m+a)

namespace Planned

theorem trace (hs : Planned L k x W f d) (i : ℋ Fibre) (n : ℋ ℤ) :
    TraceOK x 0 (portDrive k d i n) := by
  cases k
  · exact .zero
  · exact hs.drive rfl _ _

theorem exec [SupplyKit] (hs : Planned L k x W f d) : Exec 0.051 (plantRun W f d) :=
  (SupplyKit.stats hs.ok).exec

variable [Ladder]

theorem span (hs : Planned L k x W f d) : Span (roof x) :=
  ⟨le_max_of_le_right (by price only), max_le hs.range.2 (by price only)⟩

theorem lf' (hs : Planned L k x W f d) : LFGood (roof x) 1.008 f :=
  hs.lf.mono le_rfl (le_max_left ..) (by price only)

theorem input (hs : Planned L k ceiling W f d) (h : Uses k i) (n : ℋ ℤ) :
    Input ceiling (L i) f (portDrive k d i n) where
  range := ⟨by price only, le_rfl⟩
  text := hs.texts i h.mem
  low := by
    have he : flashTop ≤ ceiling := by unfold flashTop; price only
    have b := hs.texts i h.mem
    exact ⟨fun i => Token.Target.mono (b.msg i) he le_rfl, Token.Target.mono b.mask he le_rfl⟩
  lf := hs.lf.mono le_rfl le_rfl (by price only)
  drive := hs.trace i n

omit [Ladder] in
theorem full (hs : Planned L k x W f d) : Dac.FullLF (x-a) (plantRun W f d).lf := by
  unfold Dac.FullLF; rw [sub_add_cancel]; exact hs.lf

theorem light (hs : Planned L k x W f d) : Relay.Light (roof x - a) f := by
  unfold Relay.Light; rw [sub_add_cancel]
  exact hs.lf'.mono le_rfl le_rfl (by norm_num)

end Planned

theorem lf_self {c : ℝ} : lfView.Bd c (f-f) := by
  simp only [sub_self]
  exact fun _ _ => Gauge.Dom.zero

section
variable [Ladder] [Ready] [SupplyKit]

namespace Slot

theorem caps (h : Slot k i j) (hs : Planned L k x W f d) (n : ℋ ℤ) :
    Relay.Allowed (roof x - a) ((plantRun W f d).take (line i j).input n) ∧
    Ep.Safe (roof x - a) (-stepBudget) ((plantRun W f d).give (senderToken i j).out n) := by
  have high : Dac.High (roof x - a) :=
    ⟨le_sub_iff_add_le.mpr (le_max_right ..), by rw [sub_add_cancel]; exact hs.span.2⟩
  have lf : Dac.FullLF (roof x - a) (plantRun W f d).lf := by
    unfold Dac.FullLF; rw [sub_add_cancel]
    exact hs.lf.mono le_rfl (le_max_left ..) le_rfl
  obtain ⟨take, give⟩ := (h.delivery hs).caps high lf
  rw [sub_add_cancel] at take give
  exact ⟨(take n).safe.mono le_rfl (by price only), (give n).safe.mono le_rfl (by price only)⟩

theorem final_link (h : Slot k i j) (hs : Planned L k x W f d) (n : ℋ ℤ) :
    K.TrSimilar ((plantRun W f d).input (finalGate i) n j)
      ((plantRun W f d).give (senderToken i j).out n) := by
  have near := hs.exec.join (h.node.board.consumes h.mem_in)
    (by evt [h.socket] with e; simp [e, Socket.Open, finalSocket]) n
  change K.TrSimilar _ ((plantRun W f d).give (finalSocket i j) n)
  evrw [← h.socket]
  exact near

end Slot

omit [Epoch] [Ladder] [Ready] [SupplyKit] in
theorem doubled_late [Cur] (i : Fibre) (hi : i ∈ fibres) (hd : i.doubled) :
    i.spout ∈ drives ∧ i.sender = true := by
  cases i with
  | early => cases hd
  | late j _ => exact ⟨late_mem_fibres.mp hi, rfl⟩

omit [Ladder] [Ready] in
theorem Uses.final_drive (h : Uses k i) (hd : Ev (driveLeaf ∈ (finalGate i).ins)) :
    Ev ((plantRun W f d).input (finalGate i) n driveLeaf =
      derate (portDrive k d i n)) := by
  have both : Ev (used (.inr i.spout) ∧ k = true) := by
    evt [hd, h.mem, h.sender] with hd hm hk
    rw [← hk]
    exact doubled_late i hm (i.drive_mem.mp hd)
  evt [both, SupplyKit.jack_take W f d (both.mono fun h => h.1)] with both take
  have e : (finalGate i).consumes driveLeaf = jack (.inr i.spout) := rfl
  rw [Run.input, e, take, both.2]
  rfl

theorem Planned.transfer (hs : Planned L k x W f d) (hg : OnBoard g)
    (hj : Ev (j ∈ g.ins)) {v : ℋ HTrace}
    (hv : Ep.Safe (roof x - a) (-stepBudget) v)
    (he : K.TrSimilar ((plantRun W f d).input g n j) v) :
    Ep.Safe (roof x - a) (-stepBudget) ((plantRun W f d).input g n j) :=
  hv.of_similar (hs.exec.take (hg.consumes hj) n).safe he.symm

end

/-- Compare actual execution to a given branch: input control for the
cap argument, and at ceiling cap close to the tree feeds. The gate epoch
here is `t`; the final receipt epoch is `n`. -/
structure Shadow (k : Bool) (i : ℋ Fibre) (n : ℋ ℤ)
    (g : ℋ Gate) (t : ℋ ℤ) (U : ℋ FeedAt) : Prop where
  disk {L : ℋ Letters} {x : ℝ} {W : ℋ Witness} {f : ℋ LF} {d : ℋ Cuts}
      (hs : Planned L k x W f d) :
    Disk (roof x) g f ((plantRun W f d).input g t)
  close {L : ℋ Letters} {W : ℋ Witness} {f : ℋ LF} {d : ℋ Cuts}
      (hs : Planned L k ceiling W f d) (j : ℋ Addr) (hj : Ev (j ∈ g.ins)) :
    K.TrPays (80*s)
      ((plantRun W f d).input g t j - U (L i) f (portDrive k d i n) j)

section
variable [Ladder] [Ready] [SupplyKit]

theorem Uses.shadow (h : Uses k i) (n : ℋ ℤ) :
    Shadow k i n (finalGate i) n (finalFeed i n) where
  disk hs := by
    refine ⟨h.node.board, hs.span.2, le_rfl, hs.lf'.mono le_rfl le_rfl (by norm_num), fun hj => ?_⟩
    rcases h.cases hj with slot | hd
    · exact hs.transfer h.node.board hj (slot.caps hs n).2 (slot.final_link hs n)
    · revert hj; evrw [hd]; intro hj
      exact ((derate_safe (hs.trace i n)).mono (sub_le_sub_right (le_max_left ..) _) le_rfl).congr
        ((h.final_drive hj).mono fun e => e.symm)
  close {L W f d} hs j hj := by
    rcases h.cases hj with slot | hd
    · have near := (slot.delivery hs).gain
        (dac_low (hs.input h n).range) hs.full n
      refine (near.mono (by price only)).of_similar
        ((slot.final_link hs n).symm.sub (TrSimilar.of_eq ?_))
      exact slot.feed.mono fun e => e.symm
    · revert hj; evrw [hd]; intro hj
      exact TrPays.zero.congr ((h.final_drive hj).mono fun e => (sub_eq_zero.mpr e).symm)

abbrev asFlow [Cur] (r : Run) (i : Fibre) (j : Addr) (s : ℕ) (n : ℤ) : HTrace :=
  (line i j).flow r.lf (n - Token.ticks)
    (r.take (line i j).input (n - Token.ticks)) s

theorem Station.transit (h : Station k i j s') (hs : Planned L k x W f d)
    {l : ℋ Addr} (hl : Ev (l ∈ (hop i j s').gate.ins)) :
    K.TrSimilar ((plantRun W f d).input (hop i j s').gate (tick i j s' n) l)
      ((hop i j s').feed f (tick i j s' n) (asFlow (plantRun W f d) i j s' n) l) :=
  h.chain.transit (h.delivery hs).runs.bank (n-Token.ticks) h.lt hl

theorem Station.flow_close (h : Station k i j s') (hs : Planned L k ceiling W f d) :
    K.TrPays (80*s)
      (asFlow (plantRun W f d) i j s' n - flow i j n (L i) f s') := by
  have input := hs.input h.toUses n
  have near := (h.delivery hs).drive (dac_low input.range) hs.full n
  refine ((h.chain.transport (n-Token.ticks)).lip input.light' input.light'
    ((h.caps hs _).1.mono hs.span.top le_rfl)
    ((h.seed_safe input).mono input.span.top le_rfl) lf_self near h.le).mono (by price only)

theorem Station.hopShadow (h : Station k i j s') (n : ℋ ℤ) :
    Shadow k i n (hop i j s').gate (tick i j s' n) (hopFeed i j s' n) where
  disk hs := by
    have disk := h.disk_any (n := tick i j s' n) hs.span hs.light
      (h.flow_any (n := n - Token.ticks) hs.span hs.light (h.caps hs (n - Token.ticks)).1 h.le)
    exact ⟨disk.gate, disk.cap, disk.size, disk.lf, fun hl =>
      hs.transfer disk.gate hl (disk.input hl) (h.transit hs hl)⟩
  close hs l hl := by
    have sim := h.transit (n := n) hs hl
    refine TrPays.of_similar ?_ (sim.symm.sub .refl)
    rcases Relay.leaf_cases hl with e | ⟨b, e⟩
    · evrw [e]
      exact h.flow_close hs
    · evrw [e]
      simp only [hopFeed, Relay.Hop.feed_leg, sub_self]
      exact .zero

omit [SupplyKit] in
theorem Uses.print_eq (h : Uses k i) (r : ℋ Run) (n : ℋ ℤ) :
    Ev (r.printInput k n i.gate = finish i n r.lf (r.input (finalGate i) n)) := by
  evt [fibre_prints h.mem, h.sender, board_wf, h.node.board.get] with p e w hg
  rw [e] at p
  have hv : board.AtVertex (.print k) i.port := ⟨p.1, .inr (by simp [Board.arrival, p.2])⟩
  have hp : (Cell.print k n).port i.gate = i.port := hv.ofSlot_slot w
  have g : layout.get i.port.gate = _ := hg
  rw [Run.printInput, hp, g]
  rfl

theorem Uses.print_cap (h : Uses k i) (n : ℋ ℤ) (hs : Planned L k x W f d) :
    Ep.Safe (roof x - a) 30 ((plantRun W f d).printInput k n i.gate) := by
  refine ((h.safe (n := n) hs.span ((h.shadow n).disk hs)).mono le_rfl fee_ge).congr ?_
  exact (h.print_eq (plantRun W f d) n).mono fun e => e.symm

theorem Uses.print_close (h : Uses k i) (n : ℋ ℤ) (hs : Planned L k ceiling W f d) :
    K.TrPays s
      ((plantRun W f d).printInput k n i.gate - letterOut i (L i) f n (portDrive k d i n)) := by
  have sh := h.shadow n
  have near := ((h.rule n).lip (sh.disk hs).core_top (h.disk (hs.input h n)).core_top
    lf_self (sh.close hs)).smul (Uses.discount k)
  refine (near.mono (by price only [(toll_range k).1])).congr ?_
  evt [h.print_eq (plantRun W f d) n] with e
  rw [smul_sub, Uses.cancel, Uses.cancel, e]
  rfl

end

/-! ## Hardware residues -/

theorem residue [Designed] (hc : OverGate C g) (r : ℋ Run)
    {t : ℋ ℤ} (he : Ev (C.ep = t)) :
    Ev (r.residue C = unC (LFRun g r.lf (r.input g t) C .rem)) := by
  evt [Run.journal_gate r hc.gate hc.vertex, he] with e he
  rw [Run.residue, e, he]
  rfl

theorem bd_real {F : ℋ CTenF} (h : (Cell.view C).Bd x F) :
    (Cell.view C).Bd x (unC F) :=
  fun y hy => (h y hy).clm (.piMap fun _ => Complex.reCLM)

def report [Cur] (g : Gate) (C : Cell) (U : FeedAt) : Report :=
  fun L f d => LFRun g f (U L f d) C .rem

variable {t : ℋ ℤ}

/-- A lane report explains the actual residue (at ceiling). -/
def Explains (k : Bool) (i : ℋ Fibre) (n : ℋ ℤ) (C : ℋ Cell) (R : ℋ Report) :=
  ∀ {L : ℋ Letters} {W : ℋ Witness} {f : ℋ LF} {d : ℋ Cuts},
    Planned L k ceiling W f d →
      (Cell.view C).Bd (-s)
        ((plantRun W f d).residue C - unC (R (L i) f (portDrive k d i n)))

section
variable [Ladder] [Ready]

theorem Shadow.cap (sh : Shadow k i n g t U) (hg : Node k g) (hc : OverGate C g)
    (he : Ev (C.ep = t)) (hs : Planned L k x W f d) :
    (Cell.view C).Cap (roof x) ((plantRun W f d).residue C) :=
  ((hg.band hc hs.span (sh.disk hs)).cap.map (.piMap fun _ => Complex.reCLM)).congr
    ((residue hc (plantRun W f d) he).mono fun h => h.symm)

theorem Shadow.explains (sh : Shadow k i n g t U) (h : Branch k g U)
    (hi : Uses k i) (hc : OverGate C g) (he : Ev (C.ep = t)) :
    Explains k i n C (report g C U) := by
  intro L W f d hs
  have near := (cell hc).lip (sh.disk hs).core_top (h.disk (hs.input hi n)).core_top
    lf_self (sh.close hs) h.power (tag := .rem) trivial
  refine (bd_real (near.mono ?_)).congr ?_
  · price only [(toll_range k).1]
  · evt [residue hc (plantRun W f d) he] with e
    rw [e]
    rfl

omit [Ready] in
/-- Any relay hop with a sufficiently expensive signal input can pay for
the low field to full accuracy on its own. Output stays expensive by the
calibration formula and the upper bound on delay. -/
theorem can_discard {r : ℋ Relay.Hop} (h : Relay.GoodHop r) (hi : Ev (2*s ≤ r.input.price)) :
    PowerLevel (2*s) r.gate C where
  short _ := .inl (by
    evt [hi]
    intro _ hj
    rcases (r.mem_ins _).mp hj with rfl | ⟨b, rfl⟩
    · rw [Relay.Hop.consumes_zero]
      exact fun _ => hi
    · rw [Relay.Hop.consumes_leg]
      intro h; cases h)
  long _ _ _ _ _ := by
    evt [hi, h.ends, h.delay, h.price] with hi ends delay pump
    rw [Relay.Hop.sends]
    unfold Relay.Hop.price at pump
    price only [hi, (abs_le.mp ends.extra).1, delay.2, pump.1]

/-- Thus the entry hop is disposable: it receives the expensive DAC socket. -/
theorem Station.entry_explains [SupplyKit] (h : Station k i j s') (he : Ev (s' = 0))
    (hc : OverGate C (hop i j s').gate) (ht : Ev (C.ep = tick i j s' n)) :
    Explains k i n C 0 := by
  intro L W f d hs
  have level : PowerLevel (2*s) (hop i j s').gate C := by
    apply can_discard h.activeHop.pass.toGoodHop
    evt [he]
    rw [he]
    change 2*s ≤ Dac.U + 4*ε
    price only
  have near := (cell hc).bd ((h.hopShadow n).disk hs) level (tag := .rem) trivial
  refine (bd_real (near.mono (by price only))).congr ?_
  evt [residue hc (plantRun W f d) ht] with e
  rw [e]
  change _ = _ - 0
  rw [sub_zero]
  rfl

end

/-- Classification of gate cells, including which receipt epoch n to use. -/
inductive Source (k : Bool) (C : ℋ Cell) : Prop
  | final {i : ℋ Fibre} (h : Uses k i) (hc : OverGate C (finalGate i))
  | station {i : ℋ Fibre} {j : ℋ Addr} {s' : ℋ ℕ}
      (h : Station k i j s') (hc : OverGate C (hop i j s').gate)
      (n : ℋ ℤ) (ht : Ev (C.ep = tick i j s' n))

theorem Source.cap [Ladder] [Ready] [SupplyKit] (src : Source k C) (hs : Planned L k x W f d) :
    (Cell.view C).Cap (roof x) ((plantRun W f d).residue C) := by
  cases src with
  | final h hc => exact (h.shadow C.ep).cap h.node hc (.all rfl) hs
  | station h hc n ht => exact (h.hopShadow n).cap h.hopNode hc ht hs

theorem source [Ladder] [Ready] (ok : Ev C.Ok)
    (hz : Ev (C.zone = .send k)) (hg : Ev (∃ j, C.vertex = .gate j)) : Source k C := by
  obtain ⟨g, hc⟩ := (over_cases ok).resolve_right (by
    rintro ⟨_, h⟩
    refine Ev.const_iff.mp ?_
    evt [hg, h.vertex] with hg hv
    rw [hv] at hg
    obtain ⟨_, e⟩ := hg
    cases e)
  have zone : Ev (g.zone = .send k) := by evrw [← hc.zone]; exact hz
  obtain ⟨i, hi, sender, cases⟩ := FinalKit.sender_cases hc.gate zone
  rcases cases with e | ⟨j, hj, s, hs, e⟩ <;> evrw [e] at hc
  · exact .final ⟨hi, sender⟩ hc
  · refine .station ⟨⟨⟨hi, sender⟩, hj⟩, hs⟩ hc
      (C.ep - (line i j).elapsed s + Token.ticks) ?_
    evt []
    rw [tick, add_sub_cancel_right, sub_add_cancel]

end Actual

section Address

/-! ## Address law at a gate

Address means first label coordinate (physical) up to the `-r/2`
tolerance; `Same` is agreement on one address coset. Propagate
agreement through a gate by taking the matching `Slice` of each
cell. It is stable under small perturbations and ray travel.
Thus the local solver applies within that slice.
-/

/-- On these gates, every label shares the first axis.
Addresses in physical units. -/
def Axis (L : Label) := ∀ v, L.proj.mv v 0 = v 1

structure Street (g : ℋ Gate) : Prop extends Node false g where
  axis {j : ℋ Addr} : Ev (j ∈ g.ports) → Ev (Axis (g.label j))

abbrev Near (α X : ℋ ℝ) := K.Bd (-r/2) (X-α)
abbrev ReadsAt (α : ℋ ℝ) (w : ℋ (X 3)) := Near α (H.val⁻¹ * w 0)

def Same (α : ℋ ℝ) (u v : ℋ HTrace) : Prop :=
  ∀ w : ℋ (X 3), ReadsAt α w → ∀ n : ℋ ℤ, K.Negl (u n w - v n w)

structure Pairing (α : ℋ ℝ) (g : ℋ Gate) (f : ℋ LF) (u v : ℋ Feed) : Prop
    extends Street g where
  du : Disk p g f u
  dv : Disk p g f v
  same {j : ℋ Addr} : Ev (j ∈ g.ins) → Same α (u j) (v j)

variable {α : ℋ ℝ}

theorem Same.refl (v : ℋ HTrace) : Same α v v := by
  intro _ _ _
  simp only [sub_self]
  exact .zero

def place [Cur] (C : Cell) (p : Port) (x : X 4) : ℝ :=
  H.val⁻¹ * toLocal p C.vertex ((C.tube p).labels x) 0

structure Slice (α : ℋ ℝ) (C : ℋ Cell) (x : ℋ (X 4)) : Prop where
  mem : (Cell.view C).has x
  near {p : ℋ Port} : Ev (C.Has p) → Near α (place C p x)

section
variable {x y : ℋ (X 4)} {P : ℋ Port}
variable [BeamOK]

theorem Slice.ball (hx : Slice α C x) (he : K.Bd (-(e/2)) (y - x)) : Slice α C y where
  mem := Cell.view_ball hx.mem (he.mono (by have : Ladder := inferInstance; price only))
  near {p} hp := by
    refine Bd.hop ?_ (hx.near hp)
    have : Ladder := inferInstance
    have lab := (Cell.back_close hp (Cell.view_inside hx.mem hp) (by price only) he).2.tail
    obtain ⟨t, h, e'⟩ := local_tx (hp.mono Cell.Has.vertex)
    have b := narrow.mul ((h.linear.mv₀ ((K.pow_mag a).bd.smul lab)).coord 0)
    refine (b.mono (show _ ≤ -r/2 by price only)).congr ?_
    evt [e']
    simp only [place, e'.1, Tx.go]
    rw [← mul_sub, ← Pi.sub_apply, add_sub_add_right_eq_sub,
      ← Mat.mv_sub, ← smul_sub]
    rfl

variable [GateInterfaces]

theorem Street.root_near (h : Street g) (hc : GateRoot C g)
    (hx : (Cell.view C).has x) (hp : Ev (C.Has P)) :
    Near ((sillAt g.addr C.ep).coords x 1) (place C P x) := by
  have hi : Ev (C.slot P ∈ g.ports) := by
    evt [hp, hc.slots, cellNet] with hp s net
    rw [← s]
    exact hp.slot
  have b := narrow.mul ((hc.label hi hx).coord 0)
  have : Ladder := inferInstance
  refine (b.mono (show _ ≤ -r/2 by price only)).congr ?_
  evt [hp, h.axis hi, cellNet] with hp axis net
  rw [hp.port, Pi.sub_apply, axis, Pi.smul_apply, smul_eq_mul, mul_sub,
    inv_mul_cancel_left₀ H.pos.ne']
  rfl

/-- Any one port computes the address:
on legs it's unique, on root they all agree by the sill. -/
theorem Street.slice (h : Street g) (hc : OverGate C g)
    (hx : (Cell.view C).has x) (hp : Ev (C.Has P))
    (hne : Near α (place C P x)) : Slice α C x := by
  refine ⟨hx, ?_⟩
  intro q hq
  by_cases leg : Ev (C.leg = none)
  · have root : GateRoot C g := ⟨h.board, hc.vertex, leg⟩
    exact (h.root_near root hx hq).hop ((h.root_near root hx hp).back.hop hne)
  · have : Ev (P = q) := by
      evt [hp, hq, Ev.not_iff.mpr leg] with hp hq leg
      exact Option.some.inj ((hp.leg leg).symm.trans (hq.leg leg))
    evrw [← this]
    exact hne

theorem Street.exists_slice (h : Street g) (hc : OverGate C g)
    (hx : (Cell.view C).has x) : ∃ α, Slice α C x := by
  obtain ⟨p, hp, _⟩ := id hx
  exact ⟨_, h.slice hc hx hp Bd.stay⟩

structure TwinRun (α : ℋ ℝ) (C : ℋ Cell) (a b : ℋ Page) : Prop where
  field {x : ℋ (X 4)} : Slice α C x → ∀ (tag : FieldTag) (q : ℋ Far.Charge),
    Ev (q ∈ carrier.charges) → K.Negl (a tag q x - b tag q x)

structure TwinUse (α : ℋ ℝ) (C : ℋ Cell) (f : ℋ LF) (a b : ℋ Feed) : Prop where
  both {j : ℋ Addr} : Ev (j ∈ C.inputs) →
    Same α (C.useAct f a j) (C.useAct f b j) ∧ Same α (C.useCmp f a j) (C.useCmp f b j)

variable {u v : ℋ Feed}

/-- Within one cell: agreement on the two traces implies agreement
of all fields on the slice. -/
theorem Pairing.twinRun [PriceCells] (h : Pairing α g f u v) (hc : OverGate C g)
    (hu : TwinUse α C f (g.unprice u) (g.unprice v)) :
    TwinRun α C (C.run f (g.unprice u)) (C.run f (g.unprice v)) where
  field {x} hx tag q hq := by
    have cap := core_cap
    have lf := h.du.core_top.core_lf cap
    have r := cell hc
    intro d
    refine View.Bd.bare_val (d := (Cell.view C).restrict (Slice α C)) ((Cell.solve_local hc.ok lf
      (r.diskAct h.du.core_top cap) (r.diskCmp h.du.core_top cap)
      (r.diskAct h.dv.core_top cap) (r.diskCmp h.dv.core_top cap)
      (Slice α C) (fun _ => Slice.mem) (fun _ _ => Slice.ball)
      ?_ tag q hq).bd d) x ⟨hx.mem, hx⟩
    intro y P n hy ho
    -- Need agreement at the corresponding labels, and stay in
    -- the slice all the way back: address follows the P label.
    obtain ⟨hp, _, lab, _⟩ := (Cell.charge hy.mem).harmonic.mp ho
    left
    constructor
    · intro t ht
      have passage : Cell.Passage C P ((C.tube P).time y) ((C.tube P).labels y) :=
        ⟨hp, Cell.view_window hy.mem hp, Cell.opening_a lab⟩
      have t' := passage.shorter ht
      apply h.slice hc t'.at_view hp
      refine (hy.near hp).congr ?_
      evt [t'.back] with e
      simp only [place, Duct.labels] at e ⊢
      rw [e, X.tail_cons]
    · intro hi
      exact ⟨(hu.both hi).1 _ (hy.near hp) _, (hu.both hi).2 _ (hy.near hp) _⟩

def Fixed [Cur] (C : Cell) (j : Addr) : Prop :=
  let r := C.outCut (C.port j)
  toLocal r.port C.vertex = toLocal r.port r.vertex

/-- Conversely, fields agreeing on the slice give output traces
agreeing on the address (when this output still uses the local label). -/
theorem Street.give (h : Street g) (hc : OverGate C g) {b b' : ℋ Page} (hb : TwinRun α C b b')
    (hj : Ev (j ∈ C.slots)) (hf : Ev (Fixed C j)) (tag : FieldTag) :
    Same α (C.give (b tag) j) (C.give (b' tag) j) := by
  let r : ℋ RayCut := C.outCut (C.port j)
  have hr := Cell.has_outCut (Cell.slot_has hc.ok hj)
  intro Y hy n
  suffices a : K.Negl (r.grab (b tag - b' tag) n Y) by
    refine a.congr ?_
    evt []
    rw [(Cell.grab_linear r).map_sub, Cell.give_grab, Cell.give_grab]
    rfl
  apply hr.grab_negl
  intro read
  refine hb.field (h.slice hc (hr.at_view read.op) hr.port ?_) tag _ read.mem
  refine hy.congr ?_
  evt [hf, hr.back_point read.op, to_from hr.vertex] with hf e t
  change toLocal _ _ = _ at hf
  rw [place, hf, Duct.labels, e, X.tail_cons, Cell.labelOf, t]

omit [BeamOK] [GateInterfaces] in
theorem Same.scale {u v : ℋ HTrace} (h : Same α u v) {b : ℝ} {d : ℋ ℝ} (hd : K.Bd b d) :
    Same α (d • u) (d • v) :=
  fun w hw n => hd.modt.smul_negl_sub (h w hw n)

omit [GateInterfaces] in
theorem Pairing.useRoot (h : Pairing α g f u v) (hc : OverGate C g) :
    TwinUse α C.root f (g.unprice u) (g.unprice v) where
  both {j} hj := by
    evrw [hc.inputs] at hj
    have hu : Same α (g.unprice u j) (g.unprice v j) :=
      (h.same hj).scale (h.board.consumes hj).core_raw
    refine ⟨hu, ?_⟩
    change Same α (C.pumps _ _) (C.pumps _ _)
    unfold Cell.pumps
    obtain ⟨b, hb⟩ := Ev.exists_const (C.strong j)
    evrw [hb]
    cases b
    · exact Same.refl _
    · exact hu

variable [PriceCells]

/-- Thus agreement propagates through the root and then the legs. -/
theorem Pairing.run (h : Pairing α g f u v) (hc : OverGate C g) :
    TwinRun α C (C.run f (g.unprice u)) (C.run f (g.unprice v)) := by
  apply h.twinRun hc
  constructor
  intro j hj
  change Same α (C.via _ _ _) (C.via _ _ _) ∧ Same α (C.via _ _ _) (C.via _ _ _)
  -- Either both uses are root feeds, or both come from root outputs.
  rcases Cell.via_cases hc.ok hj with ⟨input, e⟩ | ⟨slot, e⟩ <;> evrw [e]
  · exact (h.useRoot hc).both input
  have tr := h.twinRun hc.root (h.useRoot hc)
  have fixed : Ev (Fixed C.root j) := by
    evt []
    simp only [Fixed, Cell.outCut]
    split <;> rfl
  exact ⟨h.give hc.root tr slot fixed .act, h.give hc.root tr slot fixed .cmp⟩

theorem Pairing.step (h : Pairing α g f u v) (n : ℋ ℤ) (hj : Ev (j ∈ g.outs)) :
    Same α (Ep.step f g n (g.unprice u) j) (Ep.step f g n (g.unprice v) j) := by
  have hc := over_flight h.board hj n
  refine h.give hc (h.run hc) Cell.flight_slot ?_ .act
  evt [hj, h.board, h.tx, cellNet] with hj hg tx net
  have hp := (CellNet.wired.hasOut hg).mpr hj
  have id : optic.tx (g.port j) = _ := (CellNet.wired.tx hg).trans (tx j)
  have localId (v : Vertex) : toLocal (g.port j) v = (H.val • ·) := by
    funext y
    cases v <;> simp [toLocal, id, Tx.go, Mat.one_mv]
  have e : (Cell.flight (g.port j) n).port j = g.port j := Cell.port_flight hp n
  simp only [Fixed, e, Cell.outCut]
  split <;> simp only [localId]

theorem Pairing.priced (h : Pairing α g f u v) (n : ℋ ℤ) (hj : Ev (j ∈ g.links)) :
    Same α (g.step f n u j) (g.step f n v j) :=
  (h.step n (hj.mono fun hj => (Finset.mem_filter.mp hj).1)).scale
    (h.board.sends hj).core_priced

end

/-! ## Address propagation through tree

The common-coordinate property at every early gate comes directly
from the quartet definition. Thus agreement on an address coset
propagates from payload (`ink_address`) to seed (`Slot.seed_same`)
through the hops (`Slot.flow_same`) to the final feeds (`Uses.finalPair`).
-/

omit [Epoch] in
theorem axis_fin (a b : ℝ) : Axis (finLabel a b) := by
  intro v
  rw [Mat.mv, Fin.sum_univ_four]
  change 0 * v 0 + 1 * v 1 + 0 * v 2 + 0 * v 3 = _
  simp

omit [Epoch] in
theorem axis_leaf (l : Fin 3) : Axis (quartet.leaf l) := by
  fin_cases l <;> exact axis_fin _ _

omit [Epoch] in
theorem axis_out : Axis quartet.out := axis_fin _ _

theorem badge_axis [Cur] (i : Fibre) (j : Addr) (s : ℕ) : Axis (badge i j s) := by
  unfold badge
  split
  · exact axis_leaf 0
  · exact axis_out

theorem relay_axis [Cur] (n : ℕ) (l : Far.RayId 3) : Axis ((senderRelay n).P.atLeg l) := by
  simp only [senderRelay]
  split <;> rcases l with _ | l
  · exact axis_leaf 0
  · fin_cases l <;> exact axis_fin _ _
  · exact axis_out
  · exact axis_leaf l

section
variable [Ladder] [Ready]

theorem Station.hopStreet (h : Station false i j s') :
    Street (hop i j s').gate := by
  refine ⟨h.hopNode, fun hx => ?_⟩
  obtain ⟨l, e⟩ := Relay.port_label hx
  evt [e]; rw [e]
  exact relay_axis ((line i j).count - (s'+1)) l

theorem Uses.street (h : Uses false i) : Street (finalGate i) := by
  refine ⟨h.node, fun hx => ?_⟩
  evt [hx, h.mem, h.sender, h.law.out, h.law.signal] with hx hi sender out signal
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨k, hk, l, e⟩ := i.mem_ins.mp h
    rcases (i.mem_keys k).mp hk with rfl | hd
    · rw [← e, signal]; exact axis_leaf l
    · have t := (doubled_late i hi hd.2).2
      rw [sender] at t
      cases t
  · simp only [finalGate, i.outs, Finset.mem_singleton] at h
    rw [h, out]
    exact axis_out

theorem Slot.ink_axis (h : Slot false i j) (w : ℋ (X 3)) :
    Ev (inkLabel i j w 0 = H.val⁻¹ * w 0) := by
  have icon := h.node.input h.mem_in
  have axis := h.street.axis (h.mem_in.mono fun e => Finset.mem_union_left _ e)
  evt [icon.proj_screen w, axis] with proj axis
  have a := congrFun proj 0
  rw [axis] at a
  rw [inkLabel, Pi.smul_apply, smul_eq_mul, axis_out, a]

theorem Slot.path_axis (h : Slot false i j) (w : ℋ (X 3)) :
    Ev ((line i j).pull.mv w 0 = w 0) := by
  evt [h.path (h.hero.tangent w), h.hero.proj_screen w] with path proj
  rw [proj] at path
  have a := congrFun proj 0
  rw [axis_leaf] at a
  rw [path, badge_axis, a]

end

omit [Epoch] in
theorem ink_address (i : ℋ Fibre) {L L' : ℋ Letter} (z : ℋ (X 3))
    (hm : Ev (L.mask = L'.mask)) (ht : ∀ b : Bool, K.Negl (L.text b z - L'.text b z)) :
    K.Negl (letterInk i L j z - letterInk i L' j z) := by
  let D : ℋ Letter := ⟨L.text - L'.text, 0⟩
  refine fun q => (signal_negl i D j.tail z ht q).mono_left ?_
  evt [hm]
  rw [← Pi.sub_apply, signal_ink, letterInk, letterInk, hm, ite_sub_ite, sub_self]
  split
  · rw [← smul_sub]
    unfold Letter.line
    rw [add_sub_add_comm, ite_sub_ite, ite_sub_ite, sub_self]
    exact le_rfl
  · rw [Pi.zero_apply, norm_zero]
    exact norm_nonneg _

section
variable [BeamOK] [Ready] {L L' : ℋ Letter} {d : ℋ HTrace}

structure Twin (α : ℋ ℝ) (L L' : ℋ Letter) (f : ℋ LF) (d : ℋ HTrace) : Prop where
  left : Input p L f d
  right : Input p L' f d
  agree : Agree α L L'

theorem Slot.seed_same (h : Slot false i j) (ht : Twin α L L' f d) :
    Same α (seed i j n L f) (seed i j n L' f) := by
  intro w
  obtain ⟨z, e⟩ := h.pull_surj w
  evrw [← e]
  intro hw m
  unfold seed
  simp only [← Pi.sub_apply, ← fundamental_sub]
  apply fundamental_local
  -- Apply token locality to the difference payload: it's negligible
  -- in the required ball since all ink labels there read at the address.
  let D : ℋ Token.Scalar := letterPayload i L j - letterPayload i L' j
  have bl := h.payload ht.left.text
  have br := h.payload ht.right.text
  have bd : Token.Target Token.band letterFloor D :=
    fun z => (bl z).sub (br z)
  have low := dac_low ht.left.range
  have ad := h.active.drive.add low ht.left.sharp n bd br ((line i j).pull.mv z)
  have zero := h.active.drive.local_zero low ht.left.sharp n bd z
  have near (y : ℋ (X 3)) (hy : K.Bd (-Dac.M) (y-z)) :
      Near α (inkLabel i j y 0) := by
    refine Bd.hop ?_ hw
    have : Ladder := inferInstance
    refine ((narrow.mul (hy.coord 0)).mono (show _ ≤ -r/2 by price only)).congr ?_
    evt [h.path_axis z, h.ink_axis y] with p e
    rw [p, e, Pi.sub_apply, mul_sub]
  specialize zero (fun y hy =>
    ink_address i _ ht.agree.mask (fun b => ht.agree.text b _ (near y hy)))
  refine (ad.add zero).congr ?_
  evt []
  simp only [D, sub_add_cancel, Pi.sub_apply, Pi.add_apply, line]
  abel

theorem Station.pair (h : Station false i j s') (ht : Twin α L L' f d)
    (hs : Same α (flow i j n L f s') (flow i j n L' f s')) :
    Pairing α (hop i j s').gate f (hopFeed i j s' n L f d) (hopFeed i j s' n L' f d) := by
  refine ⟨h.hopStreet, (h.hopBranch _).disk ht.left, (h.hopBranch _).disk ht.right, fun hj => ?_⟩
  rcases Relay.leaf_cases hj with e | ⟨b, e⟩
  · evrw [e]; exact hs
  · evrw [e]; simp only [hopFeed, Relay.Hop.feed_leg]; exact .refl _

variable [GateInterfaces]

theorem Slot.flow_same (h : Slot false i j) (ht : Twin α L L' f d) :
    ∀ s : ℋ ℕ, Ev (s ≤ (line i j).count) →
      Same α (flow i j n L f s) (flow i j n L' f s) := by
  refine h.travel ?_ (h.seed_same ht) ?_
  · intro s s' e; evrw [e]; exact id
  intro s st ih
  exact (st.pair ht ih).priced (tick i j s n) (Relay.hlink _)

theorem Uses.finalPair (h : Uses false i) (ht : Twin α L L' f d) (n : ℋ ℤ) :
    Pairing α (finalGate i) f (finalFeed i n L f d) (finalFeed i n L' f d) := by
  refine ⟨h.street, h.disk ht.left, h.disk ht.right, fun hj => ?_⟩
  rcases h.cases hj with slot | hd
  · evrw [slot.feed (n := n) (L := L) (f := f) (d := d),
          slot.feed (n := n) (L := L') (f := f) (d := d)]
    exact slot.flow_same ht _ (.all le_rfl)
  · evrw [hd]; exact Same.refl (derate d)

end

end Address

/-! ## Assembly -/

theorem silent : ReportLaw C k 0 where
  band _ := View.Band.zero
  plot _ _ _ := Plot.zero
  address _ _ _ := ⟨0, fun _ _ _ _ _ _ _ => by simp only [Pi.zero_apply, sub_self]; exact Negl.zero⟩
  scan _ := ⟨fun _ _ => Plot.zero, fun _ _ => .zero⟩

variable [BeamOK] [Ready] [GateInterfaces]

theorem Moving.law (h : Moving k g U) (hc : OverGate C g)
    (addr : k = false →
      Street g ∧ ∀ {α : ℋ ℝ} {L L' : ℋ Letter} {f : ℋ LF} {d : ℋ HTrace},
        Twin α L L' f d → Pairing α g f (U L f d) (U L' f d)) :
    ReportLaw C k (report g C U) where
  band a := h.band hc a.span (h.disk a)
  plot a := (cell hc).plot (m := .arc) (fun t ht => h.disk (a.ok t ht))
    a.lf (h.plot a) .rem .lf (Cell.view_carrier C).low_mem
  address hk x hx := by
    obtain ⟨α, s⟩ := (addr hk).1.exists_slice hc hx
    exact ⟨α, fun _ _ _ _ a b c =>
      (((addr hk).2 ⟨a, b, c⟩).run hc).field s .rem .lf (Cell.view_carrier C).low_mem⟩
  scan hs := h.scan hc hs

variable [SupplyKit]

/-- Choose the report: silent on entry hop; on all other gates the
branch has both a shadow and movements, and (if early) an address law. -/
theorem Source.report (src : Source k C) :
    ∃ i : ℋ Fibre, ∃ n : ℋ ℤ, ∃ R : ℋ Report,
      Uses k i ∧ ReportLaw C k R ∧ Explains k i n C R := by
  cases src with
  | final h hc =>
    refine ⟨_, C.ep, _, h, (h.moving C.ep).law hc ?_,
      (h.shadow _).explains (h.branch _) h hc (.all rfl)⟩
    rintro rfl
    exact ⟨h.street, fun ht => h.finalPair ht _⟩
  | @station i j s h hc n ht =>
    by_cases e : Ev (s = 0)
    · exact ⟨i, n, 0, h.toUses, silent, h.entry_explains e hc ht⟩
    rw [← Ev.not_iff] at e
    refine ⟨i, n, _, h.toUses, (h.hopMoving (e.mono Nat.pos_of_ne_zero) n).law hc ?_,
      (h.hopShadow n).explains (h.hopBranch n) h.toUses hc ht⟩
    rintro rfl
    exact ⟨h.hopStreet, fun ht => h.pair ht (h.flow_same ht _ h.le)⟩

public theorem solved : Kit where
  receipt h n := {
    safe := fun hL => h.safe hL.span (h.disk hL)
    plot := receipt_plot h
    blank := receipt_blank h
    tube := fun hL _ hb => receipt_tube h hL hb
    address := by
      rintro rfl _ _ _ _ a b w c
      exact (h.finalPair ⟨a, b, c⟩ n).step n (.all (final_out _)) w Bd.stay
    scan := receipt_scan h
  }
  program L hl := ⟨plan L, {
    cert := plan_cert hl
    report := by
      intro C ok k hz hg
      obtain ⟨i, n, R, hi, law, ex⟩ := (source ok hz hg).report
      exact ⟨i, n, R, hi, law, fun _ _ _ hs => ex ⟨hs, hl⟩⟩
    print := fun hs _ hi n => hi.print_close n ⟨hs, hl⟩
    cap_gate := fun hs _ ok hz hg => (source ok hz hg).cap ⟨hs, hl⟩
    cap_print := fun hs _ hi n => hi.print_cap n ⟨hs, hl⟩
  }⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lane
