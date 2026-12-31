module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCircuitInterface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusDetAddr
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendLayout

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusPass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPass

-- internal

/-!
# Equipment decomposition

Downstream of `LayoutValid`.

* `layout_add`, `installed_bus`, `installed_sender`.
* `Assembled`: passing layout packages and valid whole.
* `Partition`: internal facts including ownership of gates (zones
  Bus, Sender), drive wires exactly the special Bus→Sender connections,
  and classification of cuts.
* `board_detect`: all and only the expected detector addresses.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic
open Fifth

section
variable [Epoch]

theorem layout_add [Cur] : layout = busLayout + senderLayout := /-impl-/ by rfl

private theorem bus_le [Cur] : busLayout ≤ layout := by
  rw [layout_add]
  exact Multiset.le_add_right _ _

private theorem sender_le [Cur] : senderLayout ≤ layout := by
  rw [layout_add]
  exact Multiset.le_add_left _ _

theorem installed_bus : Installed busLayout := Ev.all bus_le

theorem installed_sender : Installed senderLayout := Ev.all sender_le

class Assembled : Prop extends Designed where
  bus : BusPass busLayout
  sender : SenderPass senderLayout
  detectors : Ev (∀ a, (∃ g ∈ busLayout, g.addr = a ∧ g.detect) ↔ a ∈ Set.range detAddr)

end

theorem assembled : Usually Assembled := /-impl-/ by
  generic e =>
    have : Designed := demand% designed
    exact ⟨demand% bus_pass, demand% sender_pass, demand% bus_marks⟩

section

variable [Epoch]

/-- Zoning and wiring facts for the whole assembly. -/
structure Partition [Cur] : Prop where
  wired : layout.Wired
  discipline : ∀ g ∈ layout, g.Discipline
  bw : Wiring busRoot.tree memList (memList + driveList) busLayout
  sw : Wiring senderRoot.tree driveList 0 senderLayout
  bz : ∀ g ∈ busLayout, g.zone.Sub .bus
  sz : ∀ g ∈ senderLayout, g.zone.Sub (.send true)
  bc : ∀ s ∈ busLayout.hidden (memList + driveList), s.cut → s.zone.Supply
  sc : ∀ s ∈ senderLayout.hidden 0, s.cut → s.zone.Supply

theorem partition [Assembled] : Ev Partition := by
  have b := Assembled.bus.1
  have s := Assembled.sender
  have d : Ev (∀ g ∈ layout, g.Discipline) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr OnBoard.discipline
  evt [design_ok.wired, d, b.wiring, s.wiring, b.scope, s.scope, b.osc, s.osc] with w d bw sw bz sz bc sc
  exact ⟨w, d, bw, sw, bz, sz, bc, sc⟩

namespace Partition

variable [Cur]
variable {g : Gate} {s : Socket}

private theorem split (h : g ∈ layout) : g ∈ busLayout ∨ g ∈ senderLayout := by
  rw [layout_add] at h
  exact Multiset.mem_add.mp h

variable (p : Partition)
include p

private theorem not_bus (h : g ∈ senderLayout) : g.zone ≠ .bus := by
  intro e
  have hz := p.sz _ h
  rw [e] at hz
  cases hz

theorem bus (h : g ∈ layout) (hz : g.zone = .bus) : g ∈ busLayout :=
  (split h).resolve_right fun h' => p.not_bus h' hz

theorem sender (h : g ∈ layout) {i : Bool} (hz : g.zone = .send i) : g ∈ senderLayout := by
  refine (split h).resolve_left fun h' => ?_
  have hz' := p.bz _ h'
  rw [hz] at hz'
  obtain ⟨_, hi⟩ := hz'
  cases hi

theorem mem (i : FIndex) : memSock i ∈ layout.gives :=
  Multiset.mem_of_le (Layout.gives_mono bus_le) <|
    p.bw.output (Multiset.mem_add.mpr (.inl (memList_mem _)))

theorem cut (hs : s ∈ layout.gives) (hcut : s.cut) : s.Osc ∨ s ∈ memList := by
  obtain ⟨g, hg, hs⟩ := Layout.mem_gives.mp hs
  rcases split hg with hb | hs'
  · have hm : s ∈ busLayout.gives := Layout.mem_gives.mpr ⟨_, hb, hs⟩
    rw [p.bw.gives] at hm
    rcases Multiset.mem_add.mp hm with h | h
    · exact .inl ⟨hcut, p.bc _ h hcut⟩
    rcases Multiset.mem_add.mp h with h | h
    · exact .inr h
    obtain ⟨_, _, rfl⟩ := mem_driveList.mp h
    cases hcut
  · have hm : s ∈ senderLayout.gives := Layout.mem_gives.mpr ⟨_, hs', hs⟩
    rw [p.sw.gives, add_zero] at hm
    exact .inl ⟨hcut, p.sc _ hm hcut⟩

theorem drive_iff :
    s ∈ driveList ↔
      s ∈ layout.gives ∧ s.zone = .bus ∧ (layout.recv s).1.zone = .send true := by
  constructor
  · intro h
    have hz : s.zone = .bus := by obtain ⟨_, _, rfl⟩ := mem_driveList.mp h; rfl
    refine ⟨Multiset.mem_of_le (Layout.gives_mono bus_le)
      (p.bw.output (Multiset.mem_add.mpr (.inr h))), hz, ?_⟩
    obtain ⟨g, hg, hs⟩ := Layout.mem_takes.mp (p.sw.input h)
    have hgl := Multiset.mem_of_le sender_le hg
    obtain ⟨a, ha, rfl⟩ := Gate.mem_take.mp hs
    have hz' := ((p.discipline _ hgl).input _ ha).allowed
    rw [hz] at hz'
    rw [p.wired.recv_consumes hgl ha]
    rcases hz' with h' | h'
    · exact (p.not_bus hg h').elim
    · exact h'
  · rintro ⟨hs, hz, hr⟩
    rw [← p.wired.balance] at hs
    obtain ⟨hg, ha, h⟩ := Layout.recv_spec hs
    have hm : s ∈ senderLayout.takes := h ▸ Layout.consumes_mem (p.sender hg hr) ha
    rw [p.sw.takes] at hm
    rcases Multiset.mem_add.mp hm with hm | hm
    · exfalso
      have hm' : s ∈ senderLayout.gives := by rw [p.sw.gives, add_zero]; exact hm
      obtain ⟨g, hg', hs'⟩ := Layout.mem_gives.mp hm'
      obtain ⟨a, ha, he⟩ := Gate.mem_give.mp hs'
      have hz' := ((p.discipline _ (Multiset.mem_of_le sender_le hg')).output _ ha).zone
      rw [he] at hz'
      exact p.not_bus hg' (hz'.symm.trans hz)
    exact hm

theorem detector_iff {a : Addr} :
    (a ∈ board.gates ∧ (board.node a).detect) ↔
      ∃ g ∈ busLayout, g.addr = a ∧ g.detect := by
  constructor
  · rintro ⟨ha, hd⟩
    obtain ⟨hg, he⟩ := Layout.get_spec ha
    exact ⟨_, p.bus hg ((p.discipline _ hg).detect hd), he, hd⟩
  · rintro ⟨g, hg, rfl, hd⟩
    have h := Multiset.mem_of_le bus_le hg
    refine ⟨Layout.addr_mem h, ?_⟩
    change (layout.get g.addr).detect = _
    rwa [p.wired.get_addr h]

end Partition

variable [Assembled]

theorem mem_live (i : ℋ FIndex) : Live (memSock i) := by
  evt [partition] with p
  exact p.mem i

theorem drive_live {i : ℋ Spout} (hi : Ev (i ∈ drives)) : Live (driveSock i) := by
  evt [partition, hi] with p hi
  exact (p.drive_iff.mp (driveList_mem hi)).1

theorem in_bus {g : ℋ Gate} (hg : OnBoard g) (hz : Ev (g.zone = .bus)) :
    Ev (g ∈ busLayout) := by
  evt [partition, hg, hz] with p hg hz
  exact p.bus hg hz

theorem in_sender {g : ℋ Gate} (hg : OnBoard g) {i : ℋ Bool} (hz : Ev (g.zone = .send i)) :
    Ev (g ∈ senderLayout) := by
  evt [partition, hg, hz] with p hg hz
  exact p.sender hg hz

theorem detect_iff :
    Ev (∀ a, (a ∈ board.gates ∧ (board.node a).detect) ↔ a ∈ Set.range detAddr) := by
  evt [partition, Assembled.detectors] with p h
  intro a
  exact p.detector_iff.trans (h a)

end

theorem board_detect :
    Usually <| Ev (∀ a, (a ∈ board.gates ∧ (board.node a).detect) ↔ a ∈ Set.range detAddr) := /-impl-/ by
  generic e =>
    have : Assembled := demand% assembled
    exact detect_iff

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
