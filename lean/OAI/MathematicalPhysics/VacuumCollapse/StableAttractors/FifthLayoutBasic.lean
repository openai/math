module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitWiring

/-!
# Validity of the installed layout

See `Fifth.LayoutValid` for the proof.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Fifth

variable [Epoch]

/-- This gate is on the board. -/
def OnBoard (g : ℋ Gate) : Prop := Ev (g ∈ Ep.layout)

/-- This socket is live. -/
def Live (s : ℋ Socket) : Prop := Ev (s ∈ Ep.layout.gives)

/-- A layout is installed, i.e. is a sublayout. -/
def Installed (l : ℋ Layout) : Prop := Ev (l ≤ Ep.layout)

end Fifth
end

section
namespace Ep

/-- Static design guarantees for this layout (including Far tests).
Obtained for generic epoch. No semantic estimates here. -/
class Designed [Epoch] : Prop where
  design_ok : Fifth.LayoutValid layout
  board_wf : Ev board.WF
  book_wf : Ev (book.WF board)
  clear_board : Far.ClearBoard K board book optic
  filters : Far.Filters K board book optic

export Designed (design_ok board_wf book_wf clear_board filters)

end Ep
end

namespace Fifth

open Ep (layout Designed design_ok)

theorem Layout.gives_mono {l k : Layout} (h : l ≤ k) : l.gives ≤ k.gives := by
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  simp only [gives, Multiset.add_bind]
  exact Multiset.le_add_right _ _

variable [Epoch]
variable {g : ℋ Gate} {a : ℋ Addr} {s : ℋ Socket} {l k : ℋ Layout}

theorem OnBoard.install (hg : OnBoard g) : Installed {g} := by
  evt [hg]
  exact Multiset.singleton_le.mpr hg

namespace Installed

theorem all : Installed layout := by evt []; exact le_rfl

theorem sub (hk : Installed k) (h : Ev (l ≤ k)) : Installed l := by
  evt [hk, h]
  exact le_trans h hk

theorem left (h : Installed (l + k)) : Installed l :=
  h.sub (by evt []; exact Multiset.le_add_right _ _)

theorem right (h : Installed (l + k)) : Installed k :=
  h.sub (by evt []; exact Multiset.le_add_left _ _)

theorem member (hl : Installed l) (hg : Ev (g ∈ l)) : OnBoard g := by
  evt [hl, hg]
  exact Multiset.mem_of_le hl hg

theorem single (h : Installed {g}) : OnBoard g :=
  h.member (by evt []; exact Multiset.mem_singleton.mpr rfl)

theorem gives (hl : Installed l) (hs : Ev (s ∈ l.gives)) : Live s := by
  evt [hl, hs]
  exact Multiset.mem_of_le (Layout.gives_mono hl) hs

end Installed

theorem Installed.item {ι : Type*} {t : ℋ (Finset ι)} {L : ℋ (ι → Layout)}
    (h : Installed (∑ j ∈ t, L j)) {i : ℋ ι} (hi : Ev (i ∈ t)) : Installed (L i) :=
  h.sub (by evt [hi]; exact Finset.single_le_sum (f := L) (fun _ _ => zero_le) hi)

theorem OnBoard.sends (hg : OnBoard g) (ha : Ev (a ∈ g.links)) : Live (g.sends a) := by
  evt [hg, ha]
  exact Layout.sends_mem hg ha

theorem Live.send (h : Live s) :
    OnBoard (layout.send s).1 ∧
    Ev ((layout.send s).2 ∈ (layout.send s).1.links) ∧
    Ev ((layout.send s).1.sends (layout.send s).2 = s) := by
  rw [OnBoard, ← Ev.and_iff, ← Ev.and_iff]
  evt [h]
  exact Layout.send_spec h

variable [Designed]

theorem Live.taken (h : Live s) : Ev (s ∈ layout.takes) := by
  evt [h, design_ok.wired] with h w
  rwa [w.balance]

theorem Live.recv (h : Live s) :
    OnBoard (layout.recv s).1 ∧
    Ev ((layout.recv s).2 ∈ (layout.recv s).1.ins) ∧
    Ev ((layout.recv s).1.consumes (layout.recv s).2 = s) := by
  rw [OnBoard, ← Ev.and_iff, ← Ev.and_iff]
  evt [h.taken] with ht
  exact Layout.recv_spec ht

namespace OnBoard

variable (hg : OnBoard g)
include hg

theorem valid : GateValid g := design_ok.gate _ hg

theorem discipline : Ev g.Discipline := hg.valid.discipline

theorem consumes (ha : Ev (a ∈ g.ins)) : Live (g.consumes a) := by
  evt [hg, ha, design_ok.wired] with hg ha w
  rw [← w.balance]
  exact Layout.consumes_mem hg ha

theorem get : Ev (layout.get g.addr = g) := by
  evt [hg, design_ok.wired] with hg w
  exact w.get_addr hg

theorem recv (ha : Ev (a ∈ g.ins)) : Ev (layout.recv (g.consumes a) = (g, a)) := by
  evt [hg, ha, design_ok.wired] with hg ha w
  exact w.recv_consumes hg ha

theorem send (ha : Ev (a ∈ g.links)) : Ev (layout.send (g.sends a) = (g, a)) := by
  evt [hg, ha, design_ok.wired] with hg ha w
  exact w.send_sends hg ha

end OnBoard

theorem Live.emit (h : Live s) : Ev (s.Emit s.zone) := by
  obtain ⟨hg, ha, hs⟩ := h.send
  have hd := hg.discipline
  evt [hd, ha, hs]
  have h := hd.output _ ha
  rw [hs] at h
  rwa [h.zone]

end Fifth

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
