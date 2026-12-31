module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGraph
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK

/-!
# Cell edges respect zone discipline

Used for elliptic-mask consistency on overlaps and cross-zone
exceptions in Afterglow.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false

open Fifth

variable [Epoch] [BeamOK] {c d : ℋ Cell} {i j : ℋ Addr}

/-- If a track visits a foreign zone, it arrives there by wire (in
particular, not at print); identify the gate input, and its zone
transition (permitted by discipline). -/
theorem cross_zone :
    Ev (∀ (d : Cell) (p : Port), board.AtVertex d.vertex p →
      (flight p 0).zone ≠ d.zone →
      (flight p 0).zone.To d.zone ∧
      match d.vertex with
      | .gate a =>
        d.slot p ∈ (layout.get a).ins ∧
        ((layout.get a).consumes (d.slot p)).zone = (flight p 0).zone
      | .print _ => False) := /-impl-/ by
  have hdisc : Ev (∀ a ∈ board.gates,
      layout.get a ∈ layout ∧ (layout.get a).Discipline) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ha =>
      Ev.and_iff.mpr ⟨get_onBoard ha, (get_onBoard ha).discipline⟩
  evt [hdisc, cellNet] with hd hn
  intro d p
  unfold slot zone
  cases d.vertex with
  | gate a =>
    intro h ne
    obtain ⟨hp, rfl | ⟨hw, rfl⟩⟩ := Board.at_gate.mp h
    · exact (ne rfl).elim
    have ht := CellNet.wf.target _ hw
    have hs := hd _ hp.1
    have hr := hd _ ht.1
    have hin : (board.dst p).label ∈ (layout.get (board.dst p).gate).ins := by
      apply (CellNet.wired.hasIn hr.1).mp
      rw [Layout.port_get ht.1]
      exact ht
    have he : (layout.takesAt (board.dst p)).zone = (flight p 0).zone := by
      rw [board, CellNet.wired.takesAt_dst hw]
      exact (hs.2.output _ (CellNet.wired.wire_label hw)).zone
    rw [← Port.birth, hw.slot_dst CellNet.noloop]
    refine ⟨?_, hin, he⟩
    change (flight p 0).zone.To _
    rw [← he]
    exact (hr.2.input _ hin).allowed
  | print i =>
    intro hp ne
    have hs := hd _ hp.out.1
    refine (ne (hs.2.prints p.label i ?_)).elim
    apply (CellNet.wired.prints hs.1).mp
    rw [Layout.port_get hp.out.1]
    exact Board.at_print.mp hp

/-- Zones along an edge:
* Interaction to leg: same zone.
* Leg to interaction: consult the circuit at this arrival. -/
theorem edge_zone (h : Ev (Edge c i d j)) :
    Ev (c.zone.To d.zone) := /-impl-/ by
  evt [h, cross_zone, cellNet] with e h hn
  by_cases eq : c.zone = d.zone
  · rw [eq]; cases d.zone <;> simp [Zone.To]
  by_cases hl : c.leg = none
  · exact (eq (by rw [← e.next]; simp only [next, hl]; rfl)).elim
  have src := (e.src.has e.slot).leg hl
  rw [e.port] at src
  rw [(flight_of_leg src e.alive).1] at eq ⊢
  exact (h d _ (e.dst.has (d.inputs_sub e.input)).vertex eq).1

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
