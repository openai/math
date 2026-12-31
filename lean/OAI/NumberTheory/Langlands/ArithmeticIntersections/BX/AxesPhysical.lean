module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Criterion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Tape.TapeValid

/-! # Axis supplement: retaining a spanning draft on publication

Thus the slot-chart powers apply in particular to the
generic states for the query proposition in Sensors. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith Selection Meters

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {C : GField → ℝ} {u : Basis}

@[expose] def Physical.Selected (u : Basis) (Q : Physical B T) : Prop :=
  ∃ (S : Stage B u.single.loom) (D : Draft S), S.Valid ∧ D.Valid ∧ D.Spans ∧
    ∃ M, Q = ⟨_, u.atlas, D.sky, D.lift, M⟩

/-- To get an edition as in `editions_mirrored` *and* the `Selected`
property, take `TheoryPlus.book` then this. -/
theorem Book.Valid.selected_with [Criterion] {P : Book B T C u} (h : P.Valid) :
    ∃ E : Edition B T C u, E.Valid ∧ E.ordinary = P.ordinary ∧
      E.archive = P.archive ∧ E.physical.marking = P.proto.marking ∧
      E.physical.sky.Mirror ∧ (∀ w, (E.physical.skyAt w).Mirror) ∧
      E.physical.Selected u := by
  have a := h.proto.swatch
  obtain ⟨D, hd, hs⟩ := Criterion.select _ a.stage
  obtain ⟨M, hm, e⟩ := hd.coverage _ Set.univ_nonempty a.tape
  let Q : Physical B T := ⟨_, u.atlas, D.sky, D.lift, M⟩
  have hv : Q.Valid := by
    refine ⟨hd.lift, ?_, fun w L => (hd.rate _).trans (u.rate_atlas w L)⟩
    change M.Valid Set.univ D.sky.gen.rate 1
    rwa [funext hd.rate]
  have := hd.lift.toSound.blue.toGood
  have k : Q.marking = P.proto.marking := by
    unfold PhysProto.marking Selection.Swatch.mark
    rw [← e.eq]
    rfl
  refine ⟨⟨P.ordinary, Q, P.archive⟩, ⟨h.ordinary, hv, h.archive, ?_⟩,
    rfl, rfl, k, hd.mirror, fun _ => hd.mirror.pull _ _, ⟨_, D, a.stage, hd, hs, M, rfl⟩⟩
  change Marking.Joint (_ ⊔ Q.marking ⊔ _)
  rw [k]
  exact h.joint

theorem Book.Valid.selected [Criterion] {P : Book B T C u} (h : P.Valid) :
    ∃ E : Edition B T C u, E.Valid ∧ E.ordinary = P.ordinary ∧
      E.physical.sky.Mirror ∧ (∀ w, (E.physical.skyAt w).Mirror) ∧
      E.physical.Selected u := by
  obtain ⟨E, v, o, _, _, m⟩ := h.selected_with
  exact ⟨E, v, o, m⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
