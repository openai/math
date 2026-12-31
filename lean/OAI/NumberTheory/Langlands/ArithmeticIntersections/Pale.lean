module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.PhysSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Plus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.StageTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch.Valid.Schedulable
import OAI.NumberTheory.Langlands.EN.ReplicationPull

/-! # Replicating physical sky

Variant at publication time. Useful to reassure about interpreting
Sensors' generic states as living in a simultaneous entropy geometry;
this gives the same replication approximation axiom on that geometry
as on the ordinary one (before persistence). -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open EN Arith

theorem Sky.Mirror.pull {K L R} (N : Sky L R) [N.Good] (m : N.Mirror) (F : KitFun K L) :
    (N.pull F).Mirror where
  replicates f :=
    (m.replicates f).pull (fun e x => WorldLaw.height_push (W := N.world Empty.elim) e x) F

namespace BX

variable [HaveSun] [Selection.Theory] {B : Base} [B.Valid] {T : PlaceTower} {u : Basis}

theorem mirrored {P : PhysProto B T u} (w : P.Valid) :
    ∃ Q : Physical B T, Q.Valid ∧ Q.marking = P.marking ∧ Q.sky.Mirror := by
  -- Keep the mirror in `retain`.
  obtain ⟨D, hd, M, hm, e⟩ := w.swatch.issue
  refine ⟨⟨_, u.atlas, D.sky, D.lift, M⟩, ⟨hd.lift, ?_, ?_⟩, e _, hd.mirror⟩
  · change M.Valid Set.univ D.sky.gen.rate 1
    rwa [funext hd.rate]
  · intro v L
    exact (hd.rate _).trans (u.rate_atlas v L)

theorem editions_mirrored (theory : TheoryPlus) :
    ∃ C : GField → ℝ, (∀ F, 0 ≤ C F) ∧
      ∀ (B : Base) [B.Valid] (T : PlaceTower) (u : Basis),
        ∃ D : Edition B T C u, D.Valid ∧ (∀ o, (D.ordinary o).Plus) ∧
          D.physical.sky.Mirror ∧ ∀ w, (D.physical.skyAt w).Mirror := by
  obtain ⟨C, nn, b⟩ := theory.book
  refine ⟨C, nn, ?_⟩
  intro B _ T u
  obtain ⟨P, h, s⟩ := b B T u
  obtain ⟨Q, w, e, m⟩ := mirrored h.proto
  have := w.lift.toSound.blue.toGood
  refine ⟨⟨P.ordinary, Q, P.archive⟩, ⟨h.ordinary, w, h.archive, ?_⟩, s, m, fun v => m.pull _ _⟩
  change Marking.Joint (_ ⊔ Q.marking ⊔ _)
  rw [e]
  exact h.joint

end BX
end OAI.NumberTheory.Langlands.ArithmeticIntersections
