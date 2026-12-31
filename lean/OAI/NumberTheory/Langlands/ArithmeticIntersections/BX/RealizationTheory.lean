module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Retain.Retain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Book

/-! # Simultaneous realization interface

Use `Theory.book` to prepare a payload before preparatory work
in the arithmetic. Use `editions` if both systems are to be
selected immediately. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith

class Theory : Prop extends Retain where
  book [HaveSun] :
    ∃ C, ∀ (B : Base) [B.Valid] (T : PlaceTower) (u : Basis),
      ∃ P : Book B T C u, P.Valid

theorem Book.Valid.edition [Retain] [HaveSun] {B : Base} [B.Valid]
    {T C u} {P : Book B T C u} (h : P.Valid) :
    ∃ D : Edition B T C u, D.Valid ∧
      D.ordinary = P.ordinary ∧ D.archive = P.archive ∧
      D.physical.marking = P.proto.marking := by
  obtain ⟨Q, w, e⟩ := Retain.publish _ h.proto
  refine ⟨⟨P.ordinary, Q, P.archive⟩, ⟨h.ordinary, w, h.archive, ?_⟩, rfl, rfl, e⟩
  change Marking.Joint (_ ⊔ Q.marking ⊔ _)
  rw [e]
  exact h.joint

theorem editions [Theory] [HaveSun] :
    ∃ C, ∀ (B : Base) [B.Valid] (T : PlaceTower) (u : Basis),
      ∃ D : Edition B T C u, D.Valid := by
  obtain ⟨C, h⟩ := Theory.book
  refine ⟨C, ?_⟩
  intro B _ T u
  obtain ⟨_,hP⟩ := h B T u
  obtain ⟨_,hD,_⟩ := hP.edition
  exact ⟨_, hD⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
