module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PFSource.PFProto
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lift

/-! Realization of an envelope into the source of its form degrees -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PFSource

variable {g : Gen} {R : Arith} {j : TFun g.G R.G} (S : PFSource j)
    (E : Envelope S.proto)

theorem realize [LiftAPI] :
    ∃ m : MapOver E.R R j, m.map.CutExact ∧
      ∀ ⦃X⦄ (x : S.Sym X), m.map.form (E.form x) = S.eval x := by
  let P : Pairing E.R R j.toAF := fun X L M =>
    ∃ x : S.Sym X, E.form x = L ∧ S.eval x = M
  have ha : P.Additive := by
    rintro _ _ _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
    exact ⟨_, E.form_plus x y, S.eval_plus x y⟩
  have hd : P.SameDegree := by
    rintro _ _ _ ⟨x,rfl,rfl⟩ U -
    exact (E.d_eq x U).symm
  have hs : P.Spans := by
    intro _ M
    obtain ⟨_,x,h⟩ := E.interval M
    exact ⟨_,_, ⟨_,x,rfl,rfl⟩, h⟩
  have ht : P.Monoidal j.monoidal := {
    unit := ⟨_, E.form_unit, S.eval_unit⟩
    tensor := by
      rintro _ _ _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
      exact ⟨_, E.form_tensor x y, S.eval_tensor x y⟩
  }
  obtain ⟨m,h⟩ := LiftAPI.map (R := E.R) (S := R) j P S.exactGen S.rank ha hd hs ht
  have e {X} (x : S.Sym X) : m.map.form (E.form x) = S.eval x := h ⟨x,rfl,rfl⟩
  refine ⟨m, Map.cutExact_of_spans ?_, @e⟩
  intro _ M
  obtain ⟨_,x,h⟩ := E.interval M
  exact ⟨_,_, (fun U => by rw [e]; exact (E.d_eq x U).symm), h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PFSource
