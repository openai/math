module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.Lift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Leg
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.PrimitiveSq
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Round
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Seats
import OAI.NumberTheory.Langlands.TransverseWire

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

open ArithmeticIntersections FundamentalCurve Arith Law Transverse

class WindAPI : Prop where
  round (R : Arith) [R.HRich] : Round R
  escaped {I : Type} (U : UFrame I) [U.CI] {R : Arith} [R.HRich]
    {T L : Arith} [T.Rich] {s : Map T L} (l : ALim U (fun _ => R) s) :
      (T.nGenT.seq s.gT).External

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} {m : T.unary.Model}

variable
  [InkAPI] [Calc] [EnvelopeAPI] [Serre.Available.{0}] [ModelAPI]
  [PortCriterion] [RankGenerationAPI] [CaptureAPI]
  [HasWireRealizations.{0}] [HasWireExtensions.{0}]
  [BaseStrongAPI] [LargeBatteryAPI] [RichAPI]
  [WindAPI]

omit 
  [InkAPI] [Calc] [EnvelopeAPI] [Serre.Available.{0}] [ModelAPI]
  [PortCriterion] [RankGenerationAPI] [CaptureAPI]
  [HasWireRealizations.{0}] [HasWireExtensions.{0}]
  [BaseStrongAPI] [LargeBatteryAPI]  in
private theorem base_round (B : Base) [B.Valid] [B.R.NeutralTensor] : Round B.R.based := by
  have := richBase B
  have := retBase B
  have := hRich B.R
  exact WindAPI.round _

theorem run (o : OldSeat m) (old : OldSat o.base) {S : Arith} [S.NeutralTensor] (s : Round S)
    {d : Map B.R.based S} (h : d.Strong) (pr : Primitive d) :
    (o.base.advance h).Live :=
  old.live h (slot_unary m) (BaseStrongAPI.strong B).universal (BaseStrongAPI.strong B)
    inter_base o.base_scales o.base_wire_scales o.base_wire_equiv (base_round B) s pr

variable [LimitsAPI] [DiagonalAPI] [DiagonalSquareAPI]

theorem visit (o : OldSeat m) (old : OldSat o.base) {I : Type} (U : UFrame I) [U.CI] :
    Nonempty (Visit o U) := by
  have := richBase B
  have := retBase B
  have := hRich B.R
  obtain ⟨_,sup⟩ := Rich.supports (R := B.R.based)
  obtain ⟨R,L,s,l,_,_,_⟩ := LimitsAPI.trim U (fun _ => B.R.based)
  obtain ⟨_,_,_⟩ := RichAPI.lim (fun _ => sup) l
  have := hRich R
  obtain ⟨b,⟨d⟩⟩ := DiagonalAPI.diag l.pass
  let h := d.strong
  have pr : Primitive h.toBased := Primitive.of_seq R.unbase_strong (by
    rw [h.toBased_seq]
    exact Primitive.based_diag d)
  have r := WindAPI.round R.based
  exact ⟨{
    S := R.based
    R := R
    L := L
    advance := h.toBased
    unbase := R.unbase
    into := s
    limit := l
    diag := by rw [h.toBased_seq]; exact d
    strong := h.toBased_strong
    place := R.unbase_strong
    equiv := unbase_equiv R
    ext := WindAPI.escaped U l
    cofinal := r.cofinal
    live := run o old r h.toBased_strong pr }⟩

theorem leg : LegAPI where
  stay {B} _ _ {_} _ {_} o h :=
    ⟨(base_round B).external, run o h (base_round B) _ (Primitive.refl _)⟩
  visit o old := visit o old

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
