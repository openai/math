module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalSquareAPI.SquareAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.PrimitiveRet

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

open ArithmeticIntersections Arith

theorem unbase_equiv (R : Arith) [R.NeutralTensor] :
    R.unbase_strong.neutral.IsEquiv where
  full := fun _ _ f => ⟨f,rfl⟩
  faithful := fun _ _ _ _ h => h
  essSurj Y := ⟨toBasedN Y,⟨⟨aid Y,aid Y,Mor.aid_seq (aid Y),Mor.aid_seq (aid Y)⟩⟩⟩

variable [LimitsAPI] [DiagonalAPI] [DiagonalSquareAPI]

theorem Primitive.based_diag {I : Type} {U : UFrame I} [U.CI]
    {R : Arith} [R.Rich] [R.DiagRet]
    {T L : Arith} [T.Full] [T.Trimmed] {s : Map T L}
    {l : ALim U (fun _ => R.based) s} {b : Map R.based T}
    (diag : Diagonal l.pass b) : Primitive b := by
  obtain ⟨_,_,_,l',_,_,_⟩ := LimitsAPI.trim U (fun _ => R)
  obtain ⟨c,⟨d⟩⟩ := DiagonalAPI.diag l'.pass
  have pc : Primitive c := Primitive.of_hasRet (DiagRet.ret d)
  have pa : Primitive R.unbase := Primitive.of_equiv R.unbase_strong (unbase_equiv R)
  obtain ⟨m,sm,⟨i⟩⟩ := DiagonalSquareAPI.square R.unbase_strong diag d
  intro _ _ _
  exact of_seq sm (via i.g.symm.toAI (pa.seq pc))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
