module

public import OAI.NumberTheory.BSD.C05.Sep.Tests
public import OAI.NumberTheory.BSD.C14.Signed.Binary
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear
public import OAI.NumberTheory.BSD.Central.Arith.Defs
public import OAI.NumberTheory.BSD.Central.Arith.Rational

@[expose] public section

namespace OAI.NumberTheory.BSD

structure AC.TestsWith (A : AC) [A.Tensor] [A.Ntensor] (s : Sep.Schedule) : Prop where
  sep : Sep.Good A.N s
  binary : Nonempty (Binary A.N)

namespace ArithSys

def Tests (S : ArithSys) : Prop := ∃ s, S.A.TestsWith s

variable {S : ArithSys}

theorem tests_iff :
    S.Tests ↔ Sep.Admissible S.A.N ∧ Nonempty (Binary S.A.N) := by
  constructor
  · rintro ⟨s, h⟩
    exact ⟨⟨s, h.sep⟩, h.binary⟩
  · rintro ⟨⟨s, h⟩, hb⟩
    exact ⟨s, h, hb⟩

theorem Tests.sep (h : S.Tests) : Sep.Admissible S.A.N :=
  (tests_iff.mp h).1

theorem Tests.binary (h : S.Tests) : Nonempty (Binary S.A.N) :=
  (tests_iff.mp h).2

end ArithSys
end OAI.NumberTheory.BSD
