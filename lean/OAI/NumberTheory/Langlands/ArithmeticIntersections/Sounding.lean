module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Release
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sound

/-! # Soundness of joint Jensen marking -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

variable [LMS.RevalueAPI.{0}] {B : Base} {p : Nat.Primes} {I : Type} {m : I → Marking B}

theorem SoundAt.iSup_of_family (h : ∀ i, (m i).SoundAt p) :
    SoundAt (⨆ i, m i) p where
  tame e S U dom A x hx := by
    simp only [iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion] at hx
    obtain ⟨i,hi⟩ := hx
    exact (h i).tame e dom hi
  anti e S U V u v sub := by
    simp only [iSup_apply]
    exact iSup_mono fun i => (h i).anti e u v sub

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith

theorem Edition.Valid.sound_of_literal [HaveSun] [Digit.API] {B : Base} [Full B.R]
    {T C u} {P : Edition B T C u} (h : P.Valid) (l : (literal P.archive).Sound) :
    P.jury.Sound :=
  (l.sup h.physical.sound).sup fun p =>
    Marking.SoundAt.iSup_of_family fun o => Ordinary.sound (h.ordinary o) p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
