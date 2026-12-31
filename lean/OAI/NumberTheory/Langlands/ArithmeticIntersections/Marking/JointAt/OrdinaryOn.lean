module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Ordinary
import OAI.NumberTheory.Langlands.Jensen.Integrate

/-! # Jensen tests also before evaluation -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
open Jensen
variable [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}] [LMS.HaveSections.{0,0}]
    {B : Base} {m : Marking B}

lemma JointAt.ordinary {p : Nat.Primes} [IsAlgClosed (Tilt p (Cp p))] (h : m.JointAt p) {S U} (hU : Study.Domain S U) :
    On (B.prime p).system U (m.ordinary p S U) :=
  On.of_evaluated hU.isOpen (B.prime p).sections.toDisintegration (fun e => h e hU)
    (fun hx => ⟨hx.1,marked_of_mem h hU hx⟩)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
