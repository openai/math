module

public import OAI.NumberTheory.Langlands.MarkingBasic
import OAI.NumberTheory.Langlands.MaximalAdmissibleAlphabets

/-!
# Pointwise-maximal marking
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

variable [LMS.RevalueAPI.{0}] {B : Base}

def CanopyAt (m : Marking B) (p : Nat.Primes) : Prop :=
  ∀ (e : (B.prime p).Eval) ⦃S : Study (Tilt p (Cp p))⦄ ⦃U⦄, S.Domain U →
    Maximal (Jensen.On e.system U) (m p e S U)

def Canopy (m : Marking B) : Prop := ∀ p, CanopyAt m p

variable {m : Marking B}

theorem CanopyAt.joint {p} (h : m.CanopyAt p) : m.JointAt p :=
  fun e _ _ hU => (h e hU).1

theorem Canopy.joint (h : m.Canopy) : m.Joint := fun p => (h p).joint

/-- Extend to a canopy wherever we had joint validity. -/
theorem exists_canopyAt (m : Marking B) :
    ∃ n, m ≤ n ∧ ∀ p, m.JointAt p → CanopyAt n p := by
  have hh p e S U : ∃ g, m p e S U ≤ g ∧ (m.JointAt p ∧ S.Domain U →
      Maximal (Jensen.On e.system U) g) := by
    by_cases h : m.JointAt p ∧ S.Domain U
    · obtain ⟨g,le,hg⟩ := (h.1 e h.2).exists_maximal
      exact ⟨g,le,fun _ => hg⟩
    · exact ⟨_, le_rfl, fun a => (h a).elim⟩
  choose g le hg using hh
  exact ⟨g,le,fun p hp e _ _ hU => hg _ e _ _ ⟨hp,hU⟩⟩

theorem Joint.exists_canopy (h : m.Joint) : ∃ n, m ≤ n ∧ Canopy n := by
  obtain ⟨n, le, hn⟩ := exists_canopyAt m
  exact ⟨n,le,fun p => hn p (h p)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
