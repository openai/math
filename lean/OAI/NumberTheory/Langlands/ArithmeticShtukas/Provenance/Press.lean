module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Offering
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Program
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Replace

/-!
# Printing determinant triples

Think of a press with a policy "Verified" for dates.
Think of a policy "Written" for the comparison preface.
At verified dates, and for any offering, we require a program with the
same triple, and that given a program we can write a preface.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open _root_.Filter LatticeModifications Workshop
open scoped AG.Concrete Concrete

variable [Zenith]

abbrev estate {t} (o : Offering t) := o.e.estate t.W o.p

structure Press where
  Verified : HalfDay → Prop
  Written {t} (o : Offering t) (b : Program o.r (estate o)) (a : Preface b.B) : Prop

namespace Press

variable (P : Press)

def printed (x : Set HalfDay) : Set Display :=
  {d | ∃ t ∈ x, P.Verified t ∧ ∃ (o : Offering t) (b : Program o.r (estate o)),
    b.original.Good ∧ ∃ a, P.Written o b a ∧
      display t.g t.W.T o.b (b.played a) = d}

structure InBusiness : Prop where
  eventually : ∀ᶠ t in HalfDay.season, P.Verified t
  program {t} (o : Offering t) : P.Verified t →
    ∃ b : Program o.r (estate o), o.r.triple (estate o) = b.original
  write {t} (o : Offering t) : P.Verified t →
    ∀ b, ∃ a, P.Written o b a

/--
Printing. The press prints a triple with the parameters and equations.
Can also impose date constraints x: request the underlying exterior
theorem at verified dates satisfying x.
-/
theorem run (biz : P.InBusiness) (x : Set HalfDay)
    (h : DeterminantCharge (builtOn ({t | P.Verified t} ∩ x))) :
    DeterminantCharge (P.printed x) := by
  apply replace h
  rintro _ ⟨t,⟨v,mem⟩,o,rfl⟩
  obtain ⟨b,e⟩ := biz.program o v
  obtain ⟨a,p⟩ := biz.write o v b
  unfold Offering.display
  rw [show o.e.estate t.W o.p = estate o from rfl,e]
  intro _ _ h
  refine ⟨b.played a, ⟨t,mem,v,o,b,h.toGood,a,p,rfl⟩, ?_⟩
  exact prefixed_equations _ _ _ _ h

lemma approved (biz : P.InBusiness) {x} (h : HalfDay.Approved x) :
    HalfDay.Approved ({t | P.Verified t} ∩ x) := by
  obtain ⟨q,Q,H⟩ := h
  exact ⟨@q,Q,(biz.eventually.and H).mono fun _ e l => ⟨e.1,e.2 l⟩⟩

theorem charge (biz : P.InBusiness) (key : Keystone) {x} (h : HalfDay.Approved x) :
    DeterminantCharge (P.printed x) :=
  P.run biz x (key _ (P.approved biz h))

end Press
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
