module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Singleton
public import OAI.NumberTheory.Langlands.AF.Frame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc

/-!
# Reading passage of OC arrows along the singleton
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith
open scoped Ac

variable {R S : Arith} [Coherent R] {m : Map R S} {h : m.Strong} {reg : S.Reg}
    {A C : Unit → R.Bundle} {B D : S.Bundle}

theorem solo_map (q : Bridge (m.pass h reg) A B) (r : Bridge (m.pass h reg) C D)
    {f : ∀ i, Mor (A i).gen (C i).gen} {g}
    (moved : q.GenMor r f g) :
    m.g.atMor ((m.bundle (A ())).mapIso B q.iso) ((m.bundle (C ())).mapIso D r.iso)
      (f ()) = g := by
  obtain ⟨u, p⟩ := (q.loc.GenMor_iff r.loc ..).mp moved
  have hu : u = f () := by
    have he : aid _ ≫ₐ u ≫ₐ aid _ = aid _ ≫ₐ f () ≫ₐ aid _ := p.left
    simpa using he
  subst u
  exact p.right

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
