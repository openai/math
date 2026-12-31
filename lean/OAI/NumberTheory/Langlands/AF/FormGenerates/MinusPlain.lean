module

public import OAI.NumberTheory.Langlands.ResolutionMinus
public import OAI.NumberTheory.Langlands.AF.Generates
import OAI.NumberTheory.Langlands.AF.MinusSpan
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.IntervalBundle

/-! PP generation in the untwisted case -/

public section

namespace OAI.NumberTheory.Langlands.AF

open ArithmeticIntersections Arith
open scoped Ac

theorem FormGenerates.minus {R : Arith} {C : Ac.{0}} {F : AF C R.B}
    (h : F.FormGenerates false) : F.MinusGenerates ∅ := by
  refine ⟨h.generic, ?_, ?_⟩
  · intro Y
    obtain ⟨A,p,hA,hp⟩ := R.cover' Y
    have : IsBundle A := ⟨hA⟩
    obtain ⟨X,hx⟩ := h.interval (Bundle.of A).form
    obtain ⟨B,i,f,hi,hf⟩ := ((F.bundle X).interval_iff _).mp hx
    exact ⟨X,B.obj,_,_,hi.1,hf.seq hp⟩
  · intro U sat _ X V
    refine F.spans_of_sat U sat ?_ V
    intro A
    obtain ⟨Y,hy⟩ := h.interval A.form
    obtain ⟨B,i,f,hi,hf⟩ := ((F.bundle Y).interval_iff _).mp hy
    exact ⟨Y,B,F.bundle Y,i,f,aid _,hi,hf,(Mor.IsIso.aid _).monic,
      by rw [(Mor.IsIso.aid _).epic.range]; exact U.top⟩

end OAI.NumberTheory.Langlands.AF
