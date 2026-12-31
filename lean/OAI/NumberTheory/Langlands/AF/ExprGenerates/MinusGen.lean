module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineExpr.MinusShadow
import OAI.NumberTheory.Langlands.AF.MinusSpan
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.IntervalBundle

/-! Negative line generation -/

namespace OAI.NumberTheory.Langlands.AF.ExprGenerates

open ArithmeticIntersections Arith
open scoped Ac

variable {ι : Type} {C : Ac.{0}} {R : Arith}
    {F : AF C R.B} {l : ι → R.UnitForm}

public theorem minus (hg : F.ExprGenerates l)
    {J : Set R.UnitForm} (hJ : MinusClosed J) (h : ∀ i, l i ∈ J) :
    F.MinusGenerates J := by
  have span (A : R.Bundle) : ∃ (X : C) (e : LineExpr ι X)
      (B D : R.Bundle) (i : Mor B.obj D.obj)
      (p : Mor B.obj A.obj) (j : Mor D.obj (F.bundle X).obj),
      i.SatMono ∧ p.Epic ∧ j.Monic ∧ j.range = (F.bundle X).shadow (e.eval F l) := by
    obtain ⟨X,e,he⟩ := hg.forms A.form
    obtain ⟨B,i,p,hi,hp⟩ := ((e.eval F l).rep.interval_iff A).mp (by
      rw [Form.form_rep]; exact he)
    have hle := e.eval_le F (fun i => hJ.nonpos (h i))
    exact ⟨X,e,B,_,i,p,_,hi,hp,Bundle.fromForm_monic _ hle,Bundle.range_fromForm ..⟩
  refine ⟨hg.generic, ?_, ?_⟩
  · intro Y
    obtain ⟨A,p,hA,hp⟩ := R.cover' Y
    have : IsBundle A := ⟨hA⟩
    obtain ⟨X,e,B,D,i,q,j,hi,hq,hj,-⟩ := span (.of A)
    exact ⟨X,B.obj,_,_,hi.1.seq hj,hq.seq hp⟩
  · intro U sat line X V
    refine F.spans_of_sat U sat ?_ V
    intro A
    obtain ⟨Y,e,B,D,i,p,j,hi,hp,hj,hj'⟩ := span A
    exact ⟨Y,B,D,i,p,j,hi,hp,hj,by rw [hj']; exact e.shadow_mem F hJ h U line⟩

end OAI.NumberTheory.Langlands.AF.ExprGenerates
