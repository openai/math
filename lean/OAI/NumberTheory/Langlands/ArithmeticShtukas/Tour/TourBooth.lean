module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tour
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Loom
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-! Upgrading the raw admission to saturation on the punctured disk. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tour

open CategoryTheory.Langlands

open ArithmeticIntersections.Reel Jensen Cyc

variable {p : ℕ} [Fact p.Prime] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  (t : Tour p C) (d : Shelf p (BF C))

public theorem tie_sat {S U}
    (tie : ∀ ⦃V⦄, Study.Domain S V → d.Tie S V (t.raw S V))
    (h : Guitar S U) : d.Tie S U (t.sat S U) := by
  intro V o i
  refine .of_cover fun x hx => ?_
  obtain ⟨W,hxw,o',j,ha⟩ := exists_annular o (i.trans h.punct_sub) hx
  refine ⟨W,hxw,?_⟩
  have hW := h.mono o' (j.trans i)
  have hg := tie hW.toDomain W o' Set.Subset.rfl
  apply hg.of_markOn o'
  rintro A y (hy|hy)
  · exact hg.markOn (Or.inl (d.literals_anti S j _ hy))
  · exact (hy hW ha (j.trans i)).of_le le_sup_right

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tour
