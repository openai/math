module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs

/-!
# Pencil modules on mixed domains
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
variable {T : Tower} {C : Sheet} [C.Linear KB]

/-- Exact linear pencil module on markers and unrestricted variables,
allowing the full cone above a given base on the markers. -/
structure IsMixed (F : Pen T C) (m u : Finset ℕ) (t : HMat ℕ) : Prop
    extends F.Ex, F.Linear where
  disjoint : Disjoint m u
  tail : t.Width m
  supp : F.supp = m ∪ u
  dom : F.dom = mixedDom m u t

namespace IsMixed
variable {F : Pen T C} {m u t} (h : F.IsMixed m u t) {A : HMat ℕ}
include h

theorem ex : F.Ex := h.toEx
theorem lex : F.Lex := h.toLex
theorem act : F.Act := h.toAct
theorem linear : F.Linear := h.toLinear

theorem mem_iff : A ∈ F.dom ↔ A ∈ mixedDom m u t := by rw [h.dom]
theorem mem (ha : A ∈ mixedDom m u t) : A ∈ F.dom := h.mem_iff.mpr ha
theorem mixed (ha : A ∈ F.dom) : A ∈ mixedDom m u t := h.mem_iff.mp ha

end IsMixed
end OAI.NumberTheory.BSD.RADCOM.Pen
