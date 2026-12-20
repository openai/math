module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs

/-!
# Pencils on positive definite widths
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

/-- A positive definite division-tower width with given axes. -/
structure HMat.PD (W : HMat ℕ) (s : Finset ℕ) : Prop extends W.Width s where
  pd : W.PosDefOn s

variable {s : Finset ℕ} {W : HMat ℕ}

lemma HMat.PD.width (h : W.PD s) : W.Width s := h.toWidth

namespace Pen

/-- Domain of positive definite widths on given axes. -/
def pdDom (s : Finset ℕ) : Set (HMat ℕ) :=
  {W | W.PD s}

lemma mem_pdDom : W ∈ pdDom s ↔ W.PD s := Iff.rfl

variable {T : Tower} {C : Sheet} [C.Linear KB]

/-- A pencil defined on all positive definite widths on given axes. -/
structure PD (F : Pen T C) (s : Finset ℕ) : Prop extends F.Ex, F.Linear where
  supp : F.supp = s
  dom : F.dom = pdDom s

namespace PD

variable {F : Pen T C} (h : F.PD s)
include h

lemma ex : F.Ex := h.toEx
lemma lex : F.Lex := h.toLex
lemma act : F.Act := h.toAct
lemma linear : F.Linear := h.toLinear
lemma domain : Domain F.supp F.dom := h.toDomain

lemma mem_iff : W ∈ F.dom ↔ W.PD s := by rw [h.dom, mem_pdDom]
lemma mem (hw : W.PD s) : W ∈ F.dom := h.mem_iff.mpr hw
lemma pd (hw : W ∈ F.dom) : W.PD s := h.mem_iff.mp hw

end PD
end Pen
end OAI.NumberTheory.BSD.RADCOM
