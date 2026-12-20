module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagPart
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Defs

/-!
# The positive diagonal grid
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

/-- A positive definite division-tower width which is diagonal. -/
structure HMat.DP (A : HMat ℕ) (s : Finset ℕ) : Prop extends A.PD s where
  diag : A.Diagonal

variable {s : Finset ℕ} {A : HMat ℕ}

namespace Pen

/-- Grid of positive diagonal widths. -/
def dpDom (s : Finset ℕ) : Set (HMat ℕ) :=
  {A | A.DP s}

lemma mem_dpDom : A ∈ dpDom s ↔ A.DP s := Iff.rfl

lemma dpDom_subset_pdDom : dpDom s ⊆ pdDom s :=
  fun _ h => (mem_dpDom.mp h).toPD

end Pen

lemma HMat.DP.mem (h : A.DP s) : A ∈ Pen.dpDom s := h

end OAI.NumberTheory.BSD.RADCOM
