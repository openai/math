module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Syntax

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2

/-- Cutoff condition for transport at either sign. First endpoint is target. -/
def Letter.Forward (a : Letter) (e : Seam) (t r : ℝ) : Prop :=
  if a.neg then P4.Forward e.transpose r t else P4.Forward e t r

namespace Letter
variable (a : Letter) (A : Primary) (e : Seam) (t r : ℝ)

@[simp] lemma forward_plus : (plus A).Forward e t r ↔ P4.Forward e t r := Iff.rfl

@[simp] lemma forward_minus :
    (minus A).Forward e t r ↔ P4.Forward e.transpose r t := Iff.rfl

@[simp] lemma forward_dual :
    a.dual.Forward e t r ↔ a.Forward e.transpose r t := by
  rcases a with ⟨A,_|_⟩
  · rfl
  · change P4.Forward .. ↔ P4.Forward e.transpose.transpose t r
    rw [Seam.transpose_transpose]

end Letter

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
