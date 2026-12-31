module

public import OAI.NumberTheory.Langlands.DegreeAlgebra
public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Degrees on flags

`FlagDegree L` axiomatizes the properties of the Lovász extension of a degree
with finite second moment. Its axioms imply it always has this form.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- A degree on square integrable flags. -/
structure FlagDegree (L : Type*) [CompleteLattice L] [Ranked L] [CutOK L] where
  toFun : Score2 L → EReal
  total : ℝ
  zero : toFun 0 = 0
  ne_top (x) : toFun x ≠ ⊤
  usc : UpperSemicontinuous toFun
  supermod : Supermodular toFun
  addConst (x t) : toFun (x.addConst t) = toFun x + ↑(t * total)
  scale (x) {r} : 0 ≤ r → toFun (x.scale r) = ↑r * toFun x

namespace FlagDegree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

instance : CoeFun (FlagDegree L) (fun _ => Score2 L → EReal) := ⟨toFun⟩

attribute [simp] zero ne_top

open scoped Classical in
/-- The restriction to indicators. -/
def degree (d : FlagDegree L) : Degree L :=
  if h : ∃ D : Degree L, ∀ x, D x = d (.ind x) then h.choose else 0

theorem degree_apply_of_exists {d : FlagDegree L}
    (h : ∃ D : Degree L, ∀ x, D x = d (.ind x)) (x : L) :
    d.degree x = d (.ind x) := by
  rw [degree, dite_eq_left h]
  exact h.choose_spec x

end FlagDegree
end OAI.NumberTheory.Langlands
