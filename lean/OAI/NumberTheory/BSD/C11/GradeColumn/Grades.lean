module
public import OAI.NumberTheory.BSD.C11.Mural.Defs
public import OAI.NumberTheory.BSD.Cat.Grid.NetTens

/-!
# Grading predicate

A relation spelling out the graded degree; used in interfaces so as not
to make everything depend on the actual construction of the grading.
-/

public section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.Degree

variable {C : Stage} [C.Full] {X Y : C.Obj}
variable {ι : Type} [PartialOrder ι] [Fintype ι]

structure Grades (D : Degree X.Cut) (E : Degree Y.Cut)
    (m : Mural ι X Y) (q : ι → ℝ) : Prop where
  flat : m.net.Flat D
  reg (V : Y.Cut) :
    E.reg V ↔ m.Split V ∧ ∀ i, D.reg (m.back i V)
  d {V : Y.Cut} (h : E.reg V) :
    E.d V = ∑ i, (D.d (m.back i V) - D.d (m.net.lo i) -
      q i * (len (m.back i V) - len (m.net.lo i)))

lemma Grades.unique {D : Degree X.Cut} {E₁ E₂ : Degree Y.Cut}
    {m : Mural ι X Y} {q : ι → ℝ}
    (h₁ : D.Grades E₁ m q) (h₂ : D.Grades E₂ m q) : E₁ = E₂ := by
  have hr (V) : E₁.reg V ↔ E₂.reg V := (h₁.reg V).trans (h₂.reg V).symm
  exact Degree.ext _ _ hr fun V h => (h₁.d h).trans (h₂.d ((hr V).mp h)).symm

end OAI.NumberTheory.BSD.Degree
