module

public import OAI.NumberTheory.BSD.C11.H.Dimension.Multi
public import OAI.NumberTheory.BSD.C12.Diag.ZSeq
public import OAI.NumberTheory.BSD.AG.Widths.Axis

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C12.Division

open C11
open scoped Quaternion

structure Slot (a : ℕ) (d : Bool) where
  i : Axis
  hi : i.div = d
  ci : i.color = .M
  f : Facet
  j : Fin (4*a)
  r : ℝ
  hr : r ≠ 0

namespace Slot
variable {a : ℕ} {d : Bool} {G : PhaseGroup}
variable (p : Slot a d)

/-- Effective parameter after translation. -/
def q (z : Z G) : ℍ := p.r • z.mark

/-- Effective vector label after translation. -/
def vec (v : Fin (4*a) → Multi a) (z : Z G) : Multi a :=
  v p.j ⬝ᵣ p.q z

lemma q_ne (z : Z G) : p.q z ≠ 0 := smul_ne_zero p.hr z.mark_ne

end Slot
end OAI.NumberTheory.BSD.C12.Division
