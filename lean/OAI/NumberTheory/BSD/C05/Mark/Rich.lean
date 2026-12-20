module

public import OAI.NumberTheory.BSD.C05.Mark.Alg

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.MarkAlg

structure Rich (M : MarkAlg) : Prop where
  pencil {ι : Type} [Finite ι] {W : Herm ι ℚ} (h : W.RankOne) :
    ∃ a b : M.Lbl ι, a.Pencil b ∧ a.wt = W
  koszul {ι : Type} [Finite ι] {a b : M.Lbl ι} (h : a.Pencil b) (u : M.Lbl ι)
      (hw : (u.wt - a.wt - b.wt).PD) :
    ∃ r s : M.Lbl ι, (a*r).AddRel (b*s) u

end OAI.NumberTheory.BSD.MarkAlg
