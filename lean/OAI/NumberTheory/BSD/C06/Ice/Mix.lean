module

public import OAI.NumberTheory.BSD.C06.Ice.Focus
public import OAI.NumberTheory.BSD.C06.Pair.Span
import OAI.NumberTheory.BSD.AG.Widths.Scale

/-!
# Two-axis directions

Shared by paired modules and their ice bound.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.C06.Pair.Focus
public section

variable {c : Color} {ι : Type} (f : Focus ι) (r : Row c ι)

@[expose] def dir (z : ℂ) : MarkRow :=
  z • (r f.i).row + (r f.j).row

variable {z : ℂ}

@[simp] lemma dir_i : f.dir r z (r f.i) = z := by
  simp [dir, Axis.row_apply, r.inj.ne f.ne]

@[simp] lemma dir_j : f.dir r z (r f.j) = 1 := by
  simp [dir, Axis.row_apply, r.inj.ne f.ne.symm]

lemma dir_ne : f.dir r z ≠ 0 := by
  intro h
  exact one_ne_zero ((f.dir_j r).symm.trans (DFunLike.congr_fun h (r f.j)))

lemma dir_good (hz : z ∈ QI) (he : c = .E → z.im = 0) :
    GoodRowIn r.scope c (f.dir r z) :=
  ((r.goodRow f.i).csmul hz he).add (r.goodRow f.j)

lemma dir_int_good (z : ℤ) :
    GoodRowIn r.scope c (f.dir r z) :=
  f.dir_good r (QI.intCast_mem _) (by simp)

lemma dir_I_good (r : Row .M ι) :
    GoodRowIn r.scope .M (f.dir r Complex.I) :=
  (r.goodRow f.i).I_smul.add (r.goodRow f.j)

end
end OAI.NumberTheory.BSD.C06.Pair.Focus
