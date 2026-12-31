module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum.TubeDrum
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Ops
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Basic

/-!
# The error fields

For bookkeeping estimates. The same budgets used to measure a single solution versus
a reference and a pair of solutions versus one another.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra

/-- The errors in connection, Weyl and parameter.
Single solution or difference of solutions. Not divided through by the scale. -/
@[ext] structure Err (d : Drum) where
  a : Jet d.zone (Frm TAlg)
  w : Jet d.zone (Two LorAlg)
  p : Jet d.zone (V 4)

namespace Err

variable {d : Drum}

instance : Zero (Err d) := ⟨⟨0,0,0⟩⟩

instance : Sub (Err d) := ⟨fun e f => ⟨e.a-f.a, e.w-f.w, e.p-f.p⟩⟩

variable (e f : Err d)

@[simp] lemma zero_a : (0 : Err d).a = 0 := rfl
@[simp] lemma zero_w : (0 : Err d).w = 0 := rfl
@[simp] lemma zero_p : (0 : Err d).p = 0 := rfl

@[simp] lemma sub_a : (e - f).a = e.a - f.a := rfl
@[simp] lemma sub_w : (e - f).w = e.w - f.w := rfl
@[simp] lemma sub_p : (e - f).p = e.p - f.p := rfl

@[simp] lemma sub_zero : e - 0 = e :=
  Err.ext (_root_.sub_zero e.a) (_root_.sub_zero e.w) (_root_.sub_zero e.p)

end Err

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
