module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Lead.LeadDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs

/-!
# Hypotheses for freezing

We need a principal symbol at two places: the linear propagation
and the observation operator. Lower order terms can use a
larger operator class (in the atlas application: chart changes).
The spectral hypotheses concern symbol-level data only.
We also provide here an extra quadratic-form assumption for
the damped roots, to keep dispersion one uniform calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I J : Type} [Fintype I] [Fintype J] {X : Indices}

structure SoundSys (P : Paint) (s : Hy (Sys I X)) : Prop extends Modes s where
  tree : HomGood 1 (fun t => s.G t 0)
  lead (t : Hy ℝ) : Lead P sharp 1 (s.H t) (homCut (s.G t 0))

structure SoundSlot (P : Paint) (m : ℝ) (S : Hy (Slot I J)) : Prop extends SmoothSlot P m S where
  lead (t : Hy ℝ) : Lead P sharp m (S.op t) (homCut (S.top t))

def QuadraticLength (s : Hy (Sys I X)) : Prop :=
  ∃ g : Hy (V 3 → Matrix (Fin 3) (Fin 3) ℝ),
    (∀ y : Hy (V 3), ‖g y‖ ≲[sharp] 1) ∧
    Ev (∀ y ξ, s.length (y, ξ) = Real.sqrt (ξ ⬝ᵥ (g y *ᵥ ξ)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
