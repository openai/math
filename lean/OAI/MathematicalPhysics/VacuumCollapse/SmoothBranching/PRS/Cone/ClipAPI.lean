module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Silence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DCloseAPI

/-!
# Silent proposal

Variant of `ProposalAPI.make`: the Picard proposal, built from a parametrix kit
for a specified operator, with exact exterior silence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Render.High Stat Stat.D Cyl Micro
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

structure SilentY (y : Y) : Prop where
  v : Silent y.v
  w : Silent y.w
  c : Silent y.c
  a : Silent y.a
  H : Silent y.H

def SilentPlan (C : Calendar) (p : Proposal) : Prop :=
  ∀ d ∈ C.K, ∀ x u f, Silent f → SilentY (p d x u (f,0))

def Outlet (op : Core → Ctrl → Force) (C : Calendar) : Prop :=
  ∀ (st : Stencil 4) (S : Finset ℝ),
    (∀ s ∈ S, s ∈ Set.Icc (1/2) (C.l : ℝ)) → (20:ℝ) ∈ S →
    ∃ Q : Kit, Q.cfg.stencil = st ∧
      KitLawWith op C.c C.p C.l C.K S C.l C.l (1/32) Q ∧
      ∀ d ∈ C.K, SilentKit d Q

class ClipAPI : Prop where
  clip [Freq] [Later] {op : Hy (Core → Ctrl → Force)} {C : Hy Calendar} {t : D.Tune} :
    Calendar.Good C → t.Good → Std 2 op → Ev (Outlet op C) →
      ∃ (p : Hy Proposal) (pipe : Hy (VField →ₗ[ℝ] Tensor)),
        GoodProposalWith op C t p pipe ∧ Ev (SilentPlan C p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone
