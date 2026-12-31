module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ctx
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.API

/-!
# Stationary histories and sheets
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
open SmoothBranching.CEFE

open SmoothBranching.Ultra

variable [Model.Solution]

lemma Hist.stationary_valid {p : V 4} (hp : ‖p‖ < 1/100) {S : Set (V 4)}
    (hs : ∀ z ∈ S, x z ∈ Model.band) :
    (stationary p).Valid S where
  cd hz := Model.contDiffAt_raw hp (hs _ hz)
  vac hz := Model.rawVac hp (hs _ hz)
  I _ := rfl
  cd_p _ := contDiffAt_const
  start _ _ := rfl
  small _ := hp
  regular hz := Model.contDiffAt_raw_joint hp (hs _ hz)
  frozen hz := Model.rawVac hp (hs _ hz)

namespace Sheet

variable (d : Drum) (p : Hy (V 4)) (hp : ∀ [UIdx], ‖p‖ < 1/100)

def stationary : Sheet d where
  h := Hist.stationary p
  valid := Hist.stationary_valid hp (fun _ => d.good.band)

@[simp] lemma stationary_ref [UIdx] : ((stationary d p hp).ref : V 4) = p := rfl

@[simp] lemma stationary_err : (stationary d p hp).err = 0 :=
  Err.ext
    (Jet.ext fun z => congrFun (Hist.stationary_errA p) z.val)
    (Jet.ext fun z => congrFun (Hist.stationary_errW p) z.val)
    (Jet.ext fun _ => sub_self p)

end Sheet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
