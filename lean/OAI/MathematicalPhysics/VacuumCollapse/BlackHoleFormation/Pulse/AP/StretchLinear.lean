module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnSmooth

/-!
# Zoom as block diagonal linear action
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ContDiff

private def scale {m : ℕ} (r : ℝ) (k : Fin m → ℤ) :
    (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  fdCLM (fun v i => (r : ℂ)^k i * v i)
    (fun _ _ => funext fun _ => mul_add ..)
    (fun a v => funext fun i => mul_smul_comm a _ (v i))

public section

def Conn.zoomL (r : ℝ) : Conn →L[ℝ] Conn :=
  let s := scale r Zoom.wt
  let d := scale r (fun i => Zoom.wt i - 1)
  mkL.comp ((s.comp aL).prod <| (s.comp bL).prod <| (s.comp cL).prod <|
    (d.comp tL).prod (d.comp qL))

def psiZoomL (r : ℝ) : (Fin 5 → ℂ) →L[ℝ] (Fin 5 → ℂ) :=
  scale r (fun j => 1 - (j.val : ℤ))

def State.zoomL (r : ℝ) : State →L[ℝ] State :=
  ofConnL.comp (((Conn.zoomL r).comp connL).prod ((psiZoomL r).comp psiL))

namespace State
variable (r : ℝ) (s : State)

theorem zoomL_apply : zoomL r s = s.zoom r := by rfl
theorem zoom_conn : (s.zoom r).conn = Conn.zoomL r s.conn := by rfl
theorem zoom_psi : (s.zoom r).psi = psiZoomL r s.psi := by rfl

end State

theorem psiZoomL_apply (r : ℝ) (v : Fin 5 → ℂ) (j : Fin 5) :
    psiZoomL r v j = (r : ℂ) ^ (1 - (j.val : ℤ)) * v j := by rfl

variable {n : ℕ∞ω} {r : ℝ}

private theorem cdAux (hr : r ≠ 0) (s : State) :
    ContDiffAt ℝ n (fun t => s.zoom t) r :=
  (State.contDiffAt_zoom (p := (r,s)) hr).comp r (contDiffAt_id.prodMk contDiffAt_const)

theorem State.contDiffAt_zoomL (hr : r ≠ 0) : ContDiffAt ℝ n zoomL r :=
  cd_clm (cdAux hr)

theorem Conn.contDiffAt_zoomL (hr : r ≠ 0) : ContDiffAt ℝ n zoomL r :=
  cd_clm fun c => (cdAux hr (.ofConn c 0)).fst

theorem contDiffAt_psiZoomL (hr : r ≠ 0) : ContDiffAt ℝ n psiZoomL r :=
  cd_clm fun v => (cdAux hr (.ofConn 0 v)).snd

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
