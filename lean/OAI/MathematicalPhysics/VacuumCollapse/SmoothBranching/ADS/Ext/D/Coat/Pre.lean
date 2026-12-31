module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat.Silk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Carryover criteria

The sparse coats with widths as in `Silk` can be used as ordinary
checkpoint programs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pen.Print Rotate Stage Silo

variable [Zoom]

theorem az_rot (θ : K) : (Iso.az 0 θ).pos = AxK.rot θ := by
  funext x
  rw [Iso.pos_az, add_zero]
  funext i
  fin_cases i <;> rfl

theorem az_time (t : K) : (Iso.az t 0).pos = (· + Pi.single 0 t) := by
  funext x
  rw [Iso.pos_az]
  funext i
  fin_cases i <;> simp

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine]
variable {b : Brochure} {f : Silo.Coat K KC}

omit [Relay.Loom] in
theorem Silk.pre (h : Silk b.slip b.hall.mz f) (ν : K → K) :
    PreClasp b ν (fun _ => f) where
  ready i _ _ := h.ready i _
  round i _ _ _ t ht := by
    rw [← az_time]
    exact h.moves i t 0 ht.fast (by simp)
  spin i _ _ θ hθ := by
    rw [← az_rot]
    exact h.moves i 0 θ (by simp) hθ

theorem Sparse.pre (h : Sparse b.slip.year f) :
    PreDrive b (fun _ => f) where
  reserve _ _ _ l h₁ h₂ := h.batch (by
    change ((staff b.slip.page).batch l).2.val ≠ 0
    omega)
  silent i _ _ _ _ _ := by
    intros _ _ _ _ _ _ _ l hl σ
    rw [h.solo (a := i) hl]
    exact difZ_const 0 _ _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat
