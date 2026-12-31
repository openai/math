module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Weft.RimWeft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWard

/-!
# Passing from weft to stave thread criteria
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Weft.Pattern.Paid

set_option autoImplicit false

@[expose] public section
noncomputable section

open DSL ZoomCalc Stave

variable [Zoom] {p : Pattern K} {r : Gear}

theorem grid (h : p.Paid r.stitch (ask r)) {f : Half K}
    (e : f.knit = p.knit) (l : Launch K) : f.Grid r l := by
  have e' : f.shot.knit = p.knit := e
  have m : f.shot.mesh l = p.matrix := by rw [Lens.Shot.mesh, e', p.mesh]
  exact ⟨m.symm ▸ h.price, m.symm ▸ h.det, fun _ => by rw [e, m, knit_add]; rfl⟩

theorem thread (h : p.Paid r.stitch (ask r)) {f : K → Half K}
    (ek : ∀ v, (f v).knit = p.knit)
    (ef : (∀ v, (f v).fine = p.fine) ∨ (∀ v, (f v).fine = 0))
    (v : K) (l : Launch K) : Half.Thread r f v l := by
  constructor
  · simp only [ek]
    exact h.knit_dif _
  · rcases ef with e|e
    · simp only [e]
      exact h.fine_dif _
    · intro _ _
      simp only [e, Pi.zero_apply]
      rw [(HasDifZ.const _).difZ]
      exact .zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Weft.Pattern.Paid
