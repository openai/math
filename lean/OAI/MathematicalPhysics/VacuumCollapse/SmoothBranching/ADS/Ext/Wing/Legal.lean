module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Legal ruling wings are channels
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Wing.Legal

set_option autoImplicit false

public section
noncomputable section

open DSL ZoomCalc

variable [Zoom] {r} {g} {w} {f : Wing K} {l}

/-- Regularity of the ruling switch and its endpoints on a
shining launch. Does not require a clearance between the gear costs. -/
theorem channel [ArcTheory] [FilterTheory] [TransferTheory] (p : f.Legal r g)
    (h : UniformZ w f.hinge) (a : 0 < f.shine l) : f.Channel l := by
  have i := p.aperture
  obtain ⟨s, t, cs, ct, hs, ht⟩ := i.switch a
  have b : UniformZ w (f.latch l) := h.fix_fst l
  have bound {u} (cu : f.canvas (l, u) = 1) : f.low l ≤ u ∧ u ≤ f.high l := by
    have v := i.slope (a := (l, u)) (by
      rw [i.light (cu.symm ▸ one_pos)]
      exact ⟨1, one_pos, (map_one _).le⟩)
    constructor <;> rw [← (p.warp.strictMono_slope l).le_iff_le]
    · rw [low, p.warp.slope_aff]; exact le_trans (by norm_num) v.1
    · rw [high, p.warp.slope_aff]; exact v.2.trans (by norm_num)
  exact
    { low := ((i.mono a (bound cs).1).trans hs.le).antisymm (i.hinge _).1
      high := (i.hinge _).2.antisymm (ht.ge.trans (i.mono a (bound ct).2))
      latch := fun _ => i.hinge _
      mono := i.mono a
      lifts := b.lifts
      tick := (b.lifts.difZ_local (fun x _ => ⟨Set.subset_univ _, b.hol x⟩)).comp
        (f := fun x => (x, 1)) (.pair .id (.const _)) (fun _ _ => ⟨trivial, trivial⟩)
      hasDif := fun t => (b.holAt t).hasDifZ _ }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Wing.Legal
