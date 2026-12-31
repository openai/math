module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.Spindle.AFWarpLead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.FinitePart

/-!
# The mixer representation

The contract `WarpCore`. The finite part is now changed to the scaled
radial variable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

noncomputable section

open Edge Pack ZoomCalc

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [Pack.PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
variable [GenericTheory]
 [AFTheory] [DispatchTheory] [PlaneTheory]

namespace Edge.Spindle
variable [Zoom]
variable {r m n : ℝ} {ℓ s : K} {c : Chord}

theorem Dock.finite_part (g : Dock r m n ℓ s c) :
    c.mixPart ℓ s = finitePart (span ℓ c) (fun v => fanfare ℓ c v * M n ℓ s c v) := by
  have h : SoftZ (fun v => fanfare ℓ c v * M n ℓ s c v) := by
    simpa [pairZ_pi,Fin.sum_univ_two,fanfare] using
      g.band.softZ.modulate (arr2 (c.sep/ℓ) 0)
  rw [g.finite_mix.2, ← inv_inv (span ℓ c), finitePart_tan h (by
    exact inv_ne_zero g.span_pos.ne')]
  apply integralZ_congr'
  intro θ ht
  rw [boxZ_set_k, Set.uIcc_of_le half_mem.1] at ht
  rw [g.at_θ ht, div_inv_eq_mul, mul_comm (_ / _) (span ℓ c)]
  rfl

theorem law (h : EdgePitch r m n ℓ s) : CoreLaw r m n ℓ s (M n ℓ s) where
  finite_part hc := (Dock.mk h hc).finite_part
  mass hc := (Dock.mk h hc).mass
  band hc := (Dock.mk h hc).band
  price hc := (Dock.mk h hc).price
  arc hm hc := arc_pi_iff.mpr (fun v =>
    joint hm (fun i hi => Dock.mk h (hc i hi)) (.const v) (by simp))
  lifts hc := (Dock.mk h hc).bobbinL (.snd .id) (.fst .id)
  mismatch hc := (Dock.mk h hc).mismatch
  change hc := (Dock.mk h hc).change
  centered hc he ho hx hy := (Dock.mk h hc).centered ho hx hy he
  parallel hc := (Dock.mk h hc).parallel
  two_small hc := (Dock.mk h hc).two_small
  root hc := (Dock.mk h hc).root

end Edge.Spindle

public theorem makeWarpCore : WarpCore where
  core h := ⟨_,Spindle.law h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.makeWarpCore

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
