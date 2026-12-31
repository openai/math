module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.CtrlLow
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Tube.Defs

/-!
# Measurement belt inside tubes
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section

open SmoothBranching
open SmoothBranching.CEFE Thread Gauge
open Filter Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology ContDiff

lemma Gauge.x_mem_of_belt {y : V 3} (hy : y ∈ belt 0.01) (t : ℝ) :
    x (tx t y) ∈ Icc 0.24 0.26 := by
  rw [x_tx]
  change |2 - rad y - 1/4| ≤ 0.01 at hy
  obtain ⟨hl, hu⟩ := abs_le.mp hy
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

namespace Tube.Good

variable {u : Tube} {T : ℝ} {y : V 3}

lemma belt_shell (h : u.Good T) (hy : y ∈ belt 0.01) : y ∈ u.shell T := by
  rw [u.mem_shell', ← x_tx T]
  obtain ⟨hl, hu⟩ := x_mem_of_belt hy T
  exact ⟨h.outer.trans ((by norm_num : (0.1:ℝ) ≤ 0.24).trans hl),
    hu.trans ((by norm_num : (0.26:ℝ) ≤ 0.5).trans h.inner.1)⟩

lemma belt_dom (h : u.Good T) {t : ℝ} (ht : t ∈ Icc 0 T) (hy : y ∈ belt 0.01) :
    tx t y ∈ u.dom T :=
  u.tx_dom.mpr ⟨ht, (h.mono ht).belt_shell hy⟩

end Tube.Good

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
