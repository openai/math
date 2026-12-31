module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusJob
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Aligned -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# Packed pullback in aligned coordinates

For a solution, the aligned metric reads out via `Play.pull`
(as used e.g. in packet constructions). We record also covariance
between two plays for the linearization under shifts.
See also `Arena` for
the pulled wave-operator data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false

public section

open ER

variable {c : Source.Config} {p : Play c}

theorem tensor_pull (p : Play c) : ER.tensor p.pull = p.aligned := /-impl-/
  funext (tensor_pullTen _ _)

theorem Solves.pull_temporal [c.Ready] (h : p.Solves) {x} (hx : x ∈ p.D) :
    TemporalAt ↑(mid c - 1) (ER.tensor p.pull) x := /-impl-/
  p.tensor_pull.symm ▸ h.aligned_temporal hx

theorem pull_translate {q : Play c} {r : ℝ}
    (hs : ∀ t, q.pose (t+r) = p.pose t)
    (hg : ∀ z, q.g (z + X.cons r 0) = p.g z)
    (z) : q.pull (z + X.cons r 0) = p.pull z := /-impl-/ by
  have e (w) : q.phi (w + X.cons r 0) = p.phi w + X.cons r 0 := by
    simp [phi, Source.chart, hs, ← X.cons_add]
  have j : jac q.phi (z + X.cons r 0) = jac p.phi z := by
    rw [jac_eq, jac_eq, ← fderiv_comp_add_right, funext e, fderiv_add_const]
  rw [pull, pull, pullTen_eq, pullTen_eq, j, e, hg]

theorem Solves.pull_periodic (h : p.Solves) : Cyl.Periodic p.pull p.L := /-impl-/
  pull_translate h.charts.pose_per h.periodic.g

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
