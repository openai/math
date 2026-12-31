module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOptics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityRound

/-!
# The far piece and its compactification (V.Q0)

A single rectangular coordinate chart: zeroth coordinate `-Y`, remaining spatial radius
equal to `-u`; `y = Y/|u|` is a defining function for Scri. Both `u` and `y` are optical
functions, so `u-y` increases to the future and `-Y` is temporal at finite points.

The gate is `Y=gate`. The far piece has `u ≤ -1` and on the horizon `u = -1`.
`d` permits an extension through the horizon and beyond its cut of Scri.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Topology

/-- Raw far piece coordinates. -/
structure Far where
  gate : ℝ
  h : X 4 → Mat 4
  scale : ℝ

namespace Far

variable (F : Far)

/-- Closed compactification domain including gate, Scri, temporary boundary. -/
def domain (d : ℝ) : Set (X 4) :=
  {x | -F.gate ≤ x 0 ∧ x 0 ≤ 0 ∧ ret x ≤ -1 + d}

/-- Physical metric. -/
def g (x : X 4) : Mat 4 := F.scale^2 • Opt.phys F.h x

structure OK (d : ℝ) : Prop where
  gate_pos : 0 < F.gate
  scale_pos : 0 < F.scale
  d_pos : 0 < d
  d_lt : d < 1
  reg : ∀ x ∈ F.domain d, MetricAt 1 F.h x
  interior : ∀ x ∈ F.domain d, x 0 < 0 → CAt 100 F.h x
  vac : ∀ x ∈ F.domain d, x 0 < 0 → ric (Opt.phys F.h) x = 0
  holder : ∀ x ∈ F.domain d,
    ∃ C, ∃ U ∈ 𝓝[F.domain d] x, ∀ a ∈ U, ∀ b ∈ U,
      ‖fderiv ℝ F.h a - fderiv ℝ F.h b‖ ≤ C * Real.sqrt ‖a - b‖
  tangential : ∀ x ∈ F.domain d, ∀ i : Fin 3, CAt 1 (pd i.succ F.h) x
  optical : ∀ x ∈ F.domain d, Opt.Form x (F.h x)
  bounded : ∃ c > 0, ∀ x ∈ F.domain d, x 0 = 0 → c ≤ Opt.f x (F.h x)
  scri : ∀ x ∈ F.domain d, x 0 = 0 → hess F.h uncY x = 0
  round : RoundCuts F.h

end Far

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global
