module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

/-!
# Rewrite and saturation attributes for coordinate derivative bounds

Registers rules for `evrw` and `sati` under the basic symbol predicates
`UCAt`, `Sym`, `Drift` (the saturation rules for the latter two target
subpower gauge with countable axes).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat

set_option autoImplicit false

public section

open scoped EvRW

derive_ev UCAt, Gauge.Sym, Gauge.Drift

open scoped Tactic

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞}

@[sat_rule]
theorem ucAt : Sat fun z : ℋ ((E → F) × E) => UCAt k z.1 z.2 := by sati

variable [Axes E ι] [Countable ι] {m : Mask ι} {K : Scale}

@[sat_rule]
theorem symbol : Sat fun z : ℋ ((E → F) × E × (ι → ℝ) × ℝ) =>
    K.g.Sym k z.1 z.2.1 z.2.2.1 z.2.2.2 m := by sati

@[sat_rule]
theorem drift : Sat fun z : ℋ ((E → F) × E × (ι → ℝ) × ℝ) =>
    K.g.Drift k z.1 z.2.1 z.2.2.1 z.2.2.2 m := by sati

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat
