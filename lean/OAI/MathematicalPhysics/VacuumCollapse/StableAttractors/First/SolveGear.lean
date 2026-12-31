module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Collections of fields with dilation

Simple bookkeeping to apply norms or predicates to all components,
uniformly across combinations including gas variables. E.g. for a
spacetime `f : X 4 → E`, `Gear.Valid P f` is `f 0 = 0 ∧ P f`.
The dilation `Gear.scale t` pulls back by x ↦ t x.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Procedure consuming one field. -/
abbrev Check (Y : Type) := ∀ {d : ℕ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  (X d → E) → Y

/-- A collection of raw fields. `Valid` checks representation conditions
and applies a predicate on each constituent field (possibly repacked).
`size` reports the maximum of a given measurement. -/
class Gear (F : Type) where
  scale : ℝ → F → F
  Valid : Check Prop → F → Prop
  size : Check ℝ → F → ℝ

namespace Gear

instance gearFn {d : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Gear (X d → E) where
  scale t f x := f (t • x)
  Valid p f := f 0 = 0 ∧ p f
  size q f := q f

instance gearProd {F G : Type} [Gear F] [Gear G] : Gear (F × G) where
  scale t f := (scale t f.1, scale t f.2)
  Valid p f := Valid p f.1 ∧ Valid p f.2
  size q f := max (size q f.1) (size q f.2)

end Gear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
