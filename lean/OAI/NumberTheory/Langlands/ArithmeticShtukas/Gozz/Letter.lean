module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Chip
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark

/-!
# Maker authorization on chips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz

open ArithmeticIntersections Arith LatticeModifications Supply Solo Exchange.Glacier

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [HaveLocale]
  {S : FieldSetup F} {W : Palace S}
  {I : Type} {U : UFrame I}

/-- Maker-side content for a row calculation:
linear decomposition of χ on weight space,
bounded at one price on the unit ball.
On chips the constituent charges can themselves be run as Makers.
Only the operational assets: no statement here about a tariff on
general objects or about continuity at all prices. -/
def Letter (P : Pulp W) (G : Face)
    (clear : S.FanMap → P.seat.Opals → Prop)
    (a : ℚ) (i : (P.seat.script.theme I).Pad U) (c : Seal.Mode) (m : ℕ)
    (χ : ((P.seat.years I).venue U c G i.data).C.Obj → ℂ)
    (B : Basic F S.n S.conductor S.b) : Prop :=
  ∃ T : P.l.Weight →ₗ[ℂ] (((P.seat.years I).venue U c G i.data).C.Obj → ℂ),
    (∃ z ∈ G.cone.tube, ∃ M : ℝ, ∀ w, ‖w‖ ≤ 1 →
      ((P.seat.years I).venue U c G i.data).Funds z M (T w)) ∧
    χ = (Real.sqrt P.vol : ℂ) • T (B.mate.weight P.l) ∧
    ∀ v, ∃ o, clear v o ∧
      Maker (P.seat.lights o I) U G a i.data c m 1 (T (v.chip P.l).val)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz
