module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Squall
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Inspection
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Manager
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Replay
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable.VariableStock

/-!
# Vertical era dial and replay

Year variable in positive width.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    {g : Config F}

variable [VelocityKit.{0}] [Reamp.{0}]

namespace Cumulus

variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    (c : Cumulus W S h hs)

/-- Vertical era stock V. -/
@[instance_reducible] def v : EraStock (W.G S (h.next hs)) where
  year := (c.d.vert.actor W.shop).year
  buttons := (c.d.vert.actor W.shop).buttons

/-- Keep a lamp drawer across widths, for era comparisons. -/
@[instance_reducible] def drawer :
    Emission.Variable W.bg.N.op (W.G S (h.next hs)).script Multiplier where
  ref := c.v.year ⟨1,one_pos⟩
  lamp w := (c.v.year w).lamp
  buttons := c.v.buttons _

theorem drawer_stock : c.drawer.stock _ = c.v := rfl

/-- Replay recipe, from spun ferry. -/
@[instance_reducible] def replay : c.v.Replay c.Ang where
  move b u w ζ := (c.d.ferrySpin b u w ζ).cruise.shift W.shop

/-- Era-width data for constant choices of width (the same for every year). -/
@[instance_reducible]
def diary (I : Type) :
    Emission.CloudYears W.bg.N.op ((W.G S (h.next hs)).script.theme I)
      (fun _ => c.d.s.D) where
  gear _ := c.drawer.ref.gear
  rolesSeed _ := c.drawer.ref.rolesSeed
  rolesTest _ := c.drawer.ref.rolesTest
  regionSeed _ := c.drawer.ref.regionSeed
  regionTest _ := c.drawer.ref.regionTest
  stampAux _ := c.drawer.ref.stampAux
  wires _ := c.drawer.ref.wires
  τ _ w := (c.drawer.lamp w).τ
  factor _ w := (c.drawer.lamp w).factor
  pos _ w := (c.drawer.lamp w).pos

theorem diary_years (I : Type) (w : Multiplier) :
    (c.diary I).years w = c.v.years (fun _ => w) := rfl

/-- Chamber routes can use exactly the same lanes. -/
abbrev verticalRoad : c.d.vert.a.B.S.Routes :=
  c.U.routes (fun _ => W.routes)

abbrev polarRoad {M : Type} (A : UFrame M) : (c.d.polar A).a.B.S.Routes :=
  (extent c.d.s A).routes (fun _ => W.routes)

omit [VelocityKit] in
theorem roads {x} (hx : c.d.Crew x) :
    ∃ r : x.a.B.S.Routes, ∀ l, x.loc (W.routes.place l) = r.place l := by
  cases hx with
  | south => exact ⟨W.routes, fun _ => rfl⟩
  | north => exact ⟨W.routes, fun _ => rfl⟩
  | polar A => exact ⟨c.polarRoad A, fun _ => rfl⟩
  | vert => exact ⟨c.verticalRoad, fun _ => rfl⟩

end Cumulus

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
