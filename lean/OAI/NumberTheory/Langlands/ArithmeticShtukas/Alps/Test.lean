module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Cornice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sponsor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Turnip

/-!
# Turnip between two tower heights in paid motion

Ask for solvability (`strong`) on the low hedge with the high guard.
For low and high roll tests respectively, we must earn equations and
units.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open LatticeModifications Place Supply PIT Cart
open scoped Ac

section

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]

/-- Two-hedge solver test. Compare `Playbill.GreenThumb`. -/
structure TwinTest (high low : Playbill M D ι) (T : Turnip M) : Prop where
  strong (peel : Prop) : T.Strong low.grove.hedge high.grove.hedge.guard peel
  permits {Y} (g : Coins M Y) : T.green g →
    permitsSow high.grove.hedge.st.U high.grove.hedge.guard g
  unit {a b} (f : high.grove.edge a b) : T.Sown high.grove.hedge f.shoot →
    ∀ d p, high.roll.live (a,d) p → high.roll.live (b,d) p →
      IsIso (high.roll.stroke (.horizontal f d) p)
  agrees {a b} (f g : low.grove.edge a b) : T.agrees f.shoot g.shoot →
    ∀ d p, low.roll.live (a,d) p → low.roll.live (b,d) p →
      low.roll.stroke (.horizontal f d) p = low.roll.stroke (.horizontal g d) p

end

class TwinSolver : Prop where
  solver
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {m : Actual B p} {t : Timbral m}
    [QLinear B.N] {g : Foundry B S} {s : g.Shop} {f : Face}
    {Flt : Fleet B.rates p} {c : t.DayRights s l y Flt} {μ : Mist l y t}
    {z : Island l y} {R : Wall.Roster} {K : Wall.Shape R} {Q : Wall.Counter K f}
    {Z : Finset ℕ} {τ : Type} {L : Legend l y Z τ}
    {M : Maze t c.mood z L Q}
    (sep : ∀ z, Display.Separable z t.pod)
    (snow : Snowman c μ)
    (pay : M.Finance c.amber.valid)
    (k : Maze.Floor z U) {r : k.x.Forms t} {H : I → ℝ}
    (h : k.Tower μ f r)
    (h' : Maze.Floor.Tower {k with H := H} μ f r)
    (n : Drains k.H H) (u : k.x.Reads) :
    let A := pay.paid k h
    let A' := pay.paid _ h'
    let high := A.bill A.beta u
    let low := A'.bill A'.beta u
    high.Setup → low.Setup → ∃ T, TwinTest high low T

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
