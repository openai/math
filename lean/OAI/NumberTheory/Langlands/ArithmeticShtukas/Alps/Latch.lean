module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Footing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Platform
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Vase.Desk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Rig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman
public import OAI.NumberTheory.Langlands.DisplayAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Day

/-!
# Traversable era playbills

D and EP safety API for full platforms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT Teller Wall
open scoped Ac

section

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} [QLinear B.N] {g : Foundry B S}
variable {s : g.Shop} {Flt : Fleet B.rates p}

structure Latch (c : t.DayRights s l y Flt) (μ : Mist l y t) : Prop where
  clutch {I : Type} {U : UFrame I} {x : Rise l y I} {f : Face} {D ι : Type}
    [AddCommGroup D] [Module ℚ D] {a : Arena x t s U f D ι} (run : Tale μ c a)
    (ρ : x.Reads) :
    Cart.Clutch (a.platform ρ).full (a.vase.allow a.rd a.v)
  clutch_ep {I : Type} {U : UFrame I} {x : Rise l y I} {f : Face} {D ι : Type}
    [AddCommGroup D] [Module ℚ D] {a : Arena x t s U f D ι} (run : Tale μ c a)
    (k : a.Trail) :
    Cart.Clutch k.platform.full ((k.office.lease k.edict.st).pass false)
  polished_ep {I : Type} {U : UFrame I} {x : Rise l y I} {f : Face} {d : Deck U} {r : x.Forms t}
    (h : x.Stay t f d r) {H : I → ℝ} (k : (h.bare c H).Trail) :
    k.platform.full.Polished f.cone (f.light (dims S))
  paid_ep {I : Type} {U : UFrame I} {f : Face}
    {z : Island l y} {Z : Finset ℕ} {α : Type} {L : Legend l y Z α}
    {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
    {M : Maze t c.mood z L Q} (pays : M.Finance c.amber.valid)
    (k : Maze.Floor z U) {r : k.x.Forms t} (h : k.Tower μ f r)
    (e : (pays.paid k h).Trail) :
    e.platform.full.Polished Q.footing.cone (f.light (dims S))

end

class LatchKit : Prop where
  latch
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {m : Actual B p} {t : Timbral m} [QLinear B.N] {g : Foundry B S}
    {s : g.Shop} {Flt : Fleet B.rates p}
    {c : t.DayRights s l y Flt} {μ : Mist l y t}
    (sep : ∀ a, Display.Separable a t.pod) (σ : Snowman c μ) :
    Latch c μ

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
