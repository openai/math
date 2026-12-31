module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Tack
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.DrydockKit

/-!
# Posting offer through recoring
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac

open Supply Place
section
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable [JacketKit]

open Wall

variable {Flt : Fleet B.rates p}
  (μ : Mist l y t) (c : t.DayRights s l y Flt)

/-- Both bare and paid recoring. The tack always exists here (via `Status.tack`). -/
structure Haul : Prop where
  bare {f : Face} {I : Type} {U : UFrame I} {x : Rise l y I} {r : x.Forms t}
      {d d' : Deck U} {k : Cabin} (ρ : k.Reindex x.cabin)
      (b : x.Tack s c.amber.valid ρ r)
      (h : x.Stay t f d r)
      (h' : (x.recore k).Stay t f d' (x.paint c.amber.valid ρ r))
      {u : _} {w : _} :
    Policy.Recore ρ u w →
    (h.thin c).Posts (h'.thin c) (b.bridge U) u w
  paid {f : Face} {Z : Finset ℕ} {σ : Type}
      {z : Island l y} {L : Legend l y Z σ}
      {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
      {M : Maze t c.mood z L Q} (pay : M.Finance c.amber.valid)
      {I : Type} {U : UFrame I} (k : Maze.Floor z U) {r : k.x.Forms t}
      {k' : Cabin} (ρ : k'.Reindex k.cabin)
      (b : k.x.Tack s c.amber.valid ρ r)
      (d : Deck U)
      (h : k.Tower μ f r)
      (h' : Maze.Floor.Tower ⟨d,k',k.H⟩ μ f (k.x.paint c.amber.valid ρ r))
      {u : _} {w : _} :
    Policy.Recore ρ u w →
    (pay.paid k h).Posts (pay.paid _ h') (b.bridge U) u w

end

class HaulKit : Prop where
  haul [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {m : Actual B p} {t : Timbral m} {g : Foundry B S} {s : g.Shop} {Flt : Fleet B.rates p}
    {c : t.DayRights s l y Flt} {μ : Mist l y t} [JacketKit] :
    Snowman c μ → Haul μ c

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
