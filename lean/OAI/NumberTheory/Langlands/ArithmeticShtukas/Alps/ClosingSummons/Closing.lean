module

public import OAI.NumberTheory.Langlands.Closing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sponsor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Footing

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT
open scoped Ac

class ClosingSummons : Prop where
  bare
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {m : Actual B p} {t : Timbral m}
    [QLinear B.N] {g : Foundry B S} {s : g.Shop} {f : Face}
    {Flt : Fleet B.rates p} {c : t.DayRights s l y Flt} {μ : Mist l y t}
    {x : Rise l y I} {d : Deck U} {r : x.Forms t} {H : I → ℝ}
    (sep : ∀ z, Display.Separable z t.pod)
    (σ : Snowman c μ)
    (h : x.Stay t f d r) (le : ∀ i, x.W i ≤ (Cloud.normalize (H i)).val)
    (tale : Tale μ c (h.bare c H)) :
      (h.bare c H).Closing (h.bare c H).beta f.cone
  paid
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
    (σ : Snowman c μ)
    (pays : M.Finance c.amber.valid)
    (k : Maze.Floor z U) {r} (h : k.Tower μ f r) :
      (pays.paid k h).Closing (pays.paid k h).beta Q.footing.cone

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
