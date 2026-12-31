module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Maze.Podium
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Chime
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sponsor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Stay.Bronze
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Maze.Finance.Gold
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.LinkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BillingClose
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-!
# Prize activation hooks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.Filter LatticeModifications Supply PIT
open scoped Ac

open Place Wall Lander Mitten
variable [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {Flt : Fleet B.rates p}
variable {x : Rise l y I}

attribute [local instance]
  Forge.burstLaw Forge.wheelLaw Forge.DialLaw.proved

namespace Rise.Stay
variable {c : t.DayRights s l y Flt} {d : Deck U} {r : x.Forms t} {H : I → ℝ}
variable [JacketKit]

theorem prize (h : x.Stay t f d r)
    {β : (h.bare c H).Ballot}
    (basic : ((h.bare c H).edict β).Basic) (nx : (h.bare c H).Nickel β) :
    Prize ((h.bare c H).edict β) (f.light (dims S)) f.cone := by
  exact h.bronze basic nx

end Rise.Stay

namespace Maze

variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {w : m.Warranty s l Flt}

variable (M : Maze t w z L Q)

namespace Finance

variable [JacketKit] {μ : Mist l y t} {v : t.Valid}
variable {M} (pays : M.Finance v) {k : Floor z U} {r : k.x.Forms t}
  (h : k.Tower μ f r)

attribute [local instance]
  Author.Closure.linkKit Teller.Close.billing

theorem powered (sp : (pays.paid k h).Sponsor) :
    pays.Powered k h (pays.paid k h).beta := by
  have : Dust.ChartKit := Dust.chartKit
  exact pays.gold h sp

end Finance
end Maze

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
