module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paygrade.Shoal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff

/-!
# Transfer from a ticket to year fees
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F}
  {p : Nat.Primes} {o : g.setup.Scope p}
  {L : Ac.{0}} [Tensor L]
  {S : Script} {q : Film o L S}

namespace Alidade

open FieldSetup Wall Paygrade
open AG AG.Space Cyclic
open Film.Fountain

variable [Serre.Available.{0}] {D : Depot L}
variable [BM (Space o.ground.k)] [WTProgram (o.roster Unit)]
variable {s : Sunset o}
variable (b : s.Tables)
variable (f : q.Fountain D)

abbrev atLag (c : Face) (n : ℕ) (k : g.d.High → ℤ) (Y : Col → g.clock.Color) :=
  b.sunlit _ (lagSound o k Y n) c (g.plainLag o k Y).sched

abbrev Sold (n : ℕ) (c : Face) (k : g.d.High → ℤ) (Y : Col → g.clock.Color)
    (v : Ticket o) (a : q.Tariff D) :=
  ∀ᶠ w in atTop, (f.spray (atLag b c n k Y) (g.plainLag o k Y) w).income () (degree g) 0 v =
    a.fee c c (g.plainLag o k Y) w


def Sells (a : Ticket o → q.Tariff D) : Prop :=
  ∀ {n} {c : Face} {k Y}, c.slots = {n} →
    Paygrade.Coupon s (g.plainLag o k Y) n c (lagSound o k Y n) →
    ∀ v, Sold b f n c k Y v (a v)

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
