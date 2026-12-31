module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Win
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.Crew.Inflate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Invested

/-!
# The winning conditions at a slot

With an arch and a crew for a panel, a winning entry gets
Laureate investments at this particular antenna, jointly at
the big layout and the boost from the small layout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
variable [Db.Law] [Probe.PricingAPI] {s : ℕ → ℕ} {d : ℕ} {x : Panel}
    {Λ : Type} {p : SSP.Prize Λ g e.b.base (core r)}

abbrev Arc.Arch.Prize (ax : u.Arch s d x) (wx : u.Crew x.F)
    (c : Win e p s d x) :=
  c.Invested (e.derby x.F (small r)) wx.low wx.top wx.inflate ax.antenna (squeeze r)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
