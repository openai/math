module
public import OAI.NumberTheory.Langlands.Passer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Stores
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Turns
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production

/-!
# EP merchant service

Special witness for one sparse D horizontal arrow on the actual side,
allowing comparison on the two sides. The D hedge uses the paper guard
(possibly extra wide); EP clearance is at Sleeve level (Bare W / Paid H).
Vacancy pivots provide isos on live plates. Both clearance and vacancies
can be reused in the bare width.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open LatticeModifications Place Supply PIT Cart Emporium

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

abbrev Trail.saleHedge (k : a.Trail) := k.bill.grove.hedge

abbrev Trail.w_crossing (k : a.Trail) :=
  k.crossing (Rise.Season.bare (x := x)).level

abbrev Trail.w_lamp (k : a.Trail) : Lamps k.engine :=
  fun i => (Rise.Season.bare (x := x)).glow m.toPodium i.1

/-- Merchant service at this venue. -/
structure Mall (a : Arena x t s U f D ι) [AddCommGroup D] : Prop where
  supplied : Supplied a.hedge
  sells (k : a.Trail) : Sells a.hedge k.saleHedge Sigma.fst k.passer k.office.lamp
  turns (k : a.Trail) {n} : k.bill.Stocked n → Turns k.bill k.office.lamp
  narrow (k : a.Trail)
    {x y : Sparse a.hedge} {f : (sparse a.hedge).graph.edge x y}
    {c : Invoice Sigma.fst k.saleHedge f} : c.Good k.passer → c.Good k.w_crossing
  pivots (k : a.Trail)
    {x y : Sparse a.hedge} {f : (sparse a.hedge).graph.edge x y}
    {c : Invoice Sigma.fst k.saleHedge f} : c.Pivots k.office.lamp → c.Pivots k.w_lamp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
