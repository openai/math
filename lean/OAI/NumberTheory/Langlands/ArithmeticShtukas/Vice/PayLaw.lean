module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Paid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funding
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw

/-!
# Vertical promo activation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

class Vice.PayLaw : Prop where
  start {F : Type} [Field F] [NumberField F] {g : Config F}
    {L : Ac.{0}} [Tensor L] [Serre.Available.{0}] {G : GGov g L}
    {s : Stage g.d.N} {Ang : Type} {x y : s.Packet} {Ω : UFrame Ang}
    {P : Nat.Primes} {Q : Service g.setup L P} {v : EraStock G} {R : Q.Reader v s Ang}
    {q : Fuel} :
    Q.Funded q → R.Live x y Ω → v.Sound → R.Open x y Ω
  paid {F : Type} [Field F] [NumberField F] {g : Config F}
    {L : Ac.{0}} [Tensor L] [Serre.Available.{0}] {G : GGov g L}
    {s : Stage g.d.N} {Ang : Type} {x y : s.Packet} {Ω : UFrame Ang}
    {P : Nat.Primes} {Q : Service g.setup L P} {v : EraStock G} {R : Q.Reader v s Ang}
    {D : Depot L} {a : Q.film.Tariff D} :
    D.Law → R.Hired x y Ω a → R.Paid x y Ω a

end OAI.NumberTheory.Langlands.ArithmeticShtukas
