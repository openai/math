module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll.Accolade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Rosette
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aisle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Ovation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.MatchesRange

/-!
# Awarding reprise accolades
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas


open LatticeModifications Supply Emission

class AccoladeLaw (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] : Prop where
  award [Serre.Available.{0}]
    {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] {m : Seal.Mode}
    {R : RGov g K L} {q : Fuel}
    {Ξ : Galaxy g K} {o : Payroll (bareDepot L m) R Ξ} {κ : TFun N L} :
    Aisle R q (bareDepot L m) → o.Fair → R.year.Hum κ →
    (∀ d : Donor K, d.p ∉ g.S₀ →
      ∃ (Q : Service g.setup L d.p) (r : Q.RHitch R)
        (a : Q.film.Tariff (bareDepot L m)),
      Q.ROvation d r ∧ Q.scope.theta = g.frob d.F ∧
      Q.LagLodge a ∧ Q.MatchesRange d r a o ∧
      (∀ w, (Q.film.year w).Hum κ) ∧ Q.Rosette d.p a κ) →
    o.Accolade κ

end OAI.NumberTheory.Langlands.ArithmeticShtukas
