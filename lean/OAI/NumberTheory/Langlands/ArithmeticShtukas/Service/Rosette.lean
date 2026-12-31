module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Terminal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lodge

/-!
# Calibration certificate for a Lag Lodge at lit appointments
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas


open LatticeModifications Supply Emission
variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    [Serre.Available.{0}]
variable {L : Ac.{0}} [Tensor L]
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {k : TFun N L}
    {m : Seal.Mode}

/-- Each sufficiently large terminal pose issues a ribbon wage, when
the same unary palette is both visibility and frontier. -/
def Service.Rosette (P : Nat.Primes) (Q : Service g.setup L P)
    (a : Q.film.Tariff (bareDepot L m)) (k : TFun N L) : Prop :=
  ∀ {A Y}, Service.Lights (g := g) P A A Y →
    ∀ t w, 0 ≤ t → 1 ≤ w →
      a.Ribbons k A A (g.plainLag Q.scope t Y) w

end OAI.NumberTheory.Langlands.ArithmeticShtukas
