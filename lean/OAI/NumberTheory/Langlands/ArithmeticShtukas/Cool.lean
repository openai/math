module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lodge

/-!
# Uniform base rate for salary tariffs

Like LagLodge except we demand a constant uniform in the donor,
while requiring funding only at base price.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open LatticeModifications Filter

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

def Cool
    (Q : ∀ d : Donor K, d.p ∉ g.S₀ → Service g.setup L d.p)
    {D : Depot L} (a : ∀ d hd, (Q d hd).film.Tariff D) : Prop :=
  ∀ {A B X}, (∀ p, Service.Lights (g := g) p A B X) →
    ∃ M, 0 ≤ M ∧ ∀ d hd, ∀ᶠ Y in Service.nearLights (g := g) B X, ∀ k w, 0 ≤ k → 1 ≤ w →
      (a d hd).Voucher M A B (g.plainLag (Q d hd).scope k Y) w

end OAI.NumberTheory.Langlands.ArithmeticShtukas
