module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Voucher

/-!
# Coastal voucher criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Depot L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {P : Nat.Primes}

namespace Service

/-- Uniform vouchers on sufficiently deep coast tags. -/
def CoastLodge (g : Config F) (Q : Service g.setup L P)
    (a : Q.film.Tariff D) : Prop :=
  ∀ {p : Spark g} {A : Face}, p.Short → p.face ⊆ A →
  ∀ {s : Stage g.d.N} (y : s.Packet),
  ∃ (M : ℝ) (h : ℤ) (r : ℝ), ∀ (k : s.Packet → ℤ) (z : Cyc.Pt P) (w : ℝ),
    (∀ j, h ≤ k j) → r ≤ Cyc.v z.val → 1 ≤ w →
    a.Voucher M p.face A (g.coast Q.scope y k z p.colors) w

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
