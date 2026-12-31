module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WideService
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm.Panel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff

/-!
# Resizing terminal fees on the coast
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

variable {P : Nat.Primes}

def WideService.CoastResize (g : Config F) (Q : WideService g.setup L P)
    (m : Seal.Mode) (a : Q.service.film.Tariff (bareDepot L m)) : Prop :=
  ∀ {p : Spark g} {A : Face}, p.Short → p.face ⊆ A →
    ∀ {s : Stage g.d.N} (y : s.Packet), ∃ (h : ℤ) (r : ℝ),
    ∀ (k : s.Packet → ℤ) (z : Cyc.Pt P) (w W : ℝ),
      (∀ j, h ≤ k j) → r ≤ Cyc.v z.val → 1 ≤ w → w ≤ W →
      let t := g.coast Q.scope y k z p.colors
      (Q.reels.lift m p.face A t w W).pull (a.fee p.face A t W) =
        (w / W) • a.fee p.face A t w

end OAI.NumberTheory.Langlands.ArithmeticShtukas
