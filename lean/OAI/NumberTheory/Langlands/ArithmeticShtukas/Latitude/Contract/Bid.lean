module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Dealer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Sunny
import OAI.NumberTheory.Langlands.LatticeModifications.Region

/-!
# Contracting a donor bid

After fixing a donor prime and domain, a single bid suffices for
all Sunny sites: their common pigment lies in the domain's compact
envelope and enjoys the strictness required of bid regions. No
slot identifiers or poses have yet been fixed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude

open LatticeModifications Clearance Mandate Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {D : Domain S.clock} {t : TariffCard} {P : Site l y} {L : Layout P}

open Iris

structure Contract (d : Dealer S) (p : Nat.Primes) (D : Domain S.clock) (b : Bid) : Prop where
  good : b.Good
  wins {l : S.Scope p} {y} {P : Site l y} : P.Good →
    ∀ L : Layout P, Sunny D L →
    d.wins p P.s.q.shape (P.t.sched.paint P.X L.wx) P.s.w b

theorem Contract.exists_bid {d : Dealer S} (hd : d.Coverage) (g : D.Good) (p : Nat.Primes) :
    ∃ b, Contract d p D b := by
  obtain ⟨b, hb, hp⟩ := hd p (D.region p) D.σ g.pos (g.region_compact p) (g.region_bold p)
  refine ⟨b, hb, fun {l y P} hP L s => hp _ _ ?_ _ s.blue.speed⟩
  rw [Domain.region_eq hP.sane.ordinary s.strict]
  exact s.red.envelope_left g _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude
