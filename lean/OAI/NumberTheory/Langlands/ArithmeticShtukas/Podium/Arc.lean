module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Flight

/-!
# Wire synchronization across rooms

Static witness, independent of slot and layout. Its latch condition
is solely at the room records.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r}

structure Arc (e : Link a o) (g : SSP.Gate a.br.W o.br.W) where
  adjusts : e.k.Adjusts a.street o.street
  whole : e.scope.Whole
  closed : ∀ᶠ i in a.U.f, ∀ good, (e.scope.foot i good).lens.Closed
  free (v : S.Region) : S.Bank v → ∀ᶠ i in a.U.f, ∀ good,
    (e.scope.foot i good).lens.Issues₂ ⊥ (fun _ => v)
  carries : g.Carries e.b.base
  castor : Castor g e.b.base
  latch : castor.Compatible (z := a.bow) (w := o.bow) e.scope

namespace Arc

variable {e : Link a o} {g : SSP.Gate a.br.W o.br.W} (u : Arc e g)

abbrev helm : Helm a.bow.cruise o.bow.cruise e.b :=
  ⟨e.scope, u.whole, u.closed⟩

abbrev flight : Flight a.bow o.bow e.b g :=
  ⟨u.helm, u.free, u.castor, u.latch, u.carries⟩

end Arc
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
