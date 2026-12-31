module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Wake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Dock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc

/-!
# Wake carriers at the four layouts

The same held face may need all these or just one. Keep the chosen
carry (especially at the main layout) throughout the comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W}
    (u : Arc e g) (F : Face)

namespace Arc

abbrev Awake (L : Layout S) :=
  Wake u.flight (a.dock F L) (o.dock F L) (e.pass F L)

structure Crew where
  top : u.Awake F (big r)
  low : u.Awake F (small r)
  back : u.Awake F (cache r)

/-- Issue from matching seed lanes at an approved layout. -/
theorem coast {L} (h : Allowed r L) :
    u.flight.Coast L.regionSeed := by
  obtain ⟨l,p,he⟩ := h.seedLane
  rw [he]
  exact u.adjusts.mono fun i w d => w l p (a.recd i) o.recd d

end Arc
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
