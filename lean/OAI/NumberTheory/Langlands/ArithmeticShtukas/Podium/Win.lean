module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Panel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Link.Derby
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Daylot.DayPair
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown

/-!
# Panel crown

Crown at the degree of the pairing of the lone sensor ray with the
panel daylot. Use the big layout for the pin comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable [Db.Law] {a o : Room K r} {g : SSP.Gate a.br.W o.br.W} {Λ : Type}

abbrev Win (e : Link a o) (p : SSP.Prize Λ g e.b.base (core r))
    (s : ℕ → ℕ) (d : ℕ) (x : Panel) :=
  Laureate.Crown p (e.derby x.F (big r)) ((x.solo d).pair x.F s).degree

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
