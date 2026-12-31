module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.MkRoster

/-!
# Applicability with common system
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Arith Folio

variable {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
variable [Full B.R] [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [OC.HavePrimeAct]
variable {N : Type} [Nontrivial N]

/-- For **every** choice of system as in D's Schedule:
apply the sensor comparison package with split shifts on the
**same** roster and shelf. -/
theorem depot [StationTheorem] {s : OC.Scale}
    (d : OC.Realization s B) (T : PlaceTower) (f : Oscillator.Frame s)
    (agenda : Schedule B.ground N)
    (Q : System B.ground N) (law : Q.Law f.m)
    (p) (book : Librarian f.m Q.gen p) :
    let X := mkRoster d T f Q law
    Nonempty (Station X) ∧ ∃ k : Shelf X, k.q = p :=
  ⟨StationTheorem.station _, ⟨⟨agenda, p, book⟩, rfl⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
