module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Amber
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.CloseVacuum
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.CareerClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Lantern
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Acquire
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Emmy
import OAI.NumberTheory.Langlands.LatticeModifications.Day.GalaDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Run
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Arrange

/-!
# Horizontal era booking activation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications Regional
open _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]

theorem amberLaw : ∀ᶠ t in season, AmberLaw t.W t.d := by
  filter_upwards [executed, yearReady, Cabaret.government,
    tendsto_day.eventually Day.gala] with t run ready gov gala
  let := gala.rank
  let := gala.solver
  let := gala.coast
  let := Supply.Vacuum.VacuumKit.proved
  refine arrange t.W t.d run ready gov
    gala.agency gala.shoulder ?_
    (gala.grammy (project _)) gala.movie
  intro I J U V X P z s fc j k
  refine ⟨k, ?_⟩
  exact gala.acquireHigh k.backs k.patron k.offers

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
