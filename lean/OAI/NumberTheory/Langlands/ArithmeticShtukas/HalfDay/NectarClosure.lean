module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar.Endowment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WeightConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar.Harvest
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Staff
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.CeremonyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.ThriftClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather

/-!
# Nectar at HalfDay

Activation for integration.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

open scoped Staff

theorem nectar [Zenith] :
    ∀ᶠ t in season, ∀ P : Solo.Pulp t.W.toPalace,
      Nectar.Endowment (W := t.W.toPalace) t.g P t.d t.r t.c := by
  let := DayLaw.proved
  let := Lab.BookLaw.proved
  let := sealLaw
  let := Oriel.receptionAPI
  let := Palm.thriftLaw
  have h := tendsto_day.eventually
    (Solo.payday.and (Solo.payor.and Solo.weather))
  refine h.mono ?_
  intro t data P
  have := data.1
  have := data.2.2.1
  have := data.2.2.2
  exact Nectar.endowment data.2.1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
