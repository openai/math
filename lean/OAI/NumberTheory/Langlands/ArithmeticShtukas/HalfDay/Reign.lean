module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BadgerSale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Townhall.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Sovereign.Imperial
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canonical
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WeightConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.EagleClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger.Pension
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Service
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Clerks
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Staff
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Gloaming
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Hue
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.SpringClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.Concrete

/-! The annual warranty of a HalfDay. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications Badger _root_.Filter
open scoped AG.Concrete Concrete Wall.OnPeak

variable [Zenith]

attribute [local instance]
  Lab.BookLaw.proved
  DayLaw.proved sealLaw Emission.bareDepotLaw
  springAPI

open scoped Staff

-- Heavy definitional equalities at concrete scopes (including ground instances)
set_option maxHeartbeats 400000 in
theorem sale :
    ∀ᶠ (t : HalfDay) in season, ∃ z : Sovereign, z.Imperial ∧
      ∀ (p : Townhall (g := t.g) t.W.toAgora t.c) d hd,
      ∃ T, Lantern T ∧
        (p.sash d hd).Sale (p.slot d hd) ⟨t.c, z⟩ T := by
  have h : ∀ᶠ t in season, ∃ z : Sovereign, z.Imperial ∧ @z.min = @t.c.min :=
    tendsto_day.eventually <| Day.eventually_r <| high_sovereign _
  filter_upwards [h, mailbox, hired, clerks, dusk] with t ht ma hire staff lights
  obtain ⟨z, iz, mz⟩ := ht
  refine ⟨z, iz, ?_⟩
  intro p d hd
  let l := t.W.scope d hd
  have := haveBridge
  obtain ⟨_, lit⟩ := lights _ l
  obtain ⟨_, f⟩ := franchise lit p.basic le_rfl (l.portrait Unit)
  exact f.sale (B := ⟨t.c, z⟩) (by
    change l.moon z.min ≤ l.moon t.c.min
    rw [mz])
    ⟨_, (ma p d hd).warm, rfl⟩
    (hire p d hd)
    fun w => staff p d hd _ w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
