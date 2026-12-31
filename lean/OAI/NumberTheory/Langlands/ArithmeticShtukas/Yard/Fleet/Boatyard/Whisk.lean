module

public import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-! Interchange with unit stakes. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boatyard

open CategoryTheory.Langlands
open LatticeModifications
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} {F : AF N C} {A : Active F}
variable {g h k : G}
local notation "𝟙" => tUnit N

private lemma whisk (f : Car R A g 𝟙 𝟙) : f.whiskL 𝟙 = f.whiskR 𝟙 := by
  have hb : (tBraid 𝟙 𝟙).hom = aid _ := by
    apply (tLUnit 𝟙).hom_isIso.cancel_right.mp
    rw [tBraid_tLUnit, tLUnit_tUnit, Mor.aid_seq]
  have hi := (tBraid 𝟙 𝟙).hom_inv
  rw [hb, Mor.aid_seq] at hi
  apply Car.ext
  rw [Car.whiskR, Car.arr_mk, hb, hi, tMap_aid, F.map_aid, F.map_aid,
    Mor.aid_seq, Mor.seq_aid]

private lemma cancel {f f' : Car R A g 𝟙 𝟙} (e : f.whiskL 𝟙 = f'.whiskL 𝟙) :
    f = f' := by
  have a := congrArg Car.arr e
  simp only [Car.whiskL, Car.arr_mk] at a
  rw [(F.map_isIso (IsoA.inv_isIso _)).cancel_right] at a
  apply Car.ext
  apply (F.map_isIso (tLUnit 𝟙).hom_isIso).cancel_left.mp
  rw [← A.wl_unit, ← A.wl_unit, a]

lemma interchange (f : Car R A g 𝟙 𝟙) (t : Car R A h 𝟙 𝟙)
    (e : g+h=k) (d : h+g=k) (s : A.Commute f.arr t.arr) :
    f.thenTo t e = t.thenTo f d := by
  apply cancel
  rw [Car.whiskL_thenTo, Car.whiskL_thenTo, whisk f]
  exact f.interchange t e d s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boatyard
