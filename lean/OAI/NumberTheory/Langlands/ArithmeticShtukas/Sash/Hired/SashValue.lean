module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.FaceValue
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.PromoStationPlate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Honor
public import OAI.NumberTheory.Langlands.LatticeModifications.BoothService
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.PlainValue
import OAI.NumberTheory.Langlands.Earnings
import OAI.NumberTheory.Langlands.Kindled

/-!
# Horizontal passbooks from the paled Booth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired

open scoped Ac

open LatticeModifications FieldSetup Wall Supply Rush Lander Author Emission

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
variable {r : Sash g l floor} [Serre.Available.{0}] {o : x.Slot H} {k : Census}

theorem faceValue [Lab.BookLaw] (rdy : r.Hired k) (v : o.Serves (k.emblem l))
    (b : r.A.Rig) (n : Seal.Mode) :
    P.service.FaceValue g (bareDepot K n) := by
  intro f j lag X W slots pos _star fit w
  have late := (g.plainLag_kindled l floor pos X j).fits
  have h := r.holds_late rfl slots late
  have hsp := v.evergreen.spots h.nonempty le_rfl fit
  have hi := rdy.issue v w hsp h
  exact Album.Snap.plain_nominal b hi.toReport n (hi.lights n).staffed

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired
