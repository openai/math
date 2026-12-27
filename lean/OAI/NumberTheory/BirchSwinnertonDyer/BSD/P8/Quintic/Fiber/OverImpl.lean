module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.LocalVolume.LocalVolume
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler

/-!
# Over interface

Record the data in the external arithmetic conventions.
The comparison with external periods and regulators always uses
the places supplied as part of the arithmetic data; accordingly,
we use that the main computation works for **all** places.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common P6.Three89 BSDSpec.Abelian

variable [NumberField H] (E : AV ℚ) (h : ℝ)

private theorem specOver (hc : ∀ [Places H], Ceiling E h) :
    BSDSpec.Quintic.Over H E.spec E.period h := by
  let A := cabin E
  refine {
    av := A.spec_isAV
    stable := letI := Places.canonical H; hc.stable
    rank := letI := Places.canonical H; hc.rank
    tors := letI := Places.canonical H; hc.tors
    sha := fun C =>
      letI := C.places
      (Nat.card_congr (shaEquiv A.toGS C)).trans hc.sha_eq
    period := fun X =>
      letI := X.C.places
      (LocalVolume.period_eq A _ X.C X.Y).trans hc.period
    regulator := fun X =>
      letI := X.C.places
      (HeightData.regulator_eq X.C A X.dual X.Z).trans hc.regulator
    dual_tors := fun X =>
      letI := X.C.places
      (dual_tors A X.dual).trans hc.dual_tors
    tamagawa := fun X w =>
      letI := X.C.places
      (congrFun (LocalVolume.tamagawa_eq A _ X.C X.Y) w).trans (hc.tamagawa w)
    leading := ?_ }
  let := Places.canonical H
  intro D hD
  rw [(isEuler_iff A D).mp hD]
  exact hasLeading_ofCovariant _ hc.leading

public theorem quinticOverImpl :
    BSDSpec.Quintic.Over H F1.spec F1.period (F1.pairing R R) :=
  specOver F1 _ (fun {_} => ceiling)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
