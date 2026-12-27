module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Sea
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Fleet

/-!
# Outfit the adic realization

The core calibration for arithmetic landing.
-/

public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound
open Landing

variable (P : Probe.{u}) [P.Saturated] (p : Nat.Primes)

private opaque packaged : { o : Outfit p (sea P p) //
    ∀ X h, o.unit X h = seaSolo p (Stow.lower (Keel.solo .H X h)) () } := ⟨{
  stow := ⟨p.prop, tf_sea P p, complete_sea P p⟩
  unit X h := seaSolo p (Stow.lower (Keel.solo .H X h)) ()
  naturality f := seaSolo_natural p f () ()
}, fun _ _ => rfl⟩

/-- Equip the adic realization with core calibration. -/
def seaOutfit : Outfit p (sea P p) := (packaged P p).val

lemma seaOutfit_unit (X) (h) :
    (seaOutfit P p).unit X h = seaSolo p (Stow.lower (Keel.solo .H X h)) () :=
  (packaged P p).property X h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound
