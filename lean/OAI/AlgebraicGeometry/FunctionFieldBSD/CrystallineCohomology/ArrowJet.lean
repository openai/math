module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Shell
/-!
# Constant extension of an arrow to dual numbers
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]
  {X Y : Base p} {s : X.R →+* T} {t : Y.R →+* T}

namespace Arrow

def thick (f : Arrow X Y s t) : Arrow X Y (thickOver s) (thickOver t) :=
  f.bc (algebraMap T T[ε]) rfl rfl

lemma red_thick (f : Arrow X Y s t) :
    f.thick.bc _ (red_thickOver s) (red_thickOver t) = f := rfl

lemma scale_thick (f : Arrow X Y s t) (c : T) :
    f.thick.bc _ (dualScale_thickOver c s) (dualScale_thickOver c t) = f.thick := by
  rw [thick,bc_bc]
  apply f.bc_congr
  exact dualScale_thickOver c (.id T)

lemma map_thick (f : Arrow X Y s t) {s' : X.R →+* S} {t' : Y.R →+* S}
    (φ : T →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') :
    f.thick.bc _ (mapCoeff_thickOver φ hs) (mapCoeff_thickOver φ ht) =
      (f.bc φ hs ht).thick := by
  rw [thick,bc_bc,thick,bc_bc]
  apply f.bc_congr
  exact mapCoeff_thickOver φ (RingHom.comp_id φ)

end Arrow
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
