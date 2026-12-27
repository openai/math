module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Parcel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.RdAux.Checks


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
open BSD.Common CategoryTheory BSD.Plate BSDSpec.RegImage



namespace Layout

open RdAux

variable {D : Dia (QP ℚ)} (L : Layout D) (n t : ℤ)

lemma checks :
    Reader.GaloisCheck (L.basis n t) t ∧
    Reader.RealCheck (L.basis n t) t ∧
    Reader.FiltrationCheck (L.basis n t) t ∧
    ((D.cordNQ n).twist t).Honest := by
  exact ⟨RdAux.galois L n t, RdAux.real L n t, RdAux.filtration L n t,
     RdAux.honest n t⟩

/-- Calibration from Cord to certificate. -/
@[expose, instance_reducible]
def reads : Reads models inc L.diagram n t (packet ((D.cordNQ n).twist t)) where
  toBasis := L.basis n t
  galois := (L.checks n t).1
  real := (L.checks n t).2.1
  filtration := (L.checks n t).2.2.1
  one := (L.checks n t).2.2.2.one
  mul := (L.checks n t).2.2.2.mul
  continuous := (L.checks n t).2.2.2.cont
  compatible := ⟨qbarConj,qbarComplex_qbarConj,(L.checks n t).2.2.2.real.gal⟩

end Layout
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
