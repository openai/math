module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.HasWitness
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.WitnessProof

/-!
# Hodge classes are exactly those admitting witnesses for the regulator reader
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage

open BSD.Common BSD.Plate

theorem hasWitness_of_F {R : Type} [CommRing R] (D : Dia (QP R)) (r : R →+* ℂ)
    (p d : ℤ) (x : (D.pt r).B ℂ) (g : DG.Deg _ d x) (h : x ∈ (D.MH r).F p) :
    HasWitness D r p d x := by
  exact lift_witness D r p d x g h

theorem F_of_hasWitness {R : Type} [CommRing R] (D : Dia (QP R)) (r : R →+* ℂ)
    (p d : ℤ) (x : (D.pt r).B ℂ) (h : HasWitness D r p d x) :
    x ∈ (D.MH r).F p := by
  exact descend_witness D r p d x h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
