module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.InflateBij
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Hom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Accessor

/-!
# The Galois action in a realization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

namespace Dia

variable (D : Dia (QP R)) (b : R →+* Qbar)

theorem inflate_realize_ρ (g x) :
    (D.pt (arch b)).inflate ℚ_[2] ((D.realize b).ρ g x) =
      D.gact b ℚ_[2] g ((D.pt (arch b)).inflate ℚ_[2] x) := by
  exact (D.loom_realize b).weave.gal g x

theorem inflateN_realizeN_ρ (i g x) :
    (D.pt (arch b)).inflateN ℚ_[2] i ((D.realizeN b i).ρ g x) =
      (D.gact b ℚ_[2] g).slice i ((D.pt (arch b)).inflateN ℚ_[2] i x) := by
  apply Subtype.ext
  change _ = D.gact b ℚ_[2] g ((D.pt (arch b)).inflateN ℚ_[2] i x)
  rw [coe_inflateN, coe_inflateN]
  erw [((D.graded_realize b).hom_in i).gal_all]
  exact D.inflate_realize_ρ ..

end Dia

namespace QP

variable (X : QP R) (b : R →+* Qbar)

theorem inflate_realize_ρ (g x) :
    inflate (X.pt (arch b)) ℚ_[2] ((X.realize b).ρ g x) =
      X.gact b ℚ_[2] g (inflate (X.pt (arch b)) ℚ_[2] x) :=
  (Dia.of X).inflate_realize_ρ b g x

theorem inflateN_realizeN_ρ (i g x) :
    inflateN (X.pt (arch b)) ℚ_[2] i ((X.realizeN b i).ρ g x) =
      (X.gact b ℚ_[2] g).slice i (inflateN (X.pt (arch b)) ℚ_[2] i x) :=
  (Dia.of X).inflateN_realizeN_ρ b i g x

end QP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
