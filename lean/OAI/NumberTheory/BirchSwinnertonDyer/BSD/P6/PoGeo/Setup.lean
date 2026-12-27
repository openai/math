module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.TopImpl

/-!
# Potency

The complement of a polynomial in affine space, top-degree cohomology
as a realization, and periods of volume forms with controlled poles.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Plate.Sing
open scoped BSD.Common.Analytic TensorProduct
namespace BSD.P6.PoGeo

public section
variable {d n : ℕ}

namespace U

variable (g : Poly (Fin d) Qbar)

/-- Rational Betti space. -/
abbrev B := (Betti ((U g).pt qbarComplex.toRingHom) ℚ).slice d

abbrev realize : Rzn (B g) :=
  (U g).realizeN (.id Qbar) d

/-- Tate-centered. -/
abbrev center (g : Poly (Fin (2*n)) Qbar) : Rzn (B g) :=
  (realize g).twist n

/-- Class of f dx, with dx coordinate volume. -/
noncomputable def top :
    Reg g →ₛₗ[qbarComplex.toRingHom] ℂ ⊗[ℚ] B g := by
  exact Impl.top g

lemma top_mem (f) : top g f ∈ (realize g).D := by
  exact Impl.top_mem g f

lemma top_diff (i f) : top g (diff g i f) = 0 := by
  exact Impl.top_diff g i f

lemma top_surj : ∀ x ∈ (realize g).D, ∃ f, top g f = x := by
  exact Impl.top_surj g

end U

structure BaseLeaf.Potent (b : BaseLeaf d Qbar) : Prop where
  rank : 3 ≤ Module.finrank ℚ (U.B b.g)
  vanish : U.top b.g (U.inv b.g) = 0
  surj : ∀ x ∈ (U.realize b.g).D, ∃ P : MvPolynomial (Fin d) Qbar,
    P.totalDegree ≤ branchDegree d ∧ U.top b.g (U.eval b.g P * U.inv b.g ^ 3) = x

end
end BSD.P6.PoGeo

end OAI.NumberTheory.BirchSwinnertonDyer
