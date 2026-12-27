module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Absorption.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Cojoin

/-!
# Absorption by one principal open
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
open BSD.Plate

/-- Any eligible realization is a subquotient of a twist of top cohomology
of a principal open in affine space (over Qbar, arbitrarily large even dimension). -/
theorem piece_principal {V : Type} [AddCommGroup V] [Module ℚ V]
    {A : Rzn V} (h : A.Eligible) (b : ℕ) :
    ∃ n : ℕ, b ≤ n ∧ ∃ (σ : Poly (Fin (2*n)) Qbar) (t : ℤ),
      A.Piece (((U σ).realizeN (.id _) ((2*n : ℕ) : ℤ)).twist t) := by
  exact Absorption.principal_of_tensor tensor_piece h b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
