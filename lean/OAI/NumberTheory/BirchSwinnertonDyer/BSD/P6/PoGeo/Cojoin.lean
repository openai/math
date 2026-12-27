module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Complement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Absorption.Launch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Absorption.Shift

/-!
# Combining cohomology by products; Tate input
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Plate CategoryTheory

theorem puncture {n : ℕ} (npos : 0 < n)
    {X : QP Qbar}
    {i : QP.trivial Qbar ⟶ QP.affine Qbar (Fin n)}
    {j : X ⟶ QP.affine Qbar (Fin n)}
    (h : QP.Complement i j) :
    (Rzn.tate (-n)).Piece (X.realizeN (.id _) (2*n-1)) := by
  exact Absorption.puncture npos h

theorem tensor_piece (X Y : QP Qbar) (n m : ℤ) :
    ((X.realizeN (.id _) n).tensor (Y.realizeN (.id _) m)).Piece
      ((X.prod Y).realizeN (.id _) (n+m)) := by
  exact Absorption.tensor_piece X Y n m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
