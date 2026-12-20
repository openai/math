module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Ghost
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import OAI.LinearAlgebra.DeterminantDerivative

/-! # Matrix traces and ghost coordinates -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PolyFrac
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- det(1-XA) -/
def det (A : Matrix ι ι R) : PolyFrac R :=
  ofPoly A.charpolyRev (by simp)

lemma eval_det (A : Matrix ι ι R) (t : R) :
    A.charpolyRev.eval t = (1 - t • A).det := by
  change Polynomial.evalRingHom t A.charpolyRev = _
  rw [Matrix.charpolyRev, RingHom.map_det,map_sub,map_one]
  congr 2
  ext
  simp
  exact mul_comm ..

lemma ghost_det (A : Matrix ι ι R) {n : ℕ} (hn : 0 < n) :
    (det A).ghost n = -(A^n).trace := by
  have h : (det A).logDer =
      -PowerSeries.mk (fun m => (A^(m+1)).trace) := by
    apply (det A).series_unit.mul_right_cancel
    rw [logDer_mul_series, det, series_ofPoly, OAI.LinearAlgebra.DeterminantDerivative.derivative_charpolyRev]
    ring
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n => rw [ghost_succ,h,map_neg,PowerSeries.coeff_mk]

end OAI.AlgebraicGeometry.FunctionFieldBSD.PolyFrac
