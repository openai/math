module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Reading the determinant and inverse

For use in lifts and renderers. Works both for real and complex.
To use with `zread`, provide the lemma (e.g. `zread [@Reads.det]`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

set_option autoImplicit false

public section

open Ultra

variable {A R : Type} [Reps A R] {n : Type} [Fintype n] [DecidableEq n]
  {M : Matrix n n A} {N : Hy (Matrix n n R)}

theorem finsetProd {ι : Type} [CommMonoid A] [CommMonoid R] [RepsMul A R] [RepsOne A R]
    {a : ι → A} {b : Hy (ι → R)} {s : Finset ι} (h : ∀ i ∈ s, Reads (a i) (b i)) :
    Reads (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact .one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

section
variable [CommRing A] [CommRing R] [RepsGroup A R] [RepsMul A R] [RepsOne A R]

theorem det (h : Reads M N) : Reads M.det N.det := by
  simp only [Matrix.det_apply']
  exact .sum fun σ _ => (Reads.intCast _).mul (.finsetProd fun i _ => h (σ i) i)

theorem adjugate (h : Reads M N) : Reads M.adjugate N.adjugate := by
  intro i j
  simp only [Matrix.adjugate_apply]
  apply det
  intro k l
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs
  · exact .one
  · exact .zero
  · exact h k l

end

theorem inv_mat [Field A] [Field R] [RepsGroup A R] [RepsMul A R] [RepsOne A R] [RepsInv A R]
    (h : Reads M N) (hne : M.det ≠ 0) :
    Reads (M⁻¹) (N⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (h.det.inv hne).smul h.adjugate

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
