module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Commuting directional derivatives on a zone
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {z : Zone} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (X Y : Jet z (V 4)) (f : Jet z E)

theorem D_zero_left : D 0 f = 0 :=
  ext fun x => map_zero (f.jac x)

theorem D_add_left : D (X + Y) f = D X f + D Y f :=
  ext fun x => map_add (f.jac x) (X x) (Y x)

theorem D_neg_left : D (-X) f = -D X f :=
  ext fun x => map_neg (f.jac x) (X x)

theorem D_sub_left : D (X - Y) f = D X f - D Y f :=
  ext fun x => map_sub (f.jac x) (X x) (Y x)

theorem D_smul_left (a : Jet z ℝ) : D (a • X) f = a • D X f :=
  ext fun x => map_smul (f.jac x) (a x) (X x)

theorem D_real_smul_left (a : ℝ) : D (a • X) f = a • D X f :=
  ext fun x => map_smul (f.jac x) a (X x)

theorem D_run [UIdx] (x : z.Loc) : D X f x = f.jac x (X x) := rfl

theorem D_sum_left {α : Type*} (s : Finset α) (X : α → Jet z (V 4)) :
    D (∑ i ∈ s, X i) f = ∑ i ∈ s, D (X i) f :=
  ext fun x => by rw [D_run, run_sum, run_sum, map_sum]; rfl

theorem D_eq_sum_P : D X f = ∑ i, (X.get i) • P i f := by
  apply ext; intro j x
  simp only [D_run, run_sum, run_smul, run_get, P, run_const]
  simp_rw [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
    Finset.univ_sum_single]

theorem jac_symm [UIdx] (x : z.Loc) (u v : V 4) :
    f.jac.jac x u v = f.jac.jac x v u := by
  rw [f.represents.jac.eq_jac]
  apply ((f.cd x).isSymmSndFDerivAt ?_).eq
  simp

theorem D_comm : D X (D Y f) - D Y (D X f) = D (D X Y - D Y X) f := by
  change D X (f.jac.ap Y) - D Y (f.jac.ap X) = _
  rw [D_ap, D_ap]
  apply ext; intro i x
  simp only [run_sub, run_add, run_ap, D_run]
  rw [jac_symm, add_sub_add_left_eq_sub, map_sub]

theorem P_comm (i j : Fin 4) : P i (P j f) = P j (P i f) := by
  rw [← sub_eq_zero]
  unfold P
  rw [D_comm, D_const, D_const, sub_zero, D_zero_left]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet
