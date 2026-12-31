module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb

/-!
# The integer slice norms on smooth fields

For finite-dimensional fields, `H` (the cube `hNorm`) and `Y`
(the two-component state level) have the properties of norms.
`H` is equivalent to `Torus.hnorm` with its Fourier description;
`H 2` controls pointwise values (`eval_le_H`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Torus

section
namespace Slab

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem H_nonneg (n : ℕ) (u : Sp E) : 0 ≤ H n u := hNorm_nonneg ..

theorem H_mono {m n : ℕ} (h : m ≤ n) (u : Sp E) : H m u ≤ H n u := hNorm_of_le _ _ h

theorem Sp.has (u : Sp E) (s : ℝ) : Torus.Has s u :=
  has_of_smooth s u.periodic u.smooth

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem Sp.memH (u : Sp E) (n : ℕ) : MemH n u (cube 3) :=
  ((u.has n).hOn (isBounded_cube _)).mem

@[simp] theorem H_zero (n : ℕ) : H n (0 : Sp E) = 0 := hNorm_zero

@[simp] theorem H_smul (n : ℕ) (c : ℝ) (u : Sp E) : H n (c • u) = |c| * H n u :=
  (u.memH n).norm_smul _

@[simp] theorem H_neg (n : ℕ) (u : Sp E) : H n (-u) = H n u :=
  (u.memH n).norm_neg

theorem H_add_le (n : ℕ) (u v : Sp E) : H n (u + v) ≤ H n u + H n v :=
  (u.memH n).norm_add_le (v.memH n)

theorem H_sub_le (n : ℕ) (u v : Sp E) : H n (u - v) ≤ H n u + H n v :=
  (u.memH n).norm_sub_le (v.memH n)

theorem H_sum_le {α : Type*} (n : ℕ) (s : Finset α) (u : α → Sp E) :
    H n (∑ i ∈ s, u i) ≤ ∑ i ∈ s, H n (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (H_add_le _ _ _).trans (add_le_add le_rfl ih)

theorem H_compL (n : ℕ) (L : E →L[ℝ] F) (u : Sp E) :
    H n (SM.compL L u) ≤ ‖L‖ * H n u :=
  (u.memH n).norm_clm L

theorem H_deriv (n : ℕ) (i : Fin 3) (u : Sp E) :
    H n (SM.deriv i u) ≤ H (n+1) u :=
  (u.memH _).norm_pd_le (fun _ _ => (u.smooth.of_le (by simp)).contDiffAt) i

theorem H_derivs (n : ℕ) (w : List (Fin 3)) (u : Sp E) :
    H n (SM.derivs w u) ≤ H (n+w.length) u := by
  induction w generalizing n with
  | nil => exact le_rfl
  | cons i w ih =>
    rw [List.length_cons, ← add_assoc, add_right_comm _ _ 1]
    exact (H_deriv n i (SM.derivs w u)).trans (ih _)

theorem hnorm_le_H (n : ℕ) :
    ∃ C : ℝ, ∀ u : Sp E, Torus.hnorm n u ≤ C * H n u :=
  ⟨_, fun u => (u.has _).hnorm_le⟩

theorem H_le_hnorm (n : ℕ) :
    ∃ C : ℝ, ∀ u : Sp E, H n u ≤ C * Torus.hnorm n u :=
  ⟨_, fun u => (u.has _).bd.hNorm_le (cube_subset_ball _)⟩

@[simp] theorem H_eq_zero {n : ℕ} {u : Sp E} : H n u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ H_zero _⟩
  obtain ⟨_, hC⟩ := hnorm_le_H (E := E) n
  have e := hC u
  rw [h, mul_zero] at e
  exact SM.val_injective (Torus.Bd.eq_zero ⟨u.has _, e⟩)

theorem eval_le_H :
    ∃ C : ℝ, ∀ (u : Sp E) (x), ‖u x‖ ≤ C * H 2 u := by
  obtain ⟨C, hC⟩ := hnorm_le_H (E := E) 2
  refine ⟨embedCost 3 0 (2 : ℕ) * C, fun u x => ?_⟩
  rw [mul_assoc]
  exact Torus.Bd.eval ⟨u.has _, hC u⟩ (by norm_num) x

end Slab
end

namespace Fourth.Ultra

open Slab

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Y_nonneg (n : ℕ) (p : Data E) : 0 ≤ Y n p :=
  add_nonneg (H_nonneg ..) (H_nonneg ..)

theorem H_fst_le (n : ℕ) (p : Data E) : H n p.1 ≤ Y n p :=
  le_add_of_nonneg_right (H_nonneg ..)

theorem H_snd_le (n : ℕ) (p : Data E) : H (n-1) p.2 ≤ Y n p :=
  le_add_of_nonneg_left (H_nonneg ..)

theorem Y_mono {m n : ℕ} (h : m ≤ n) (p : Data E) : Y m p ≤ Y n p :=
  add_le_add (H_mono h _) (H_mono (Nat.sub_le_sub_right h _) _)

variable [FiniteDimensional ℝ E]

@[simp] theorem Y_zero (n : ℕ) : Y n (0 : Data E) = 0 := by simp [Y]

@[simp] theorem Y_smul (n : ℕ) (c : ℝ) (p : Data E) : Y n (c • p) = |c| * Y n p := by
  simp [Y, mul_add]

@[simp] theorem Y_neg (n : ℕ) (p : Data E) : Y n (-p) = Y n p := by simp [Y]

theorem Y_add_le (n : ℕ) (p q : Data E) : Y n (p + q) ≤ Y n p + Y n q := by
  unfold Y
  rw [add_add_add_comm]
  exact add_le_add (H_add_le ..) (H_add_le ..)

theorem Y_sub_le (n : ℕ) (p q : Data E) : Y n (p - q) ≤ Y n p + Y n q := by
  rw [sub_eq_add_neg, ← Y_neg _ q]
  exact Y_add_le ..

theorem Y_sum_le {α : Type*} (n : ℕ) (s : Finset α) (p : α → Data E) :
    Y n (∑ i ∈ s, p i) ≤ ∑ i ∈ s, Y n (p i) := by
  unfold Y
  rw [Prod.fst_sum, Prod.snd_sum, Finset.sum_add_distrib]
  exact add_le_add (H_sum_le ..) (H_sum_le ..)

@[simp] theorem Y_eq_zero {n : ℕ} {p : Data E} : Y n p = 0 ↔ p = 0 := by
  simp [Y, add_eq_zero_iff_of_nonneg (H_nonneg ..) (H_nonneg ..), Prod.ext_iff]

end Fourth.Ultra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
