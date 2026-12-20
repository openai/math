module
public import OAI.NumberTheory.BSD.C05.Var.Border.Spot
public import OAI.NumberTheory.BSD.C04.Herm.Norm
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Calculus for shifted widths -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open Matrix Filter
open scoped Topology

namespace Resolvent

open Classical

variable {κ : Type} [Fintype κ]
variable (D : Herm κ ℝ)

theorem continuous_M : Continuous (M D) := by unfold M; fun_prop

theorem continuous_j : Continuous (j D) := (continuous_M D).matrix_det

theorem continuousAt_invM :
    ContinuousAt (fun X => (M D X)⁻¹) 0 := by
  apply ContinuousAt.comp (continuousAt_matrix_inv _ _) (continuous_M D).continuousAt
  rw [M_zero, det_one, show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ one_ne_zero

private theorem compose₂ {A B C T : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace T] (k : A → B → C)
    (hk : Continuous (fun x : A × B => k x.1 x.2)) {x : T} {f : T → A} {g : T → B}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun t => k (f t) (g t)) x := hk.continuousAt.comp (hf.prodMk hg)

private theorem continuousAt_push {ι T : Type} [TopologicalSpace T] {x : T}
    {f : T → Herm κ ℝ} {g : T → Matrix ι κ ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun t => (f t).push (g t)) x :=
  compose₂ Herm.push (Herm.continuous_push continuous_fst continuous_snd) hf hg

theorem continuousAt_P : ContinuousAt (P D) 0 :=
  continuousAt_push (show Continuous (numerator D) by unfold numerator; fun_prop).continuousAt
    (continuousAt_invM D)

theorem line_P (X : Herm κ ℝ) :
    ∃ f : ℝ → Herm κ ℝ, ContinuousAt f 0 ∧ f 0 = X ∧ ∀ t : ℝ, P D (t • X) = t • f t := by
  refine ⟨fun t => (X + t • D.push X.mat).push (M D (t • X))⁻¹, ?_, ?_, ?_⟩
  · apply continuousAt_push (by fun_prop)
    have h : ContinuousAt (fun Y => (M D Y)⁻¹) ((0 : ℝ) • X) := by
      rw [zero_smul]
      exact continuousAt_invM _
    exact h.comp (f := fun t : ℝ => t • X) (by fun_prop)
  · exact Herm.mat_injective (by simp [M_zero])
  · intro t
    apply Herm.mat_injective
    simp [P, numerator, Matrix.mul_add, Matrix.add_mul, smul_add]

end Resolvent

namespace Border

open Resolvent

variable {ι κ : Bool → Type} [∀ b, Fintype (κ b)]
variable (B : Border ι κ)

theorem continuousAt_shade : ContinuousAt B.shade 0 := by
  rw [continuousAt_pi]
  intro i
  unfold shade Cell.shade
  apply continuousAt_const.sub
  apply continuousAt_push _ continuousAt_const
  have h : ContinuousAt (P (B i).D) ((0 : DWidth κ) i) := continuousAt_P _
  exact h.comp (f := fun x : DWidth κ => x i) (continuous_apply i).continuousAt

variable [∀ b, Fintype (ι b)]

theorem deriv_shade (X : DWidth κ) :
    HasDerivAt (fun t : ℝ => B.shade (t • X)) (-(B.C.push X)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_pi_nhds]
  intro i
  obtain ⟨f,hf,h0,h⟩ := line_P (B i).D (X i)
  have c : ContinuousAt (fun t => -((f t).push (B i).C)) 0 :=
    (continuousAt_push hf continuousAt_const).neg
  have q : Tendsto _ (𝓝[≠] (0 : ℝ)) _ := c.tendsto.mono_left nhdsWithin_le_nhds
  rw [h0] at q
  apply q.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_module, sub_zero, zero_smul, shade_zero,
    Pi.smul_apply, Pi.sub_apply, A_apply, shade, Cell.shade, Pi.smul_apply, h t,
    sub_sub_cancel_left]
  apply Herm.mat_injective
  simp [inv_smul_smul₀ (show t ≠ 0 from ht)]

theorem Good.shade_le {B : Border ι κ} {X} (h : B.Good X) : B.shade X ≤ B.A :=
  fun i => sub_le_self _ (push_nonneg (h i).P_nonneg _)

theorem deriv_comp_shade {u : DWidth ι → ℝ} {L : DWidth ι →L[ℝ] ℝ}
    (hu : HasFDerivWithinAt u L (Set.Iic B.A) B.A) {X : DWidth κ}
    (h : ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] 0, B.Good (t • X)) :
    HasDerivWithinAt (fun t : ℝ => u (B.shade (t • X)))
      (L (-(B.C.push X))) (Set.Ici 0) 0 := by
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin (t := {t | B.Good (t • X)}) ?_ h
  exact hu.comp_hasDerivWithinAt_of_eq 0 (B.deriv_shade X).hasDerivWithinAt
    (fun _ ht => Good.shade_le ht) (by simp)

end Border
end OAI.NumberTheory.BSD.C05
