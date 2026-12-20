module

public import OAI.NumberTheory.BSD.C05.Var.Call.Canvas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Lane formulas -/

/-!
## Determinant step formula for variation

* `factor_deriv`: linear term is pairing with the lane slope.
* `factor_mixed_lim`: mixed difference with a probe step.
-/

noncomputable section

open Filter
open scoped Matrix Topology

namespace OAI.NumberTheory.BSD.C05.Variation

open Paints

variable {P : Paint}

section
variable {ι : Type} [DecidableEq ι] [Fintype ι]

lemma det_step_deriv (M : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • M).det) M.trace 0 := by
  rw [funext (fun t => Matrix.det_one_add_smul t M)]
  generalize (Polynomial.divX (_ : Polynomial ℝ)).divX = p
  have h := (((hasDerivAt_id' (0 : ℝ)).const_mul M.trace).const_add 1).add
    ((p.hasDerivAt 0).mul ((hasDerivAt_id' (0 : ℝ)).pow 2))
  simpa using! h

lemma det_step_outer {A : Matrix ι ι ℝ} (h : A.det ≠ 0) (t : ℝ) (y : ι → ℝ)
    (G : Matrix ι ι ℝ) :
    (A + t • (Herm.outer y).mat * G).det =
      A.det * (1 + t * ((Herm.outer y).mat * G * A⁻¹).trace) := by
  let u := Matrix.replicateCol Unit y
  let v := t • Matrix.replicateRow Unit y * G
  have he : u * v = t • (Herm.outer y).mat * G := by
    unfold v
    rw [← Matrix.mul_assoc, Matrix.mul_smul]
    congr 2
    ext
    simp [u, Matrix.mul_apply, Herm.mat_outer]
    rfl
  have ht (M : Matrix Unit Unit ℝ) : M.det = M.trace := by simp [Matrix.det_unique, Matrix.trace]
  rw [← he, Matrix.det_add_mul u v (isUnit_iff_ne_zero.mpr h), ht, Matrix.trace_add,
    Matrix.trace_mul_cycle, he]
  simp

end

public lemma factor_deriv (g X : P.Swatch) :
    HasDerivAt (fun t : ℝ => factor g (t • X)) (X ⬝ₘ g) 0 := by
  classical
  simpa [factor, Paint.dot] using
    HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => det_step_deriv ((X i).mat * (g i).mat))

public lemma factor_lip (g : P.Swatch) : LocallyLipschitz (factor g) := by
  classical
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  have hc (i : P.I) (j k) : ContDiff ℝ 1 (fun X : P.Swatch => (X i).mat j k) :=
    let a : P.Swatch →ₗ[ℝ] ℝ := {
      toFun := fun X => (X i).mat j k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    a.toContinuousLinearMap.contDiff
  unfold factor
  simp only [Matrix.det_apply', Matrix.add_apply, Matrix.mul_apply]
  fun_prop

section
variable (g D : P.Swatch) {i : P.I}

lemma factor_step [∀ i, DecidableEq (P.axis i)] (y : P.axis i → ℝ) (t : ℝ)
    (h : (1 + (D i).mat * (g i).mat).det ≠ 0) :
    factor g (D + t • P.probe i y) = factor g D *
      (1 + t * ((Herm.outer y).mat * (g i).mat * (1 + (D i).mat * (g i).mat)⁻¹).trace) := by
  classical
  rw [factor_eq, factor_eq,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    mul_assoc]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  · rw [Pi.add_apply, Pi.smul_apply, Paint.probe_self, Herm.mat_add, Herm.mat_smul, add_mul,
      ← add_assoc]
    exact det_step_outer h t y _

/-- Along a probe the determinant factor is affine. -/
public lemma factor_probe (y : P.axis i → ℝ) (t : ℝ) :
    factor g (t • P.probe i y) = 1 + t * (P.probe i y ⬝ₘ g) := by
  classical
  simpa [factor_zero, Paint.probe, Paint.ink_dot] using factor_step g 0 y t (by simp)

lemma factor_step_eq [∀ i, DecidableEq (P.axis i)] {A} {p : Param P i} {s : ℝ}
    (hA : A = 1 + s • ((D i).mat * (g i).mat)) (h : A.det ≠ 0) (hs : s ≠ 0) (hp : p.2 ≠ 0) :
    (p.2 * (factor g (s • (D + jump p)) - factor g (s • D)) / s -
      P.probe i p.1 ⬝ₘ g) / s =
      (factor g (s • D) - 1) / s * (P.probe i p.1 ⬝ₘ g) -
      factor g (s • D) *
        ((Herm.outer p.1).mat * (g i).mat * ((D i).mat * (g i).mat * A⁻¹)).trace := by
  have hi := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr h)
  conv_lhs at hi => lhs; rw [hA]
  rw [add_mul, one_mul, ← eq_sub_iff_add_eq, smul_mul_assoc] at hi
  have ha : 1 + ((s • D) i).mat * (g i).mat = A := by simp [hA]
  rw [jump, smul_add, smul_smul, factor_step g (s • D) _ _ (ha.symm ▸ h), ha]
  conv_lhs => rw [hi]
  rw [mul_sub (α := Matrix _ _ ℝ), mul_one, Matrix.trace_sub, mul_smul_comm,
    Matrix.trace_smul, smul_eq_mul,
    Paint.probe, Paint.ink_dot]
  field_simp
  ring

public lemma factor_mixed_lim {ι : Type*} {l : Filter ι}
    {s : ι → ℝ} (hs : Tendsto s l (𝓝[≠] 0))
    {p : ι → Param P i} {q : Param P i} (hp : Tendsto p l (𝓝 q)) (hq : q.2 ≠ 0) :
    Tendsto (fun t =>
      ((p t).2 * (factor g (s t • (D + jump (p t))) - factor g (s t • D)) / s t -
        P.probe i (p t).1 ⬝ₘ g) / s t)
      l (𝓝 ((D ⬝ₘ g) * (P.probe i q.1 ⬝ₘ g) -
        ((Herm.outer q.1).mat * (g i).mat * ((D i).mat * (g i).mat)).trace)) := by
  classical
  let A t := 1 + s t • ((D i).mat * (g i).mat)
  have hz := hs.mono_right nhdsWithin_le_nhds
  have hA : Tendsto A l (𝓝 1) := by
    simpa using ((hz.smul_const ((D i).mat * (g i).mat)).const_add 1)
  have hd := (continuous_id.matrix_det.tendsto _).comp hA
  have hi : Tendsto (fun t => (A t)⁻¹) l (𝓝 1) := by
    rw [← inv_one (G := Matrix _ _ ℝ)]
    refine (continuousAt_matrix_inv _ ?_).tendsto.comp hA
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv, Matrix.det_one]
    exact continuousAt_inv₀ one_ne_zero

  have hf : Tendsto (fun t => factor g (s t • D)) l (𝓝 1) := by
    simpa [factor_zero] using! (factor_deriv g D).continuousAt.tendsto.comp hz
  have hu :=
    ((((Herm.continuous_mat.comp Herm.continuous_outer).tendsto _).comp hp.fst_nhds).mul_const
      (g i).mat)
  have hx := (continuous_id.matrix_trace.tendsto _).comp
    (hu.mul (hi.const_mul ((D i).mat * (g i).mat)))
  have hy : Tendsto (fun t => P.probe i (p t).1 ⬝ₘ g) l (𝓝 (P.probe i q.1 ⬝ₘ g)) := by
    simp only [Paint.probe, Paint.ink_dot]
    exact (continuous_id.matrix_trace.tendsto _).comp hu
  have hl := (((factor_deriv g D).tendsto_slope.comp hs).mul hy).sub (hf.mul hx)
  simp only [Function.comp_def, id_eq, slope_fun_def_field, zero_smul, factor_zero,
    sub_zero, mul_one, one_mul] at hl
  apply hl.congr'
  filter_upwards [hs.eventually self_mem_nhdsWithin, hp.snd_nhds.eventually_ne hq,
    hd.eventually_ne (show _ ≠ 0 by simp)] with t h₁ h₂ h₃
  exact (factor_step_eq g D (A := A t) rfl h₃ h₁ h₂).symm

end
end OAI.NumberTheory.BSD.C05.Variation
end

/-!
## Grading presentations by lane

A lane grading of a presentation adds up in mass and degree, and
gives upper bounds on degree.
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
open Filter hiding map_inf map_sup map_bot
open scoped Matrix Topology

namespace OAI.NumberTheory.BSD.C05.Variation

open Paints

variable {P : Paint}

namespace Canvas

variable (C : Canvas P)

public lemma r_lim {X} (hX : 0 ≤ X) (U) :
    Tendsto (fun t : ℝ => (C.r (t • X) U - C.r 0 U) / t) (𝓝[>] 0) (𝓝 (X ⬝ₘ C.d U)) := by
  simpa [slope_fun_def_field] using hasDerivWithinAt_iff_tendsto_slope.mp (C.deriv hX U)

lemma smul_probe (i) (y : P.axis i → ℝ) {t} (h : 0 < t) :
    t • P.probe i y = P.probe i (Real.sqrt t • y) := by
  rw [Paint.probe_smul, Real.sq_sqrt h.le]

lemma probe_dom (i) (y : P.axis i → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t • P.probe i y ∈ C.dom := by
  have he : Tendsto (fun t : ℝ => t • P.probe i y) (𝓝[>] 0) (𝓝[Set.Ici 0] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← zero_smul ℝ (P.probe i y)]
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).smul_const _
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [smul_probe i y ht]
      exact P.probe_nonneg _ _
  exact he C.dom_nhds

public lemma d_piece (s : Finset C.Lane) :
    C.d (C.piece s) = ∑ i ∈ s, C.w i • C.g i := by
  refine P.eq_of_probe fun j y => tendsto_nhds_unique_of_eventuallyEq
    (C.r_lim (P.probe_nonneg j y) _) tendsto_const_nhds ?_
  filter_upwards [C.probe_dom j y, self_mem_nhdsWithin] with t ht (ht' : 0 < t)
  rw [C.r_piece ht, C.r_piece C.zero_mem, ← Finset.sum_sub_distrib, Finset.sum_div,
    Paint.dot_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [factor_probe, factor_zero, Paint.dot_smul_right, div_eq_iff ht'.ne']
  ring

public lemma d_top : C.d ⊤ = ∑ i, C.w i • C.g i := by
  simpa [piece_univ] using C.d_piece Finset.univ

public lemma d_bot : C.d ⊥ = 0 := by simpa [piece_empty] using C.d_piece ∅

public lemma d_split (U V) :
    C.d (U ⊓ V) + C.d (U ⊔ V) = C.d U + C.d V := by
  refine P.eq_of_probe fun i y => ?_
  rw [Paint.dot_add_right, Paint.dot_add_right]
  have h := C.r_lim (P.probe_nonneg i y)
  refine tendsto_nhds_unique_of_eventuallyEq ((h _).add (h _)) ((h _).add (h _)) ?_
  filter_upwards [C.probe_dom i y] with t ht
  rw [← add_div, ← add_div, sub_add_sub_comm, C.r_split ht, C.r_split C.zero_mem,
    ← sub_add_sub_comm]

public lemma d_le_lane (i) {U} (h : U ≤ C.piece {i}) :
    C.d U ≤ C.r 0 U • C.g i := by
  refine P.le_iff_probe.mpr fun j y => ?_
  rw [Paint.dot_smul_right]
  refine le_of_tendsto (C.r_lim (P.probe_nonneg j y) U) ?_
  have hf : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < factor (C.g i) (t • P.probe j y) :=
    (factor_deriv _ _).continuousAt.continuousWithinAt.tendsto.eventually_const_lt
      (by simp [factor_zero])
  filter_upwards [C.probe_dom j y, hf, self_mem_nhdsWithin] with t ht hpos (ht' : 0 < t)
  have he := C.fraction i h j (Real.sqrt t • y) C.zero_mem ht
    (by rw [zero_add, smul_probe j y ht'])
  rw [factor_zero, div_one, div_le_iff₀ hpos, factor_probe] at he
  rw [div_le_iff₀ ht']
  linarith only [he]

/-- Grade any presentation by lane. Simultaneous for all abelian-group
valuations (with zero bottom). -/
lemma exists_grade_aux (s : Finset C.Lane) (U) (h : U ≤ C.piece s) :
    ∃ v : C.Lane → C.Cut, (∀ i, v i ≤ C.piece {i}) ∧
      ∀ {G : Type} [AddCommGroup G] (f : C.Cut → G), f ⊥ = 0 →
        (∀ a b, f (a ⊓ b) + f (a ⊔ b) = f a + f b) →
        f U = ∑ i ∈ s, f (v i) := by
  classical
  induction s using Finset.induction generalizing U with
  | empty =>
    rw [Finset.coe_empty, piece_empty, le_bot_iff] at h
    exact ⟨fun _ => ⊥, fun _ => bot_le, fun f h₀ _ => by rw [h, h₀, Finset.sum_empty]⟩
  | @insert i s hi ih =>
    let a := C.piece {i}
    let b := C.piece s
    obtain ⟨v,hv,he⟩ := ih (U ⊓ b) inf_le_right
    refine ⟨Function.update v i (a ⊓ (U ⊔ b)), ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · rw [hj, Function.update_self]
        exact inf_le_left
      · rw [Function.update_of_ne hj]
        exact hv j

    · intro G _ f h₀ hf
      rw [Finset.sum_insert hi, Function.update_self]
      have hd : a ⊓ b = ⊥ := by
        have hz : ({i} : Set C.Lane) ⊓ ↑s = ⊥ := by
          ext; simp; rintro rfl; exact hi
        unfold a b
        rw [← map_inf, hz, map_bot]
      have hj : a ⊔ (U ⊔ b) = a ⊔ b := by
        have hu : U ≤ a ⊔ b := by unfold a b; rw [Finset.coe_insert] at h; rw [← map_sup]; exact h
        rw [sup_left_comm, sup_eq_right.mpr hu]
      have hab := hf a b
      rw [hd, h₀, zero_add] at hab
      have hi' := hf a (U ⊔ b)
      rw [hj, hab, add_left_comm, add_right_inj] at hi'
      calc
        _ = f (a ⊓ (U ⊔ b)) + f (U ⊓ b) := by
          apply add_right_cancel (b := f b)
          rw [← hf, ← hi']
          ac_rfl
        _ = _ := by
          rw [he f h₀ hf, add_right_inj]
          refine Finset.sum_congr rfl fun j hmem => ?_
          rw [Function.update_of_ne (show j ≠ i from by rintro rfl; exact hi hmem)]

public lemma exists_grade (U) :
    ∃ v : C.Lane → C.Cut, (∀ i, v i ≤ C.piece {i}) ∧
      (∀ {X}, X ∈ C.dom → C.r X U = ∑ i, C.r X (v i)) ∧
      C.d U = ∑ i, C.d (v i) := by
  obtain ⟨v,hv,he⟩ := C.exists_grade_aux Finset.univ U (by simp [piece_univ])
  exact ⟨v, hv, fun h => he _ (C.r_bot h) (C.r_split h), he _ C.d_bot C.d_split⟩

public lemma d_le (U) :
    ∃ b : C.Lane → ℝ, (∀ i, 0 ≤ b i) ∧ (∀ i, b i ≤ C.w i) ∧
      ∑ i, b i = len (C.cut U) ∧ C.d U ≤ ∑ i, b i • C.g i := by
  obtain ⟨v,hv,hr,hd⟩ := C.exists_grade U
  refine ⟨fun i => C.r 0 (v i), fun i => C.r_nonneg C.zero_mem _, fun i => ?_,
    by rw [len_cut, hr C.zero_mem], ?_⟩
  · simpa [C.r_lane C.zero_mem, factor_zero] using C.r_mono C.zero_mem (hv i)
  rw [hd]
  exact Finset.sum_le_sum fun i _ => C.d_le_lane i (hv i)

end Canvas
end OAI.NumberTheory.BSD.C05.Variation
