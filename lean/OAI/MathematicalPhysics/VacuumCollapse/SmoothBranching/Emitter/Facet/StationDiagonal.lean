module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.StationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterStationOptics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.AJProduct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Diagonalization at red and assembly of limiting-station tests

For any portrait:

* six diagonalizing functionals: two normal-form rows and four
  dual contact-mode rows;
* repeller splitting in these coordinates;
* polynomial construction of mode rows at other portraits, so
  as to vary smoothly.

These are used for the dominant Jacobi product (see Ih and observables).

We assemble limiting-station tests for a long stride from their short-period
inputs (`Porch`, `Prints`), culminating in `Facet.ready`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet

set_option autoImplicit false

noncomputable section
open scoped RealArith
section

open Set Filter Function Slope
open scoped ContDiff FastInstances FastInstances.Normed

/-! ## The strictly separated spectrum -/

public section

lemma ramp_zero (κ a b : ℝ) : ramp κ a b 0 = κ * (1 - a) := rfl
lemma ramp_one (κ a b : ℝ) : ramp κ a b 1 = κ * (1 - b) := rfl
lemma ramp_two (κ a b : ℝ) : ramp κ a b 2 = κ * b := rfl
lemma ramp_three (κ a b : ℝ) : ramp κ a b 3 = κ * a := rfl

variable {P κ a b : ℝ}

lemma modes_pos (i : Fin 4) : 0 < modes P κ a b i :=
  Real.exp_pos _

lemma modes_nat_mul (n : ℕ) (i : Fin 4) :
    modes (n * P) κ a b i = modes P κ a b i ^ n := by
  rw [modes, modes, mul_assoc, Real.exp_nat_mul]

lemma spectrum_zero : spectrum P κ a b 0 = Real.exp (P * (2 * κ - 2)) := rfl

lemma spectrum_one : spectrum P κ a b 1 = Real.exp (P * κ) := rfl

lemma spectrum_modes (i : Fin 4) : spectrum P κ a b i.succ.succ = modes P κ a b i := by
  rw [spectrum, tx_succ, tx_succ]

private lemma six {p : Fin 6 → Prop} (h0 : p 0) (h1 : p 1)
    (h : ∀ i : Fin 4, p i.succ.succ) (i : Fin 6) : p i :=
  Fin.cases h0 (Fin.cases h1 h) i

lemma spectrum_pos (i : Fin 6) : 0 < spectrum P κ a b i := by
  induction i using six with
  | h0 => rw [spectrum_zero]; exact Real.exp_pos _
  | h1 => rw [spectrum_one]; exact Real.exp_pos _
  | h i => rw [spectrum_modes]; exact modes_pos _

namespace Weights
variable (h : Weights κ a b)
include h

lemma ramp_anti : StrictAnti (ramp κ a b) := by
  have v : b < 1 - b := by rarith [h.half]
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  fin_cases i
  · exact mul_lt_mul_of_pos_left (sub_lt_sub_left h.lt 1) h.κ_pos
  · exact mul_lt_mul_of_pos_left v h.κ_pos
  · exact mul_lt_mul_of_pos_left h.lt h.κ_pos

lemma ramp_pos (i : Fin 4) : 0 < ramp κ a b i :=
  lt_of_lt_of_le (mul_pos h.κ_pos h.pos) (h.ramp_anti.antitone (Fin.le_last i))

lemma ramp_lt (i : Fin 4) : ramp κ a b i < κ := by
  apply lt_of_le_of_lt (h.ramp_anti.antitone (Fin.zero_le i))
  rw [ramp_zero]
  rarith [h.κ_pos * h.pos]

variable (hp : 0 < P)
include hp

lemma modes_anti : StrictAnti (modes P κ a b) :=
  fun _ _ hij => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (h.ramp_anti hij) hp)

lemma modes_one (i : Fin 4) : 1 < modes P κ a b i :=
  Real.one_lt_exp_iff.mpr (mul_pos hp (h.ramp_pos i))

lemma modes_lt (i : Fin 4) : modes P κ a b i < Real.exp (P * κ) :=
  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (h.ramp_lt i) hp)

lemma spectrum_small : spectrum P κ a b 0 < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hp (by rarith [h.κ_lt]))

lemma spectrum_large (i : Fin 5) : 1 < spectrum P κ a b i.succ := by
  induction i using Fin.cases with
  | zero => exact Real.one_lt_exp_iff.mpr (mul_pos hp h.κ_pos)
  | succ i => rw [spectrum_modes]; exact h.modes_one hp i

lemma spectrum_le (i : Fin 6) : spectrum P κ a b i ≤ Real.exp (P * κ) := by
  induction i using six with
  | h0 => exact ((h.spectrum_small hp).trans (h.spectrum_large hp 0)).le
  | h1 => exact le_rfl
  | h i => rw [spectrum_modes]; exact (h.modes_lt hp i).le

lemma spectrum_ne_one (i : Fin 6) : spectrum P κ a b i ≠ 1 :=
  Fin.cases (h.spectrum_small hp).ne (fun j => (h.spectrum_large hp j).ne') i

lemma spectrum_injective : Injective (spectrum P κ a b) := by
  rw [spectrum, tx, Fin.cons_injective_iff, tx, Fin.cons_injective_iff]
  refine ⟨?_, ?_, (h.modes_anti hp).injective⟩
  · rintro ⟨i, hi⟩
    apply ((h.spectrum_small hp).trans (h.spectrum_large hp i)).ne'
    rw [spectrum, tx_succ]
    exact hi
  · rintro ⟨i, hi⟩
    exact (h.modes_lt hp i).ne hi

end Weights

lemma contDiff_spectrum (P κ b : ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun a => spectrum P κ a b) := by
  apply contDiff_pi.mpr
  intro i
  induction i using six with
  | h0 => exact contDiff_const
  | h1 => exact contDiff_const
  | h i =>
    simp only [spectrum_modes, modes]
    apply ContDiff.exp
    refine contDiff_const.mul ?_
    fin_cases i
    · exact contDiff_const.mul (contDiff_const.sub contDiff_id)
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const.mul contDiff_id

end

/-! ## Left coordinates -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {A : X →L[ℝ] X}

open Module

private def LeftRow (A : X →L[ℝ] X) (q : ℝ) (f : Dual ℝ X) : Prop :=
  f ≠ 0 ∧ ∀ x, f (A x) = q * f x

section
variable [FiniteDimensional ℝ X]

private lemma leftRow_of_eigen {v : X} {q : ℝ} (hv : v ≠ 0) (hq : A v = q • v) :
    ∃ f, LeftRow A q f := by
  let L := A.toLinearMap - q • (LinearMap.id : X →ₗ[ℝ] X)
  have hp : LinearMap.range L < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    rw [Ne, LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective]
    intro hn
    apply hv
    apply hn
    rw [map_zero, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    exact sub_eq_zero.mpr hq
  obtain ⟨f, hf, hg⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hp (by infer_instance)
  refine ⟨f, hf, fun x => ?_⟩
  have h : f (L x) ∈ (⊥ : Submodule ℝ ℝ) :=
    hg ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self L x)
  rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul, sub_eq_zero] at h
  exact h

private lemma rows_equiv {q : V 6} {f : Fin 6 → Dual ℝ X}
    (hd : finrank ℝ X = 6) (hq : Injective q) (h : ∀ i, LeftRow A (q i) (f i)) :
    ∃ e : X ≃L[ℝ] V 6, ∀ x i, e x i = f i x := by
  have li : LinearIndependent ℝ f := by
    apply Module.End.eigenvectors_linearIndependent' A.toLinearMap.dualMap q hq
    intro i
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨LinearMap.ext (h i).2, (h i).1⟩
  have sp := li.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin, Subspace.dual_finrank_eq, hd])
  let L : X →ₗ[ℝ] V 6 := LinearMap.pi f
  have hl : Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have he (g : Dual ℝ X) (hg : g ∈ Submodule.span ℝ (range f)) : g x = 0 := by
      induction hg using Submodule.span_induction with
      | mem g hg => obtain ⟨i, rfl⟩ := hg; exact congrFun hx i
      | zero => rfl
      | add _ _ _ _ h k => rw [LinearMap.add_apply, h, k, add_zero]
      | smul _ _ _ h => rw [LinearMap.smul_apply, h, smul_zero]
    by_contra hne
    obtain ⟨g, hg⟩ := Projective.exists_dual_ne_zero ℝ hne
    exact hg (he g (sp ▸ Submodule.mem_top))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hd, V])).mp hl
  exact ⟨(LinearEquiv.ofBijective L ⟨hl, hs⟩).toContinuousLinearEquiv, fun _ _ => rfl⟩

end

/-- Coordinates with diagonal action, normalized by the contact equations.
Only the first row normalization and vanishing of the second on contact
are kept. -/
public structure Rows (A : X →L[ℝ] X) (N : X →L[ℝ] ℝ × ℝ) (q : V 6)
    (e : X ≃L[ℝ] V 6) : Prop where
  act (x : X) (i : Fin 6) : e (A x) i = q i * e x i
  zero (x : X) : e x 0 = (N x).2
  one (x : X) : N x = 0 → e x 1 = 0

private lemma mk_rows [FiniteDimensional ℝ X] {N : X →L[ℝ] ℝ × ℝ} {q : V 6} {c : ℝ}
    (hd : finrank ℝ X = 6) (hq : Injective q)
    (hs : Surjective N)
    (h0 : ∀ x, (N (A x)).2 = q 0 * (N x).2)
    (h1 : ∀ x, (N (A x)).1 = q 1 * ((N x).1 - c * (N x).2))
    (hm : ∀ i : Fin 4, ∃ v, v ≠ 0 ∧ A v = q i.succ.succ • v) :
    ∃ e, Rows A N q e := by
  let d := (q 1 * c) / (q 0 - q 1)
  let f0 : Dual ℝ X := (LinearMap.snd ℝ ℝ ℝ).comp N.toLinearMap
  let f1 : Dual ℝ X := (LinearMap.fst ℝ ℝ ℝ).comp N.toLinearMap + d • f0
  have e0 (x) : f0 x = (N x).2 := rfl
  have e1 (x) : f1 x = (N x).1 + d * (N x).2 := rfl
  have hf0 : LeftRow A (q 0) f0 := by
    refine ⟨fun he => ?_, h0⟩
    obtain ⟨x, hx⟩ := hs (0, 1)
    simpa [he, hx] using e0 x
  have hf1 : LeftRow A (q 1) f1 := by
    constructor
    · intro he
      obtain ⟨x, hx⟩ := hs (1, 0)
      simpa [he, hx] using e1 x
    · intro x
      have eq : d * (q 0 - q 1) = q 1 * c :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr (hq.ne (by decide)))
      rw [e1, e1, h0, h1]
      rarith [eq * (N x).2]
  have he (i : Fin 4) : ∃ f, LeftRow A (q i.succ.succ) f :=
    let ⟨_, hv, hi⟩ := hm i
    leftRow_of_eigen hv hi
  choose g hg using he
  let f : Fin 6 → Dual ℝ X := Fin.cons f0 (Fin.cons f1 g)
  have hf (i) : LeftRow A (q i) (f i) := by
    induction i using six with
    | h0 => exact hf0
    | h1 => exact hf1
    | h i => simpa only [f, Fin.cons_succ] using hg i
  obtain ⟨e, he⟩ := rows_equiv hd hq hf
  refine ⟨e, fun x i => ?_, fun x => (he x 0).trans (e0 x), fun x hx => ?_⟩
  · rw [he, he]; exact (hf i).2 x
  · rw [(he x 1).trans (e1 x), hx]
    simp

public section

variable {D : Set (V 3)} {P : ℝ} {g : MatField} {z : Z} {κ a b : ℝ}

lemma Portrait.rows [Slope.API] [ContactAPI] (h : Portrait D P g z κ a b) :
    ∃ e, Rows (Dflow g 0 z P) (normal g 0 z) (spectrum P κ a b) e := by
  have hl := h.stay.lives
  have hr : normal g 0 z = (Real.exp (-P) ^ 2)⁻¹ • normal g P z := by
    calc
      _ = normal (Coord.window g P (Real.exp (-P))) 0 z := by rw [h.window]
      _ = _ := by rw [normal_window, add_zero]
  have hret (x : Z) :
      normal g 0 z (Dflow g 0 z P x) =
      (Real.exp (-P) ^ 2)⁻¹ •
        (Real.exp (P * (κ - 2)) *
          ((normal g 0 z x).1 - aff g 0 z P * (normal g 0 z x).2 / 2),
          Real.exp (P * (κ - 2)) ^ 2 * (normal g 0 z x).2) := by
    have e := hl.normal_Dflow h.null x
    rw [h.fixed, h.rate] at e
    nth_rw 1 [hr]
    rw [smul_apply, e]
  apply mk_rows (c := aff g 0 z P / 2) (by simp [Z, V]) (h.weights.spectrum_injective h.pos)
    (normal_surj (hl.start.of_le (by decide)) h.null)
  · intro x
    rw [hret, spectrum_zero, Prod.smul_snd]
    dsimp only [smul_eq_mul]
    rw [← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg,
      ← Real.exp_add]
    congr 2
    push_cast
    rarith
  · intro x
    rw [hret, spectrum_one, Prod.smul_fst]
    dsimp only [smul_eq_mul]
    rw [← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add,
      div_mul_eq_mul_div]
    congr 2
    push_cast
    rarith
  · intro i
    rw [spectrum_modes]
    obtain ⟨v, _, hv⟩ := h.eigen i
    exact ⟨v, hv⟩

variable {N : X →L[ℝ] ℝ × ℝ} {q : V 6} {e : X ≃L[ℝ] V 6}

lemma Rows.not_fixed (h : Rows A N q e) (hq : ∀ i, q i ≠ 1)
    (x : X) (hx : A x = x) : x = 0 := by
  apply e.injective
  rw [map_zero]
  funext i
  have he := h.act x i
  rw [hx] at he
  by_contra hn
  exact hq i (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))

lemma Portrait.not_fixed [Slope.API] [ContactAPI] (h : Portrait D P g z κ a b)
    (x : Z) (hx : Dflow g 0 z P x = x) : x = 0 :=
  let ⟨_, he⟩ := h.rows
  he.not_fixed (h.weights.spectrum_ne_one h.pos) x hx

/-! ## Repulsion and large powers -/

lemma Rows.pow (h : Rows A N q e) (n : ℕ) (x : X) :
    e ((A ^ n) x) = q ^ n * e x := by
  induction n with
  | zero => simp only [pow_zero, one_apply_eq_self, one_mul]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc, ← ih]
    exact funext (h.act _)

lemma Rows.pow_lt (h : Rows A N q e) {s r : ℝ} (hs : 0 < s) (hq : ‖q‖ ≤ s)
    (hr : s < r) : ∀ᶠ n : ℕ in atTop, ‖A ^ n‖ < r ^ n := by
  let L := e.toContinuousLinearMap
  let L' := e.symm.toContinuousLinearMap
  have hlim := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hs).mpr hr)
  filter_upwards [hlim.eventually (eventually_gt_atTop (‖L'‖ * ‖L‖))] with n hn
  rw [div_pow, lt_div_iff₀ (pow_pos hs _), mul_right_comm] at hn
  refine lt_of_le_of_lt ?_ hn
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hne : ‖q ^ n‖ ≤ s ^ n :=
    (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg q) hq _)
  have hL : ‖q ^ n * e x‖ ≤ s ^ n * (‖L‖ * ‖x‖) :=
    (norm_mul_le ..).trans (mul_le_mul hne (L.le_opNorm x) (norm_nonneg _) (pow_nonneg hs.le n))
  rw [← e.symm_apply_apply ((A ^ n) x), h.pow, mul_assoc _ ‖L‖, mul_assoc]
  exact (L'.le_opNorm _).trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))

lemma Portrait.pow_lt [Slope.API] [ContactAPI] (h : Portrait D P g z κ a b) :
    ∀ᶠ n : ℕ in atTop, ‖Dflow g 0 z P ^ n‖ < Real.exp (P / 100) ^ n := by
  obtain ⟨_, hr⟩ := h.rows
  apply hr.pow_lt (Real.exp_pos (P * κ))
  · rw [pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
    intro i
    rw [Real.norm_eq_abs, abs_of_pos (spectrum_pos _)]
    exact h.weights.spectrum_le h.pos i
  · rw [Real.exp_lt_exp]
    rarith [h.pos * h.weights.κ_lt]

private lemma diag_aux (r : V 5) (hr : ∀ i, 1 < r i) :
    ∃ f : V 5 ≃L[ℝ] V 5,
      ‖f.symm.toContinuousLinearMap‖ < 1 ∧ ∀ x i, f x i = r i * x i := by
  let u (i) := Units.mk0 (r i) (by rarith [hr i])
  let f : V 5 ≃L[ℝ] V 5 :=
    ContinuousLinearEquiv.piCongrRight fun i =>
      (LinearEquiv.smulOfUnit (u i)).toContinuousLinearEquiv
  refine ⟨f, ?_, fun _ _ => rfl⟩
  have hi : ‖r⁻¹‖ < 1 := by
    rw [pi_norm_lt_iff zero_lt_one]
    intro i
    have hp := zero_lt_one.trans (hr i)
    rw [Real.norm_eq_abs, Pi.inv_apply, abs_of_pos (inv_pos.mpr hp)]
    exact inv_lt_one_of_one_lt₀ (hr i)
  exact lt_of_le_of_lt
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg r⁻¹)
      fun x => norm_mul_le r⁻¹ x) hi

private lemma Rows.repeller (h : Rows A N q e) (h0 : |q 0| < 1)
    (hr : ∀ i : Fin 5, 1 < q i.succ) :
    ∃ (u : (ℝ × V 5) ≃L[ℝ] X) (C : ℝ →L[ℝ] ℝ) (B : V 5 ≃L[ℝ] V 5),
      ‖C‖ < 1 ∧ ‖B.symm.toContinuousLinearMap‖ < 1 ∧
      (∀ w, A (u w) = u (C w.1, B w.2)) ∧
      ∀ w, (N (u w)).2 = w.1 := by
  obtain ⟨B, hb, hB⟩ := diag_aux (fun i => q i.succ) hr
  let C := q 0 • ContinuousLinearMap.id ℝ ℝ
  let u := (txCLE 5).trans e.symm
  have hu w : e (u w) = tx w.1 w.2 := e.apply_symm_apply _
  refine ⟨u, C, B, ?_, hb, ?_, ?_⟩
  · dsimp only [C]
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact h0
  · intro w
    apply e.injective
    funext i
    rw [h.act, hu, hu]
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [tx_succ, tx_succ]
      exact (hB w.2 i).symm
  · intro w
    rw [← h.zero, hu, tx_zero]

lemma Portrait.repeller [Slope.API] [ContactAPI] {p : Profile} {s : Station p}
    (h : Portrait p.D p.P s.g s.z κ a b) : s.Repeller := by
  obtain ⟨_, hr⟩ := h.rows
  have h0 : |spectrum p.P κ a b 0| < 1 := by
    rw [abs_of_pos (spectrum_pos _)]
    exact h.weights.spectrum_small h.pos
  exact hr.repeller h0 (h.weights.spectrum_large h.pos)

end

/-! ## Smooth choice of the mode rows

Given one diagonalizing frame, we seek nearby *mode* rows varying
regularly, with inputs only the return matrix and spectrum. Apply the
characteristic factors for the *other* eigenvalues to the fixed row.
No division is needed (we only care that on the reference the result
still detects contact).
-/

variable {q : V 6} {N : X →L[ℝ] ℝ × ℝ} {e : X ≃L[ℝ] V 6}

private def tester (A : X →L[ℝ] X) (q : V 6) (l : List (Fin 6)) : X →L[ℝ] X :=
  (l.map fun j => A - q j • (1 : X →L[ℝ] X)).prod

private lemma test_rows (h : Rows A N q e) (x : X) (i : Fin 6) (l : List (Fin 6)) :
    e (tester A q l x) i = (l.map fun j => q i - q j).prod * e x i := by
  unfold tester
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      sub_apply, smul_apply, one_apply_eq_self, map_sub,
      map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h.act, ih, sub_mul, sub_mul]
    congr 1 <;> exact (mul_assoc ..).symm

private lemma test_cd {k : ℕ∞ω} (l : List (Fin 6)) :
    ContDiff ℝ k (fun p : (X →L[ℝ] X) × V 6 => tester p.1 p.2 l) := by
  unfold tester
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; exact contDiff_const
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    have hf : ContDiff ℝ k (fun p : (X →L[ℝ] X) × V 6 => p.2 j) :=
      contDiff_pi.mp contDiff_snd j
    have hg := hf.smul (contDiff_const (c := (1 : X →L[ℝ] X)))
    have h := (contDiff_fst.sub hg).clm_comp ih
    exact h

private def others (i : Fin 6) : List (Fin 6) :=
  (List.ofFn id).filter (· ≠ i)

private lemma mem_others (i j : Fin 6) : j ∈ others i ↔ j ≠ i := by
  rw [others, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
  exact and_iff_right ⟨j, rfl⟩

private lemma test_act (h : Rows A N q e) (x : X) (i : Fin 6) :
    tester A q (others i) (A x) = q i • tester A q (others i) x := by
  apply e.injective
  funext j
  rw [map_smul, Pi.smul_apply, smul_eq_mul, test_rows h, test_rows h, h.act]
  by_cases hj : j = i
  · rw [hj, mul_left_comm]
  · have hz : ((others i).map fun k => q j - q k).prod = 0 :=
      List.prod_eq_zero_iff.mpr (List.mem_map.mpr
        ⟨j, (mem_others i j).mpr hj, sub_self _⟩)
    rw [hz, zero_mul, zero_mul, mul_zero]

private lemma test_ne (h : Rows A N q e) (hq : Injective q) (x : X) (i : Fin 6)
    (hz : e (tester A q (others i) x) i = 0) : e x i = 0 := by
  rw [test_rows h] at hz
  refine (mul_eq_zero.mp hz).resolve_left (List.prod_ne_zero fun h => ?_)
  obtain ⟨j, hj, he⟩ := List.mem_map.mp h
  exact (mem_others i j).mp hj (hq (sub_eq_zero.mp he).symm)

/-- Four rows, chosen by the reference `e`. -/
private def probes (e : X ≃L[ℝ] V 6) (p : (X →L[ℝ] X) × V 6) : X →L[ℝ] V 4 :=
  ContinuousLinearMap.pi fun i =>
    let j := i.succ.succ
    (ContinuousLinearMap.proj j).comp <|
      e.toContinuousLinearMap.comp (tester p.1 p.2 (others j))

private lemma probes_cd [FiniteDimensional ℝ X] {k : ℕ∞ω} :
    ContDiff ℝ k (probes e) := by
  rw [contDiff_clm_apply_iff]
  intro x
  apply contDiff_pi.mpr
  intro i
  let j := i.succ.succ
  exact contDiff_pi.mp (e.contDiff.comp ((test_cd (others j)).clm_apply contDiff_const)) j

private lemma probes_act (h : Rows A N q e) (f : X ≃L[ℝ] V 6) (x : X) (i : Fin 4) :
    probes f (A, q) (A x) i = q i.succ.succ * probes f (A, q) x i := by
  change f (tester A q (others i.succ.succ) (A x)) i.succ.succ = _
  rw [test_act h, map_smul]
  rfl

private lemma probes_sep (h : Rows A N q e) (hq : Injective q) (x : X)
    (hx : N x = 0) (hz : probes e (A, q) x = 0) : x = 0 := by
  apply e.injective
  rw [map_zero]
  funext i
  change e x i = 0
  induction i using six with
  | h0 => rw [h.zero, hx]; rfl
  | h1 => exact h.one x hx
  | h i => exact test_ne h hq x i.succ.succ (congrFun hz i)

variable {D : Set (V 3)} {P : ℝ} {g : MatField} {z : Z} {κ a b : ℝ}

/-- Four probes, intertwining the ambient return derivative with
the four mode multipliers, separating the contact plane at the reference.
Their dependence is smooth in the inputs `a` and the return derivative. -/
public lemma Portrait.hasProbes [Slope.API] [ContactAPI] (h : Portrait D P g z κ a b) :
    ∃ Q : ℝ × (Z →L[ℝ] Z) → (Z →L[ℝ] V 4),
      ContDiff ℝ 1 Q ∧
      (∀ v ∈ contact g 0 z, Q (a, Dflow g 0 z P) v = 0 → v = 0) ∧
      ∀ {c : ℝ} {g' : MatField} {z' : Z}, Portrait D P g' z' κ c b → ∀ v i,
        Q (c, Dflow g' 0 z' P) (Dflow g' 0 z' P v) i =
          modes P κ c b i * Q (c, Dflow g' 0 z' P) v i := by
  obtain ⟨e, hr⟩ := h.rows
  refine ⟨fun p => probes e (p.2, spectrum P κ p.1 b), ?_, ?_, ?_⟩
  · exact probes_cd.comp (contDiff_snd.prodMk ((contDiff_spectrum ..).comp contDiff_fst))
  · exact probes_sep hr (h.weights.spectrum_injective h.pos)
  · intro c g' z' h' v i
    obtain ⟨_, hr'⟩ := h'.rows
    rw [← spectrum_modes]
    exact probes_act hr' e v i

end

@[expose] public section

open Set Filter Slope
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

/-! ## Short-period tests and assembly of the limiting station -/

variable {D : Set (V 3)} {P : ℝ} {g : MatField} {z : Z} {κ a b : ℝ} {n : ℕ}

/-- Event on the emitter. -/
def redPoint (g : MatField) (z : Z) (t : ℝ) : V 4 := pos t (flow g 0 z t)

def grows (P : ℝ) (g : MatField) (w : Z) (r : ℝ) : Prop :=
  Grows (Dflow g 0 w P) (contact g 0 w) r

/-- Non-source at the seam. -/
def Grey (P : ℝ) (g : MatField) (κ : ℝ) (w : Z) : Prop :=
  (theta g 0 w P = Real.exp (P * (0 - 2)) ∧
    ∃ r > Real.exp P, grows P g w r) ∨
  ∃ k > κ, theta g 0 w P = Real.exp (P * (k - 2)) ∧
    grows P g w (Real.exp (P*k)) ∧
    ∃ r ∈ Ioo 0 (Real.exp P), ¬ grows P g w r

structure Porch (D : Set (V 3)) (P : ℝ) (g : MatField) (z : Z)
    (κ a b : ℝ) : Prop extends Portrait D P g z κ a b where
  compact : IsCompact D
  regular : ∀ x ∈ Hull D, Bichar.Regular g x
  winds : StationWinds (Coord.K g ∘ redPoint g z) (Coord.P g ∘ redPoint g z) P
  finite : (loop D g P).Finite
  diagram : Diagram D g P
  grey : ∀ w ∈ loop D g P, w ≠ z → Grey P g κ w
  half : ∀ᶠ n : ℕ in atTop, ∀ w ∈ pass D g (n*P), theta g 0 w (n*P) < 1/2
  tangential : Tangential g z P κ a

namespace Portrait

variable (h : Portrait D P g z κ a b)
include h

lemma turn : Turn g P := h.window

lemma loop' : z ∈ loop (interior D) g P :=
  ⟨⟨h.stay, h.null⟩, h.fixed⟩

lemma growth :
    ∃ r > 1, grows P g z r := by
  obtain ⟨_, hv, hn, he⟩ := h.eigen 0
  obtain ⟨_, hr, hlt⟩ := exists_between (h.weights.modes_one h.pos 0)
  exact ⟨_, hr, Growth.eigen (zero_lt_one.trans hr) hlt hv hn he⟩

variable [Slope.API] [AffAPI]

lemma rep (hn : 0 < n) : Portrait D (n*P) g z κ a b where
  weights := h.weights
  pos := mul_pos (by positivity) h.pos
  window := h.turn.rep n
  stay := (h.turn.loop_rep h.loop' n).1.1
  null := h.null
  fixed := (h.turn.loop_rep h.loop' n).2
  rate := by
    rw [h.turn.theta_rep h.loop', h.rate, mul_assoc, Real.exp_nat_mul]
  eigen i := by
    rw [h.turn.deriv_rep h.loop', modes_nat_mul]
    obtain ⟨v, hv, hne, he⟩ := h.eigen i
    refine ⟨v, hv, hne, ?_⟩
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, pow_succ]

end Portrait

lemma Grey.growth {w : Z} (h : Grey P g κ w) (hp : 0 < P) (hk : 0 < κ) :
    ∃ r > 1, grows P g w r := by
  rcases h with ⟨_, r, hr, h⟩ | ⟨k, hl, _, h, _⟩
  · exact ⟨_, (Real.one_lt_exp_iff.mpr hp).trans hr, h⟩
  · exact ⟨_, Real.one_lt_exp_iff.mpr (mul_pos hp (hk.trans hl)), h⟩

lemma Grey.rep [Slope.API] [AffAPI] {w : Z} (h : Grey P g κ w) (p : Turn g P)
    (hw : w ∈ loop D g P) (hn : 0 < n) :
    Grey (n*P) g κ w := by
  have eq {r : ℝ} (hr : 0 < r) :
      grows (n*P) g w (r^n) ↔ grows P g w r := by
    unfold grows
    rw [p.deriv_rep hw, Growth.pow_iff hr hn]
  have rate {k} (hk : theta g 0 w P = Real.exp (P*(k-2))) :
      theta g 0 w (n*P) = Real.exp (n*P*(k-2)) := by
    rw [p.theta_rep hw, hk, mul_assoc, Real.exp_nat_mul]
  rcases h with ⟨hk, r, hr, h⟩ | ⟨k, hl, hk, h, r, hr, hb⟩
  · refine Or.inl ⟨rate hk, _, ?_, (eq ((Real.exp_pos P).trans hr)).mpr h⟩
    rw [Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hr (Real.exp_pos _).le hn.ne'
  · refine Or.inr ⟨k, hl, rate hk, ?_, r^n, ⟨pow_pos hr.1 _, ?_⟩, (eq hr.1).not.mpr hb⟩
    · rw [mul_assoc, Real.exp_nat_mul]
      exact (eq (Real.exp_pos _)).mpr h
    · rw [Real.exp_nat_mul]
      exact pow_lt_pow_left₀ hr.2 hr.1.le hn.ne'

structure Deck (D : Set (V 3)) (P : ℝ) (g : MatField) (z : Z) (κ a b : ℝ) : Prop
    extends Portrait D P g z κ a b where
  compact : IsCompact D
  regular : ∀ x ∈ Hull D, Bichar.Regular g x
  winds : StationWinds (Coord.K g ∘ redPoint g z) (Coord.P g ∘ redPoint g z) P
  trap : Trapping (pass D g P) (fun w => flow g 0 w P)
  grey : ∀ w ∈ loop D g P, w ≠ z → Grey P g κ w
  short : ∀ w ∈ pass D g P, theta g 0 w P < 1/2
  norm : ‖Dflow g 0 z P‖ < Real.exp (P/100)

namespace Porch

variable (h : Porch D P g z κ a b)
include h

lemma growth_loop : ∀ w ∈ loop D g P, ∃ r > 1, grows P g w r := by
  intro w hw
  by_cases he : w = z
  · exact he ▸ h.growth
  · exact (h.grey w hw he).growth h.pos h.weights.κ_pos

lemma winds_rep (hn : 0 < n) :
    StationWinds (Coord.K g ∘ redPoint g z) (Coord.P g ∘ redPoint g z) (n*P) := by
  obtain ⟨u, v, hs, hv⟩ := h.winds
  have hl : P ≤ n*P := le_mul_of_one_le_left h.pos.le (by exact_mod_cast hn)
  exact ⟨u, v, hs.trans (Icc_subset_Icc_right hl), hv⟩

lemma deck [Slope.API] [AffAPI] [ContactAPI] :
    ∀ᶠ n : ℕ in atTop, Deck D (n*P) g z κ a b := by
  have cones : ∀ᶠ n : ℕ in atTop, ∀ w ∈ loop D g P,
      HasExpandingCone (Dflow g 0 w (n*P)) := by
    refine h.finite.eventually_all.mpr fun w hw => ?_
    obtain ⟨_, hr, hg⟩ := h.growth_loop w hw
    simp_rw [h.turn.deriv_rep hw]
    exact Grows.hasExpandingCone hg hr
  filter_upwards [eventually_gt_atTop 0, cones, h.half, h.pow_lt] with n hn hc hs hnorm
  obtain ⟨⟨rank, hr⟩, he⟩ := h.turn.diagram_rep hn h.pos.le h.diagram
  exact {
    toPortrait := h.rep hn
    compact := h.compact
    regular := h.regular
    winds := h.winds_rep hn
    short := hs
    norm := by
      rw [mul_div_assoc, Real.exp_nat_mul, h.turn.deriv_rep h.loop']
      exact hnorm
    grey := fun w hw hx =>
      let hw' := he ▸ hw
      (h.grey w hw' hx).rep h.turn hw' hn
    trap := {
      finite := show (loop D g (n*P)).Finite from he.symm ▸ h.finite
      expanding := fun x hx hf => hc x (he ▸ (show x ∈ loop D g (n*P) from ⟨hx, hf⟩))
      dag := by
        refine ⟨rank, fun u hu hv => ?_⟩
        rcases hr u ⟨hu, hv⟩ with ⟨_, _, he⟩ | ⟨x, hx, y, hy, ht⟩
        · exact Or.inl fun j => (he j).trans (he 0).symm
        · exact Or.inr ⟨_, hx.1, _, hy.1, hx.2, hy.2, ht⟩
    }
  }

end Porch

namespace Deck

variable {p : Profile} (h : Deck p.D p.P g z κ a b)
include h

omit h in
def station (p : Profile) (g : MatField) (z : Z) : Station p :=
  ⟨g, fun n => Real.exp (-(p.a n)), z, Real.exp (p.P/100)⟩

lemma atSlice (t) {x} (hx : x ∈ p.D) :
    Bichar.Regular g (tx t x) :=
  h.regular _ (show sp (tx t x) ∈ p.D by simpa)

lemma curvature : (station p g z).Curvature true where
  winds _ := h.winds
  peak := by
    obtain ⟨u, v, hs, ht⟩ := h.winds
    obtain ⟨t, ht, he⟩ := ht.covers 1 (by simp)
    refine ⟨t, Icc_subset_uIcc (hs ht), ?_⟩
    change Coord.K g (redPoint g z t) ≠ 0
    have hr := congrArg Complex.re he
    rw [phase, Complex.div_ofReal_re, Complex.one_re] at hr
    dsimp only [Function.comp_apply] at hr
    intro hh
    rw [hh, zero_div] at hr
    exact zero_ne_one hr

lemma test (hd : p.d = 2 - κ) : JTest (station p g z) where
  slice t _ x hx := (h.atSlice t hx).sliced
  fixed w hs hn hf he := by
    rcases h.grey w ⟨⟨hs, hn⟩, hf⟩ he with hb|⟨k, hk, hr, hg, r, hlt, hb⟩
    · exact Or.inl hb.2
    · have ha : (station p g z).k w = k := by
        change 2 + Real.log (theta g 0 w p.P) / p.P = k
        rw [hr, Real.log_exp, mul_div_cancel_left₀ _ h.pos.ne', add_sub_cancel]
      right
      rw [ha, hd, sub_sub_cancel]
      exact ⟨hk.le, hg, r, hlt.1, hlt.2, hb⟩

lemma distinct {w} (hw : w ∈ loop p.D g p.P)
    (he : theta g 0 w p.P = theta g 0 z p.P) : w = z := by
  by_contra hx
  have ne {k} (hk : theta g 0 w p.P = Real.exp (p.P*(k-2))) : k = κ := by
    rw [he, h.rate] at hk
    exact sub_left_injective (mul_left_cancel₀ h.pos.ne' (Real.exp_injective hk.symm))
  rcases h.grey w hw hx with hb | ⟨k, hk, hr, _⟩
  · exact h.weights.κ_pos.ne (ne hb.1)
  · exact hk.ne' (ne hr)

variable [Slope.API] [ContactAPI]

lemma good (hd : p.d = 2 - κ) (hx : z.1 = p.x) :
    Good p (station p g z) g where
  ρ_pos := p.ρ_pos
  compact := h.compact
  period := h.pos
  scale _ := Real.exp_pos _
  ratio := by
    refine tendsto_const_nhds.congr fun n => ?_
    change Real.exp (-p.P) = Real.exp (-(p.a (n+1))) / Real.exp (-(p.a n))
    rw [← Real.exp_sub, p.a_succ]
    congr 1; abel
  conv t _ _ hx := by
    have he : (station p g z).window g = fun _ => g :=
      funext fun n => h.turn.rep n
    rw [he]
    exact (h.atSlice t hx).isMetricAt_two.tendsMetricAt
  temporal t _ _ hx := (h.atSlice t hx).sliced.spacelikeTime
  trap := h.trap
  freq w hw hn := h.short w ⟨hw, hn⟩
  stay := h.stay
  pos := hx
  fixed := h.fixed
  null := h.null
  hyperbolic := Portrait.repeller h.toPortrait
  R_one := Real.one_lt_exp_iff.mpr (by rarith [h.pos])
  D_lt := h.norm
  slow := by
    change Real.exp (-p.P) * Real.exp (p.P/100) < 1
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    rarith [h.pos]
  d_eq := by
    change Real.log (theta g 0 z p.P) / p.P = _
    rw [h.rate, Real.log_exp, mul_div_cancel_left₀ _ h.pos.ne', hd, neg_sub]
  blow := by
    change Real.exp (-p.P) ^ 2 < theta g 0 z p.P
    rw [h.rate, ← Real.exp_nat_mul, Real.exp_lt_exp]
    push_cast
    rarith [h.pos * h.weights.κ_pos]
  jac := by
    change Real.exp (-p.P) ^ (_ : ℕ) * Real.exp (p.P/100) ^ (_ : ℕ) < theta g 0 z p.P
    rw [h.rate, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_exp]
    push_cast
    rarith [h.pos, h.pos * h.weights.κ_pos]

lemma bench (hd : p.d = 2 - κ) (hx : z.1 = p.x) :
    Bench (station p g z) κ a b where
  good := h.good hd hx
  slices t _ _ hx := (h.atSlice t hx).sliced
  curvature := h.curvature
  test := h.test hd
  portrait := h.toPortrait
  unique _ hs hf hn := h.distinct ⟨⟨hs, hn⟩, hf⟩

end Deck

variable [Slope.API] [AffAPI]

lemma Prints.rep {G : ℕ → MatField} {a : ℕ → ℝ} (h : Prints P G κ a b)
    (hn : 0 < n) : Prints (n*P) G κ a b where
  sliced := h.sliced
  fire := h.fire.mono fun _ he =>
    let ⟨z, hz⟩ := he
    ⟨z, hz.rep hn⟩

open EngineConfig

lemma ready [ContactAPI] [BaseStation] [EngineConfig] [Era] [Issue]
    (hp : Porch World.disk BaseStation.P BaseStation.gi z fw.κ script.lim b)
    (ht : Prints BaseStation.P Issue.gi fw.κ (fun n => Era.cal.alpha script (n:ℤ)) b)
    (hl : 0 < fw.lo) :
    ∃ _ : EmitterStart, Ready := by
  let : EmitterStart := ⟨z.1, 2-fw.κ⟩
  refine ⟨inferInstance, rfl, hp.weights.κ_lt.trans_le (by norm_num), hl, ?_⟩
  filter_upwards [hp.deck] with n hd
  rintro s rfl
  exact ⟨b, _, rfl, Deck.bench hd rfl rfl, hp.tangential, ht.rep Stride.pos⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet
