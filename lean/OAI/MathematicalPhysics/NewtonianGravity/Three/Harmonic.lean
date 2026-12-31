module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Scene
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Harmonic
open Filter Topology

variable {f g : ℂ → ℂ} {z : ℂ}

open Complex (I)
open scoped ComplexConjugate

lemma dz_congr (hf : f =ᶠ[𝓝 z] g) : dz f z = dz g z := by
  unfold dz
  rw [hf.fderiv_eq]

lemma analyticAt_dz (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (dz f) z := by
  have h (v : ℂ) : AnalyticAt ℝ (fun z => fderiv ℝ f z v) z :=
    ((ContinuousLinearMap.apply ℝ ℂ v).analyticAt _).comp hf.fderiv
  exact ((h 1).sub ((analyticAt_const (v := I)).mul (h I))).div_const (c := 2)

lemma linear_part (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    L a - I * L (a * I) = a * (L 1 - I * L I) := by vector

lemma antilinear_part (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    L a + I * L (a * I) = conj a * (L 1 + I * L I) := by vector

private lemma dz_mul_arg (b : ℂ) (hf : DifferentiableAt ℝ f (b * z)) :
    dz (fun w => f (b * w)) z = b * dz f (b * z) := by
  let B := ContinuousLinearMap.mul ℝ ℂ b
  have hf' : HasFDerivAt f (fderiv ℝ f (b * z)) (B z) := hf.hasFDerivAt
  change dz (f ∘ B) z = _
  unfold dz
  rw [(hf'.comp z B.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  change (fderiv ℝ f (b * z) (b * 1) - I * fderiv ℝ f (b * z) (b * I)) / 2 = _
  rw [mul_one, linear_part, mul_div_assoc]

lemma dz_const (a : ℂ) : dz (fun _ => a) z = 0 := by
  unfold dz
  rw [fderiv_fun_const]
  change ((0 : ℂ) - I * 0) / 2 = 0
  rw [mul_zero, sub_zero, zero_div]

lemma dz_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun w => f w + g w) z = dz f z + dz g z := by
  unfold dz
  rw [fderiv_fun_add hf hg, add_apply, add_apply]
  ring

lemma dz_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun w => f w * g w) z = dz f z * g z + f z * dz g z := by
  unfold dz
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma dz_scale (a b : ℂ) (hf : DifferentiableAt ℝ f (b * z)) :
    dz (fun w => a * f (b * w)) z = a * b * dz f (b * z) := by
  have hf' : DifferentiableAt ℝ (fun w => f (b * w)) z :=
    hf.comp z ((differentiableAt_const b).mul differentiableAt_id)
  rw [dz_mul (differentiableAt_const a) hf', dz_const, zero_mul, zero_add, dz_mul_arg b hf,
    mul_assoc]

lemma analyticAt_dz_iterate (j : ℕ) (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (dz^[j] f) z := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [Function.iterate_succ_apply']; exact analyticAt_dz ih

lemma dz_iterate_congr (j : ℕ) (hf : f =ᶠ[𝓝 z] g) :
    dz^[j] f z = dz^[j] g z := by
  induction j generalizing f g with
  | zero => exact hf.self_of_nhds
  | succ j ih =>
    exact ih <| (eventually_eventually_nhds.mpr hf).mono fun _ => dz_congr

lemma dz_iterate_scale (j : ℕ) (a b : ℂ) (hf : AnalyticAt ℝ f (b * z)) :
    dz^[j] (fun w => a * f (b * w)) z = a * b ^ j * dz^[j] f (b * z) := by
  induction j generalizing f a with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ j ih =>
    have h : dz (fun w => a * f (b * w)) =ᶠ[𝓝 z] (fun w => a * b * dz f (b * w)) :=
      ((continuous_const_mul b).continuousAt.eventually hf.eventually_analyticAt).mono
        fun _ hw => dz_scale a b hw.differentiableAt
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, dz_iterate_congr j h,
      ih (a * b) (analyticAt_dz hf), pow_succ', ← mul_assoc]

lemma dz_iterate_add (j : ℕ) (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z) :
    dz^[j] (fun w => f w + g w) z = dz^[j] f z + dz^[j] g z := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    have h : dz (fun w => f w + g w) =ᶠ[𝓝 z] (fun w => dz f w + dz g w) :=
      (hf.eventually_analyticAt.and hg.eventually_analyticAt).mono fun _ hw =>
        dz_add hw.1.differentiableAt hw.2.differentiableAt
    exact (dz_iterate_congr j h).trans <| ih (analyticAt_dz hf) (analyticAt_dz hg)

lemma dz_iterate_zero (j : ℕ) : dz^[j] (fun _ => 0) z = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => exact (dz_iterate_congr j (Eventually.of_forall fun _ => dz_const 0)).trans ih

lemma dz_iterate_const {j : ℕ} (hj : j ≠ 0) (a : ℂ) :
    dz^[j] (fun _ => a) z = 0 := by
  cases j with
  | zero => exact (hj rfl).elim
  | succ j =>
    exact (dz_iterate_congr j (Eventually.of_forall fun _ => dz_const a)).trans
      (dz_iterate_zero j)

lemma dz_iterate_sum {ι : Type*} {s : Finset ι} {F : ι → ℂ → ℂ}
    (j : ℕ) (h : ∀ i ∈ s, AnalyticAt ℝ (F i) z) :
    dz^[j] (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, dz^[j] (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, dz_iterate_zero]
  | @insert i s hi ih =>
    have h' : ∀ i ∈ s, AnalyticAt ℝ (F i) z :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hi]
    rw [dz_iterate_add j (h i (Finset.mem_insert_self ..)) (s.analyticAt_fun_sum h'), ih h']

end OAI.MathematicalPhysics.NewtonianGravity.Three.Harmonic

end

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Harmonic

open Filter Topology

public lemma dz_iterate_const_mul {f : ℂ → ℂ} (hf : AnalyticAt ℝ f 0) (j : ℕ) (a : ℂ) :
    dz^[j] (fun z => a * f z) 0 = a * dz^[j] f 0 := by
  simpa only [one_mul, one_pow, mul_one] using
    dz_iterate_scale j a 1 (z := 0) (f := f) (by rwa [one_mul])

/-! ## Binomial factor

Abstract calculation for T with second z-derivative zero and K a branch of
`1 / √T`. Differentiating `T K K = 1` gives our recurrence for j=0, and
simply differentiating the recurrence gives it for all j.
-/

section Binomial

variable {T K : ℂ → ℂ} {z : ℂ}

private lemma next (hT : AnalyticAt ℝ T z) (hK : AnalyticAt ℝ K z)
    (h : ∀ᶠ w in 𝓝 z, T w * (K w * K w) = 1 ∧ dz (dz T) w = 0) (j : ℕ) :
    T z * dz (dz^[j] K) z = dz T z * (-(j + 1 / 2 : ℂ) * dz^[j] K z) := by
  induction j generalizing z with
  | zero =>
    have hk : K z ≠ 0 := by
      intro e
      have a := h.self_of_nhds.1
      rw [e, zero_mul, mul_zero] at a
      exact zero_ne_one a
    have e := dz_congr (f := fun w => T w * (K w * K w))
      (g := fun _ => 1) (h.mono fun _ => And.left)
    have d := hK.differentiableAt
    rw [dz_const, dz_mul hT.differentiableAt (d.fun_mul d), dz_mul d d] at e
    rw [Function.iterate_zero_apply, Nat.cast_zero]
    apply mul_left_cancel₀ hk
    linear_combination e / 2
  | succ j ih =>
    have e : (fun w => T w * dz (dz^[j] K) w) =ᶠ[𝓝 z]
        (fun w => dz T w * (-(j + 1 / 2 : ℂ) * dz^[j] K w)) :=
      (hT.eventually_analyticAt.and (hK.eventually_analyticAt.and
        (eventually_eventually_nhds.mpr h))).mono
        fun _ hw => ih hw.1 hw.2.1 hw.2.2
    have d := dz_congr e
    have dj := analyticAt_dz_iterate j hK
    have dc : DifferentiableAt ℝ (fun _ => -(j + 1 / 2 : ℂ)) z := differentiableAt_const _
    rw [dz_mul hT.differentiableAt (analyticAt_dz dj).differentiableAt,
      dz_mul (analyticAt_dz hT).differentiableAt (dc.fun_mul dj.differentiableAt),
      dz_mul dc dj.differentiableAt, h.self_of_nhds.2, dz_const] at d
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    linear_combination d

private def fac (j : ℕ) : ℂ := -damp j * j.factorial

private lemma fac_succ (j : ℕ) : fac (j + 1) = (j + 1 / 2 : ℂ) * fac j := by
  rw [fac, fac, damp, damp, neg_neg, neg_neg, Finset.prod_range_succ,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    mul_assoc, ← mul_assoc (_ / _), div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero j), mul_left_comm]

private lemma binomial (hT : AnalyticAt ℝ T z) (hK : AnalyticAt ℝ K z)
    (h : ∀ᶠ w in 𝓝 z, T w * (K w * K w) = 1 ∧ dz (dz T) w = 0) (j : ℕ) :
    dz^[j] K z = fac j * (-dz T z / T z) ^ j * K z := by
  have ht : T z ≠ 0 := by
    intro e
    have a := h.self_of_nhds.1
    rw [e, zero_mul] at a
    exact zero_ne_one a
  induction j with
  | zero => simp [fac, damp]
  | succ j ih =>
    apply mul_left_cancel₀ ht
    rw [Function.iterate_succ_apply', next hT hK h j, ih, fac_succ, pow_succ',
      mul_left_comm (_ * fac j), mul_assoc (-dz T z / _), ← mul_assoc (T z),
      mul_div_cancel₀ _ ht]
    simp only [neg_mul, mul_neg, mul_assoc]

end Binomial

open Complex (I)
open scoped ComplexConjugate RealInnerProductSpace

variable {d : ℕ}

/-! ## One site -/

private def T (X : V d) (z : ℂ) : ℂ :=
  ↑(‖X - plane d z‖ ^ 2 : ℝ)

private lemma dz_T (X : V d) :
    dz (T X) = fun z => -minus (X - plane d z) := by
  funext z
  unfold dz T
  fd
  rw [minus_apply]
  have a : plane d 1 = axis d 0 := by simp [plane_apply]
  have b : plane d I = axis d 1 := by simp [plane_apply]
  rw [a, b]
  vector

private lemma dz2_T (hd : 2 ≤ d) (X : V d) (z : ℂ) : dz (dz (T X)) z = 0 := by
  rw [dz_T]
  simp only [minus_eq_conj_plus, map_sub, plus_plane hd]
  unfold dz
  fd
  vector

private def K (X : V d) (z : ℂ) : ℂ :=
  (‖X - plane d z‖ : ℂ)⁻¹

private lemma analytic_K {X : V d} (h : X ≠ 0) :
    AnalyticAt ℝ (K X) 0 := by
  unfold K
  cd <;> simpa

private lemma kernel (hd : 2 ≤ d) {X : V d} (h : X ≠ 0) (j : ℕ) :
    dz^[j] (K X) 0 = fac j * (minus X / ↑(‖X‖ ^ 2 : ℝ)) ^ j * (‖X‖ : ℂ)⁻¹ := by
  have hT : AnalyticAt ℝ (T X) 0 := by unfold T; cd
  have ht : T X 0 ≠ 0 := by simp [T, h]
  rw [binomial hT (analytic_K h) _ j]
  · rw [dz_T, neg_neg, T, K, map_zero, sub_zero]
  · refine (hT.continuousAt.eventually_ne ht).mono fun z hz => ⟨?_, dz2_T hd X z⟩
    rw [← mul_inv_cancel₀ hz, T, Complex.ofReal_pow, K, ← inv_pow, sq (_⁻¹)]

end OAI.MathematicalPhysics.NewtonianGravity.Three.Harmonic

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Prony

open Harmonic

variable {d p : ℕ}

/-- Complexification of *values* (real outputs embedded in ℂ).
Here we take orientation +. -/
@[expose] public def Scene.potential (s : Scene p d) (z : ℂ) : ℂ :=
  ∑ i, (↑(s.site i).β : ℂ) *
    (‖(s.site i).X - plane d z‖ : ℂ)⁻¹

/-- Top harmonic of the planar restriction, in Wirtinger form. `-damp` is the
explicit binomial factor (nonzero by `damp_ne`). -/
public theorem Scene.top_harmonic (hd : 2 ≤ d) {s : Scene p d} (hs : s.Positive) :
    AnalyticAt ℝ s.potential 0 ∧
    ∀ m : ℕ, dz^[m] s.potential 0 / m.factorial = -damp m * s.moment m := by
  have hX (i : Fin p) : (s.site i).X ≠ 0 := hs.nz i
  have ha (i : Fin p) (_ : i ∈ Finset.univ) :
      AnalyticAt ℝ (fun z => (s.site i).β * K (s.site i).X z) 0 :=
    analyticAt_const.mul (analytic_K (hX i))
  rw [show s.potential = fun z => ∑ i, (s.site i).β * K (s.site i).X z from rfl]
  refine ⟨Finset.univ.analyticAt_fun_sum ha, fun m => ?_⟩
  have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [dz_iterate_sum m ha, div_eq_iff hm, mul_right_comm]
  change _ = fac m * _
  rw [Scene.moment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dz_iterate_const_mul (analytic_K (hX i)), kernel hd (hX i),
    Site.contribution, Site.node, Site.weight,
    Complex.ofReal_div, div_eq_mul_inv (↑(s.site i).β : ℂ)]
  ac_rfl

end OAI.MathematicalPhysics.NewtonianGravity.Three.Prony
