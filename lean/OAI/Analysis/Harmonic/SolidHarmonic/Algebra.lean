module

public import OAI.Analysis.Harmonic.SolidHarmonic.HarmonicJets

/-! # Algebra of harmonic jets

Linearity: unfold `eval` (etc.) for simplification using the bundled
maps `evalL` (etc.). For example:

```
example {d} (u v : VJet d) (x : R3) :
    (u + v).eval x = u.eval x + v.eval x := by
  simp [Harmonic.SolidHarmonic.VJet.eval]
```
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

public section

namespace SolidHarmonic

open scoped FastNormed FastVector FastRealJet

/-! ## Evaluation, cutting and scaling -/

namespace Solid

variable {k : ℕ}

theorem tensor_perm (m : Solid k) (v : Fin k → R3) (σ : Equiv.Perm (Fin k)) :
    m.tensor (v ∘ σ) = m.tensor v := m.tensor_mem.1 v σ

theorem tensor_trace (m : Solid (k + 2)) (v : Fin k → R3) :
    ∑ i, m.tensor (Fin.snoc (Fin.snoc v (unitVec i)) (unitVec i)) = 0 :=
  m.tensor_mem.2 v

theorem eval_eq (m : Solid k) (x : R3) : m.eval x = m.tensor (fun _ => x) := rfl

theorem grad_eq (m : Solid (k + 1)) (x : R3) (i : Fin 3) :
    m.grad x i = ((k : ℝ) + 1) * m.tensor (Fin.snoc (fun _ => x) (unitVec i)) := rfl

theorem outer_eq (m : Solid k) (x : R3) :
    m.outer x = ‖x‖⁻¹ ^ (2 * k + 1) * m.eval x := rfl

theorem outerGrad_eq (m : Solid (k + 1)) (x : R3) :
    m.outerGrad x = ‖x‖⁻¹ ^ (2 * k + 3) • m.grad x -
      ((2 * (k : ℝ) + 3) * ‖x‖⁻¹ ^ 2) • (m.outer x • x) := rfl

theorem eval_smul (m : Solid k) (r : ℝ) (x : R3) :
    m.eval (r • x) = r ^ k * m.eval x := by
  simp [eval_eq, ContinuousMultilinearMap.map_smul_univ]

theorem grad_smul (m : Solid (k + 1)) (r : ℝ) (x : R3) :
    m.grad (r • x) = r ^ k • m.grad x := by
  ext i
  simp [grad_eq, ← ContinuousMultilinearMap.curryRight_apply,
    ContinuousMultilinearMap.map_smul_univ, mul_left_comm]

private theorem cancelPow {r : ℝ} (hr : r ≠ 0) (a : ℝ) (k n : ℕ) :
    (r⁻¹ * a) ^ (2 * k + n) * r ^ k = r⁻¹ ^ (k + n) * a ^ (2 * k + n) := by
  rw [mul_pow, show 2 * k + n = (k + n) + k by omega, pow_add r⁻¹, mul_right_comm _ _ (r ^ k),
    mul_assoc _ _ (r ^ k), ← mul_pow, inv_mul_cancel₀ hr, one_pow, mul_one]

theorem outer_smul (m : Solid k) {r : ℝ} (hr : 0 < r) (x : R3) :
    m.outer (r • x) = r⁻¹ ^ (k + 1) * m.outer x := by
  rw [outer_eq, outer_eq, norm_smul, Real.norm_of_nonneg hr.le, mul_inv, eval_smul,
    ← mul_assoc, cancelPow hr.ne', mul_assoc]

theorem outerGrad_smul (m : Solid (k + 1)) {r : ℝ} (hr : 0 < r) (x : R3) :
    m.outerGrad (r • x) = r⁻¹ ^ (k + 3) • m.outerGrad x := by
  rw [outerGrad_eq, norm_smul, Real.norm_of_nonneg hr.le, mul_inv,
    grad_smul, outer_smul _ hr, outerGrad_eq, smul_sub]
  simp only [smul_smul]
  congr 2
  · exact cancelPow hr.ne' _ k 3
  · rw [mul_pow, show k + 3 = k + 1 + 1 + 1 by rfl, pow_succ r⁻¹ (k + 1 + 1), sq (r⁻¹)]
    calc
      _ = (r⁻¹ * r) * _ := ?_
      _ = _ := by rw [inv_mul_cancel₀ hr.ne', one_mul]
    ac_rfl

end Solid

variable {d e : ℕ}

namespace VJet

theorem eval_eq_sum (j : VJet d) (x : R3) : j.eval x = ∑ i, (j i).grad x := by
  simp [eval, evalL, Solid.grad]

theorem outer_eq_sum (j : VJet d) (x : R3) : j.outer x = ∑ i, (j i).outerGrad x := by
  simp [outer, outerL, Solid.outerGrad]

theorem potential_eq_sum (j : VJet d) (x : R3) :
    j.potential x = ∑ i, (j i).eval x := by
  simp [potential, potentialL, Solid.eval]

theorem outerPotential_eq_sum (j : VJet d) (x : R3) :
    j.outerPotential x = ∑ i, (j i).outer x := by
  simp [outerPotential, outerPotentialL, Solid.outer]

theorem eval_single (i : Fin (d + 1)) (m : Solid (i.1 + 1)) :
    eval (d := d) (Pi.single i m) = m.grad := by
  funext x
  rw [eval_eq_sum, Fintype.sum_eq_single i, Pi.single_eq_same]
  intro l h
  rw [Pi.single_eq_of_ne h]
  exact map_zero _

theorem outer_single (i : Fin (d + 1)) (m : Solid (i.1 + 1)) :
    outer (d := d) (Pi.single i m) = m.outerGrad := by
  funext x
  rw [outer_eq_sum, Fintype.sum_eq_single i, Pi.single_eq_same]
  intro l h
  rw [Pi.single_eq_of_ne h]
  exact map_zero _

theorem cut_apply (j : VJet d) (i : Fin (e + 1)) :
    j.cut e i = if hi : i.1 < d + 1 then j ⟨_, hi⟩ else 0 := by
  simp only [cut, ContinuousLinearMap.pi_apply]
  split <;> rfl

@[simp] theorem cut_self (j : VJet d) : j.cut d = j := by
  funext i
  rw [cut_apply, dite_eq_left i.isLt]

theorem cut_cut (j : VJet d) {k : ℕ} (h : min d k ≤ e) :
    (j.cut e).cut k = j.cut k := by
  funext i
  rw [cut_apply, cut_apply]
  split
  · rw [cut_apply]
  · rw [dite_eq_right (by omega)]

theorem norm_cut_le (j : VJet d) (e : ℕ) : ‖j.cut e‖ ≤ ‖j‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [cut_apply]
  split
  · exact norm_le_pi_norm _ _
  · simp

private theorem sum_cut {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (j : VJet d) (h : d ≤ e) (f : (k : ℕ) → Solid (k + 1) →L[ℝ] A) :
    ∑ i : Fin (e + 1), f i (j.cut e i) = ∑ i : Fin (d + 1), f i (j i) := by
  symm
  apply Fintype.sum_of_injective _ (Fin.castLE_injective (Nat.succ_le_succ h))
  · intro i hi
    rw [cut_apply, dite_eq_right (fun t => hi ⟨⟨_, t⟩, rfl⟩), map_zero]
  · intro i
    rw [cut_apply, dite_eq_left (by exact i.isLt)]
    rfl

theorem eval_cut (j : VJet d) (h : d ≤ e) : (j.cut e).eval = j.eval := by
  funext x
  rw [eval_eq_sum, eval_eq_sum]
  exact sum_cut _ h (fun _ => Solid.gradL x)

theorem outer_cut (j : VJet d) (h : d ≤ e) : (j.cut e).outer = j.outer := by
  funext x
  rw [outer_eq_sum, outer_eq_sum]
  exact sum_cut _ h (fun _ => Solid.outerGradL x)

theorem potential_cut (j : VJet d) (h : d ≤ e) : (j.cut e).potential = j.potential := by
  funext x
  rw [potential_eq_sum, potential_eq_sum]
  exact sum_cut _ h (fun _ => Solid.evalL x)

theorem scale_apply (j : VJet d) (r : ℝ) (i : Fin (d + 1)) :
    j.scale r i = r ^ i.1 • j i := rfl

theorem scaleOut_apply (j : VJet d) (r : ℝ) (i : Fin (d + 1)) :
    j.scaleOut r i = r⁻¹ ^ (i.1 + 3) • j i := rfl

theorem scaleOut_eq (d : ℕ) (r : ℝ) :
    scaleOut (d := d) r = r⁻¹ ^ 3 • scale r⁻¹ := by
  apply ContinuousLinearMap.ext
  intro j
  funext i
  simp [scaleOut_apply, scale_apply, pow_add, smul_smul, mul_comm]

theorem eval_scale (j : VJet d) (r : ℝ) (x : R3) : (j.scale r).eval x = j.eval (r • x) := by
  simp only [eval_eq_sum, scale_apply, Solid.grad_smul]
  simp [Solid.grad]

theorem outer_scaleOut (j : VJet d) {r : ℝ} (hr : 0 < r) (x : R3) :
    (j.scaleOut r).outer x = j.outer (r • x) := by
  simp only [outer_eq_sum, scaleOut_apply, Solid.outerGrad_smul _ hr]
  simp [Solid.outerGrad]

@[simp] theorem scale_one (j : VJet d) : j.scale 1 = j := by
  funext i
  simp [scale_apply]

@[simp] theorem scaleOut_one (j : VJet d) : j.scaleOut 1 = j := by
  funext i
  simp [scaleOut_apply]

theorem scale_scale (j : VJet d) (r s : ℝ) : (j.scale r).scale s = j.scale (r * s) := by
  funext i
  simp [scale_apply, smul_smul, mul_pow, mul_comm]

theorem scaleOut_scaleOut (j : VJet d) (r s : ℝ) :
    (j.scaleOut r).scaleOut s = j.scaleOut (r * s) := by
  funext i
  simp [scaleOut_apply, smul_smul, mul_pow]

theorem cut_scale (j : VJet d) (e : ℕ) (r : ℝ) :
    (j.scale r).cut e = (j.cut e).scale r := by
  funext i
  rw [cut_apply, scale_apply, cut_apply]
  split
  · rfl
  · rw [smul_zero]

theorem cut_scaleOut (j : VJet d) (e : ℕ) (r : ℝ) :
    (j.scaleOut r).cut e = (j.cut e).scaleOut r := by
  simp only [scaleOut_eq, smul_apply, map_smul, cut_scale]

theorem norm_scale_le (d : ℕ) (r : ℝ) :
    ‖scale (d := d) r‖ ≤ (max 1 |r|) ^ d := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro j
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [scale_apply, norm_smul, norm_pow, Real.norm_eq_abs]
  apply mul_le_mul _ (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity)
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ i.isLt))

theorem norm_scaleOut_le (d : ℕ) (r : ℝ) :
    ‖scaleOut (d := d) r‖ ≤ |r⁻¹| ^ 3 * (max 1 |r⁻¹|) ^ d := by
  rw [scaleOut_eq, norm_smul, norm_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_scale_le _ _) (by positivity)

end VJet

/-! ## The tensor projection used in Taylor extraction -/

namespace Solid

open scoped RealInnerProductSpace
open Equiv

variable {k : ℕ}
local notation "T" n:max => R3 [×n]→L[ℝ] ℝ

theorem lower_apply (m : R3 [×k]→L[ℝ] R3) (v : Fin (k + 1) → R3) :
    lower m v = ⟪m (Fin.init v), v (Fin.last k)⟫ := rfl

theorem lower_snoc (m : R3 [×k]→L[ℝ] R3) (v : Fin k → R3) (y : R3) :
    lower m (Fin.snoc v y) = ⟪m v, y⟫ := by
  rw [lower_apply, Fin.snoc_last, Fin.init_snoc]

theorem symmTwo_apply (m : T 2) (v : Fin 2 → R3) :
    symmTwo m v = 2⁻¹ * (m v + m (v ∘ swap 0 1)) -
      3⁻¹ * ((∑ i, m (fun _ => unitVec i)) * ⟪v 0, v 1⟫) := by
  unfold symmTwo
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, sum_apply]
  rfl

private theorem trace_two (m : T 2) :
    Traceless m ↔ ∑ i, m (fun _ => unitVec i) = 0 := by
  have he (v : Fin 0 → R3) (u : R3) :
      (Fin.snoc (Fin.snoc v u) u : Fin 2 → R3) = fun _ => u := by
    funext i
    fin_cases i <;> rfl
  simp [Traceless, he]

theorem symmTwo_mem (m : T 2) : symmTwo m ∈ solidSub 2 := by
  constructor
  · intro v σ
    have hor : ∀ τ : Perm (Fin 2), τ = 1 ∨ τ = swap 0 1 := by decide
    rcases hor σ with rfl | rfl
    · rfl
    · have he : (v ∘ swap 0 1) ∘ swap 0 1 = v := by ext i; simp
      rw [symmTwo_apply, symmTwo_apply, he, Function.comp_apply, Function.comp_apply,
        swap_apply_left, swap_apply_right, real_inner_comm, add_comm (m (v ∘ swap 0 1))]
  · have hu (i : Fin 3) : ⟪(unitVec i : R3), unitVec i⟫ = 1 := by simp [unitVec]
    rw [trace_two]
    simp only [symmTwo_apply, Function.comp_def, hu, mul_one, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_add_distrib]
    simp
    ring

theorem symmTwo_of_mem {m : T 2} (hm : m ∈ solidSub 2) : symmTwo m = m := by
  ext v
  rw [symmTwo_apply, (trace_two m).mp hm.2, hm.1]
  ring

theorem preproject_of_mem {m : T k} (hm : m ∈ solidSub k) : preproject k m = m := by
  match k with
  | 0 | 1 | _ + 3 => rfl
  | 2 => exact symmTwo_of_mem hm

@[simp] theorem project_tensor (m : Solid k) : project m.tensor = m := by
  rw [project, ContinuousLinearMap.comp_apply, preproject_of_mem m.tensor_mem]
  exact (exists_retraction k).choose_spec m

theorem tensor_project {m : T k} (hm : m ∈ solidSub k) : (project m).tensor = m :=
  congrArg tensor (project_tensor ⟨m, hm⟩)

@[simp] theorem tensor_project_one (m : T 1) : (project m).tensor = m := by
  apply tensor_project
  exact ⟨fun v σ => by rw [Subsingleton.elim σ 1]; rfl, trivial⟩

theorem tensor_project_two (m : T 2) : (project m).tensor = symmTwo m :=
  congrArg tensor ((exists_retraction 2).choose_spec ⟨symmTwo m, symmTwo_mem m⟩)

theorem tensor_fromScalar (k : ℕ) (m : T k) :
    (fromScalar k m).tensor = (k.factorial : ℝ)⁻¹ • (project m).tensor :=
  rfl

end Solid

/-! ## Low-degree coefficients -/

namespace VJet

open Filter
open scoped Topology

theorem taylor_congr (d) {x} {u v : R3 → R3} (h : u =ᶠ[𝓝 x] v) :
    taylor d u x = taylor d v x :=
  funext fun i => congrArg (Solid.fromVelocity i) (h.iteratedFDeriv ℝ i).self_of_nhds

theorem potential_zero_pt (j : VJet d) : j.potential 0 = 0 := by
  rw [potential_eq_sum]
  exact Finset.sum_eq_zero (fun i _ => by simpa using (j i).eval_smul 0 0)

theorem eval_zero_pt (j : VJet d) : j.eval 0 = (j 0).grad 0 := by
  have h (i : Fin d) : (j i.succ).grad 0 = 0 := by
    simpa using (j i.succ).grad_smul 0 0
  simp only [eval_eq_sum, Fin.sum_univ_succ, h, Finset.sum_const_zero, add_zero]

theorem grad_fromVelocity_zero (m : R3 [×0]→L[ℝ] R3) (x : R3) :
    (Solid.fromVelocity 0 m).grad x = m 0 := by
  ext i
  rw [Solid.grad_eq, Solid.fromVelocity, ContinuousLinearMap.comp_apply, Solid.tensor_fromScalar]
  simp [Solid.lower_snoc, unitVec, EuclideanSpace.inner_single_right]
  rw [Subsingleton.elim (fun _ : Fin 0 => x) ![]]

theorem eval_taylor_zero_pt (v : R3 → R3) (p : R3) :
    (taylor d v p).eval 0 = v p := by
  rw [eval_zero_pt]
  change (Solid.fromVelocity 0 (iteratedFDeriv ℝ 0 v p)).grad _ = _
  rw [grad_fromVelocity_zero, iteratedFDeriv_zero_apply]

@[simp] theorem eval_constant (a x : R3) : (constant d a).eval x = a := by
  erw [constant, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, eval_single]
  exact grad_fromVelocity_zero ((continuousMultilinearCurryFin0 ℝ R3 R3).symm a) x

open scoped RealInnerProductSpace

set_option backward.isDefEq.respectTransparency false in
/-- Velocity degree one records the symmetric trace-free derivative. -/
theorem taylor_one_tensor (v : R3 → R3) (p x y : R3) :
    2 * (taylor (d + 1) v p 1).tensor ![x, y] =
      2⁻¹ * (⟪fderiv ℝ v p x, y⟫ + ⟪fderiv ℝ v p y, x⟫) -
        3⁻¹ * (coordDivergence v p * ⟪x, y⟫) := by
  let m := iteratedFDeriv ℝ 1 v p
  change 2 * (Solid.fromVelocity 1 m).tensor _ = _
  rw [Solid.fromVelocity, ContinuousLinearMap.comp_apply, Solid.tensor_fromScalar,
    Solid.tensor_project_two, smul_apply, smul_eq_mul]
  have hm (w : Fin 2 → R3) :
      Solid.lower m w = ⟪fderiv ℝ v p (w 0), w 1⟫ := by
    rw [Solid.lower_apply]
    simp [m, Fin.init]
  have ht (i : Fin 3) :
      Solid.lower m (fun _ => unitVec i) = partialDeriv i v p i := by
    rw [hm]
    simp [partialDeriv, unitVec, EuclideanSpace.inner_single_right]
  rw [Solid.symmTwo_apply]
  simp only [ht]
  simp [hm, coordDivergence]

end VJet

end SolidHarmonic

end

end OAI.Analysis.Harmonic
