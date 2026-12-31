module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Central
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Grating
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNeumann
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Kernel for DAC solution

Design and central iteration bounds.

For the central scalar model:

* Construct the grating; check saturation on a neighborhood of the Gaussian response.
* Ordinary analysis of one firing site: finite Picard iteration, sup contraction,
  aggregate error in replacing sites by trial tents.
* Ordinary analysis of the linearized kernel: truncated Neumann series.
* Bounds in powers for the kernel around a pilot. Ordinary estimates give the
  bounds on values and negligible truncation error; smoothing gives full profile caps.
* Single-site pilot in a calibration radius. Support and stability.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac

set_option autoImplicit false
open scoped Accelerate FastAdditive

/-!
## Saturation grating design

Use a holomorphic saturating polynomial with arbitrarily small Lipschitz constant on
small disks at zero and one, by iteration. Multiply by a periodic Fourier approximation
to the tent.
-/

section
namespace Grating

/-! ### Finite recipes -/

private def wave (ξ u : X 3) := Complex.exp ((ξ ⬝ᵥ u : ℝ) * Complex.I)

private def Lat (ξ : X 3) := ∀ p : Fin 3 → ℤ, wave ξ (fun j => 4 * p j) = 1

private structure Atom where
  ξ : X 3
  c : ℂ
  n : ℕ
  lat : Lat ξ
  ne : c ≠ 0

/-- Finite sum of even monomials times periodic plane waves. -/
private def Rep (f : X 3 → ℂ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → Atom),
    ∀ u z, f u z = ∑ i, wave (a i).ξ u * (a i).c * z ^ (2 * (a i).n)

private theorem wave_add (ξ η u : X 3) :
    wave (ξ + η) u = wave ξ u * wave η u := by
  rw [wave, add_dotProduct, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

private theorem wave_zero (u : X 3) : wave 0 u = 1 := by
  rw [wave, zero_dotProduct, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

variable {f g : X 3 → ℂ → ℂ}

private theorem Rep.add (hf : Rep f) (hg : Rep g) : Rep (fun u z => f u z + g u z) := by
  obtain ⟨ι, _, _, a, hf⟩ := hf
  obtain ⟨κ, _, _, b, hg⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, inferInstance, Sum.elim a b, fun u z => ?_⟩
  dsimp only
  rw [Fintype.sum_sum_type, hf, hg]
  rfl

private theorem Rep.mul (hf : Rep f) (hg : Rep g) : Rep (fun u z => f u z * g u z) := by
  obtain ⟨ι, _, _, a, hf⟩ := hf
  obtain ⟨κ, _, _, b, hg⟩ := hg
  let mul (x y : Atom) : Atom :=
    ⟨x.ξ + y.ξ, x.c * y.c, x.n + y.n,
      fun p => by rw [wave_add, x.lat, y.lat, one_mul], mul_ne_zero x.ne y.ne⟩
  refine ⟨ι × κ, inferInstance, inferInstance, fun i => mul (a i.1) (b i.2), fun u z => ?_⟩
  dsimp only
  rw [Fintype.sum_prod_type, hf, hg, Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mul]
  rw [wave_add, mul_add, pow_add]
  ring

private theorem rep_monomial {ξ : X 3} {c : ℂ} (hξ : Lat ξ) (hc : c ≠ 0) (n : ℕ) :
    Rep (fun u z => wave ξ u * c * z ^ (2 * n)) :=
  ⟨Unit, inferInstance, inferInstance, fun _ => ⟨ξ, c, n, hξ, hc⟩,
    fun _ _ => by rw [Fintype.sum_unique]⟩

private theorem wave_rep {ξ : X 3} (hξ : Lat ξ) : Rep (fun u _ => wave ξ u) := by
  simpa only [mul_zero, pow_zero, mul_one] using rep_monomial hξ one_ne_zero 0

private theorem lat_zero : Lat 0 := fun _ => wave_zero _

private theorem rep_z : Rep (fun _ z => z ^ 2) := by
  simpa only [wave_zero, one_mul, mul_one] using rep_monomial lat_zero one_ne_zero 1

private theorem rep_c (c : ℂ) : Rep (fun _ _ => c) := by
  have h (a : ℂ) (ha : a ≠ 0) : Rep (fun _ _ => a) := by
    simpa only [wave_zero, mul_zero, one_mul, pow_zero, mul_one] using rep_monomial lat_zero ha 0
  by_cases e : c = 0
  · subst c
    simpa only [add_neg_cancel] using (h _ one_ne_zero).add (h _ (neg_ne_zero.mpr one_ne_zero))
  exact h c e

private theorem Rep.pow (hf : Rep f) (n : ℕ) : Rep (fun u z => (f u z) ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using rep_c 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Multiply by the common cubic factor to obtain a grating. -/
private theorem Rep.grating (hf : Rep f) :
    ∃ g : Grating, (∀ i, Lat (g.freq i)) ∧ ∀ u z, g.eval u z = f u z * z ^ 3 := by
  obtain ⟨ι, _, _, a, hf⟩ := hf
  let e := (Fintype.equivFin ι).symm
  let g : Grating := {
    n := Fintype.card ι
    n_pos := Fintype.card_pos
    power := fun i => 2 * (a (e i)).n + 3
    coeff := fun i => (a (e i)).c
    freq := fun i => (a (e i)).ξ
    odd := fun i => ⟨(a (e i)).n + 1, by omega⟩
    power_ge := fun _ => Nat.le_add_left ..
    coeff_ne := fun i => (a (e i)).ne }
  refine ⟨g, fun i => (a (e i)).lat, fun u z => ?_⟩
  rw [eval, hf, Finset.sum_mul, ← e.sum_comp]
  simp only [g, pow_add, phase, wave, mul_assoc]

/-! ### Saturation

Iterating a polynomial with superattracting fixed points 0 and 1, staying
in the recipe class after factoring out the cubic. -/

private def step (z : ℂ) : ℂ := z ^ 3 * (5 / 2 + (-3 / 2) * z ^ 2)

private theorem rep_step (n : ℕ) :
    ∃ h : ℂ → ℂ, Rep (fun _ z => h z) ∧ (∀ z, step^[n + 1] z = h z * z ^ 3) := by
  induction n with
  | zero =>
    exact ⟨fun z => 5 / 2 + (-3 / 2) * z ^ 2, (rep_c _).add ((rep_c _).mul rep_z),
      fun z => mul_comm ..⟩
  | succ n ih =>
    obtain ⟨h, hr, he⟩ := ih
    let s (z : ℂ) := h z ^ 2 * (z ^ 2) ^ 3
    have hs : Rep (fun _ z => s z) := (hr.pow _).mul (rep_z.pow _)
    refine ⟨fun z => h z * s z * (5 / 2 + (-3 / 2) * s z),
      (hr.mul hs).mul ((rep_c _).add ((rep_c _).mul hs)), fun z => ?_⟩
    rw [Function.iterate_succ_apply', step, he]
    unfold s
    ring

open Metric

private theorem fixed {a : ℂ} (ha : a = 0 ∨ a = 1) : step a = a := by
  rcases ha with rfl | rfl <;> norm_num [step]

private theorem derivative {a : ℂ} (ha : a = 0 ∨ a = 1) (z : ℂ) :
    HasDerivAt step (15 / 2 * z * (1 + z) * (z - a) * (1 - a - z)) z := by
  unfold step
  refine ((hasDerivAt_pow 3 z).fun_mul
    (((hasDerivAt_pow 2 z).const_mul (-3 / 2)).const_add (5 / 2))).congr_deriv ?_
  push_cast
  rcases ha with rfl | rfl <;> ring

private theorem step_close {a z w : ℂ} (ha : a = 0 ∨ a = 1)
    (hz : z ∈ closedBall a 0.01) (hw : w ∈ closedBall a 0.01) :
    ‖step z - step w‖ ≤ (1 / 2) * ‖z - w‖ := by
  refine (convex_closedBall ..).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (derivative ha x).differentiableAt) ?_ hw hz
  intro x hx
  rw [(derivative ha x).deriv]
  have h₁ : ‖x - a‖ ≤ 0.01 := by rwa [← dist_eq_norm]
  have ha₁ : ‖a‖ ≤ 1 := by rcases ha with rfl | rfl <;> norm_num
  have ha₂ : ‖1 - a‖ ≤ 1 := by rcases ha with rfl | rfl <;> norm_num
  have hx₁ := (norm_le_norm_sub_add x a).trans (add_le_add h₁ ha₁)
  have hx₂ := norm_add_le_of_le norm_one.le hx₁
  have hx₃ := norm_sub_le_of_le ha₂ hx₁
  have hc : ‖(15 / 2 : ℂ)‖ ≤ 15 / 2 := by norm_num
  have h := norm_mul_le_of_le (norm_mul_le_of_le hc hx₁) hx₂
  exact (norm_mul_le_of_le (norm_mul_le_of_le h h₁) hx₃).trans (by norm_num)

private theorem it_close {a z w : ℂ} (ha : a = 0 ∨ a = 1)
    (hz : z ∈ closedBall a 0.01) (hw : w ∈ closedBall a 0.01) (n : ℕ) :
    ‖step^[n] z - step^[n] w‖ ≤ (1 / 2) ^ n * ‖z - w‖ := by
  have maps {x : ℂ} (hx : x ∈ closedBall a 0.01) : step x ∈ closedBall a 0.01 := by
    have h := step_close ha hx (mem_closedBall_self (by norm_num))
    rw [fixed ha, ← dist_eq_norm, ← dist_eq_norm] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hx (by norm_num)).trans (by norm_num))
  induction n generalizing z w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    exact (ih (maps hz) (maps hw)).trans
      (mul_le_mul_of_nonneg_left (step_close ha hz hw) (by positivity))

private theorem it_lip (n : ℕ) : ∃ C > 0, ∀ z ∈ closedBall (0 : ℂ) 2,
    ∀ w ∈ closedBall (0 : ℂ) 2, ‖step^[n] z - step^[n] w‖ ≤ C * ‖z - w‖ := by
  have h : ContDiff ℝ 1 (step^[n]) := by
    induction n with
    | zero => exact contDiff_id
    | succ n ih => exact ih.comp (by unfold step; fun_prop)
  obtain ⟨C, hC⟩ := h.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall ..) (isCompact_closedBall (0 : ℂ) 2)
  refine ⟨C + 1, by positivity, fun z hz w hw => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact (hC.dist_le_mul z hz w hw).trans (by gcongr; simp)

/-! ### Spatial modulation

Stone-Weierstrass in the cosine coordinates for approximating the periodized tent. -/

open Real (pi)

private theorem rep_cos (i : Fin 3) :
    Rep (fun u _ => (Real.cos (pi / 2 * u i) : ℂ)) := by
  let ξ : X 3 := Pi.single i (pi / 2)
  have h : Lat ξ := by
    intro p
    rw [wave, single_dotProduct, ← Complex.exp_int_mul_two_pi_mul_I (p i)]
    push_cast
    congr 1
    ring
  have h' : Lat (-ξ) := by
    intro p
    have e := wave_add (-ξ) ξ (fun j => 4 * (p j : ℝ))
    rw [neg_add_cancel, wave_zero, h, mul_one] at e
    exact e.symm
  have e (u : X 3) : (Real.cos (pi / 2 * u i) : ℂ) = (wave ξ u + wave (-ξ) u) * 2⁻¹ := by
    unfold wave ξ
    rw [neg_dotProduct, single_dotProduct, Complex.ofReal_cos, Complex.cos,
      Complex.ofReal_neg, div_eq_mul_inv]
  simp only [e]
  exact ((wave_rep h).add (wave_rep h')).mul (rep_c _)

public theorem continuous_tent : Continuous tent := by unfold tent; fun_prop

public theorem tent_mem (x : ℝ) : tent x ∈ Set.Icc (0 : ℝ) 100 := by
  constructor
  · exact mul_nonneg (by norm_num) (le_max_right ..)
  · unfold tent
    have h : max (1 - 100 * |x|) 0 ≤ 1 :=
      max_le (sub_le_self _ (by positivity)) zero_le_one
    linarith only [h]

public theorem tent_zero {x : ℝ} (hx : 0.01 ≤ |x|) : tent x = 0 := by
  rw [tent, max_eq_right (by linarith only [hx]), mul_zero]

public theorem continuous_bump : Continuous bump :=
  continuous_finsetProd _ fun _ _ => continuous_tent.comp (continuous_apply _)

public theorem bump_mem (x : X 3) : bump x ∈ Set.Icc (0 : ℝ) (100 ^ 3) := by
  constructor
  · exact Finset.prod_nonneg (fun _ _ => (tent_mem _).1)
  · have he : (100 : ℝ) ^ 3 = ∏ _i : Fin 3, (100 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [he]
    exact Finset.prod_le_prod₀ (fun _ _ => (tent_mem _).1) (fun _ _ => (tent_mem _).2)

public theorem bump_zero {x : X 3} (hx : 0.01 < ‖x‖) : bump x = 0 := by
  rw [← not_le, pi_norm_le_iff_of_nonneg (by norm_num)] at hx
  obtain ⟨i, hi⟩ := not_forall.mp hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (tent_zero (not_le.mp hi).le)

private def unfoldCos (y : ℝ) := Real.arccos y / (pi / 2)

private theorem target_eq {x : ℝ} (hx : |x| ≤ 3) :
    tent (unfoldCos (Real.cos (pi / 2 * x))) = tent x := by
  have hp : 0 < pi / 2 := half_pos Real.pi_pos
  have core (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 2) :
      tent (unfoldCos (Real.cos (pi / 2 * y))) = tent y := by
    have he : pi / 2 * y ≤ pi :=
      (mul_le_mul_of_nonneg_left hy' hp.le).trans (div_mul_cancel₀ _ (by norm_num)).le
    rw [unfoldCos, Real.arccos_cos (mul_nonneg hp.le hy) he, mul_div_cancel_left₀ _ hp.ne']
  rw [← Real.cos_abs, abs_mul, abs_of_pos hp]
  rcases le_total |x| 2 with h | h
  · rw [core _ (abs_nonneg _) h, tent, tent, abs_abs]
  · have h₀ : 1 ≤ 4 - |x| := by linarith only [hx]
    have h₁ : 4 - |x| ≤ 2 := by linarith only [h]
    rw [← Real.cos_two_pi_sub, show 2 * pi - pi / 2 * |x| = pi / 2 * (4 - |x|) by ring,
      core _ (zero_le_one.trans h₀) h₁, tent_zero, tent_zero]
    · linarith only [h]
    · exact (show 0.01 ≤ 4 - |x| by linarith only [h₀]).trans (le_abs_self _)

open ContinuousMap in
/-- Periodic wave sum approximating the bump on the cube of radius 3. -/
private theorem approx {ε : ℝ} (hε : 0 < ε) :
    ∃ F : X 3 → ℝ, Rep (fun u _ => (F u : ℂ)) ∧
      (∀ u, |F u| ≤ 101 ^ 3) ∧ ∀ u, ‖u‖ ≤ 3 → |F u - bump u| ≤ ε := by
  -- Use the cosine coordinates w. The bump on our cube pulls back
  -- from a continuous function G of these coordinates.
  let w (u : X 3) : X 3 := fun i => Real.cos (pi / 2 * u i)
  have hw (u : X 3) : w u ∈ closedBall (0 : X 3) 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => Real.abs_cos_le_one _
  let G : C(X 3, ℝ) :=
    ⟨fun y => bump (unfoldCos ∘ y),
      continuous_bump.comp (by unfold unfoldCos; fun_prop)⟩
  have he (u : X 3) (hu : ‖u‖ ≤ 3) : G (w u) = bump u :=
    Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ =>
      target_eq ((norm_le_pi_norm u i).trans hu)
  -- Approximate G in the algebra of functions represented in these coordinates.
  let A : Subalgebra ℝ C(X 3, ℝ) := {
    carrier := {f | Rep (fun u _ => f (w u))}
    add_mem' := by
      simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply, Complex.ofReal_add]
      exact Rep.add
    mul_mem' := by
      simp only [Set.mem_ofPred_eq, ContinuousMap.mul_apply, Complex.ofReal_mul]
      exact Rep.mul
    algebraMap_mem' := fun x => rep_c x }
  have hA : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact ⟨_, ⟨⟨_, continuous_apply i⟩, rep_cos i, rfl⟩, hi⟩
  obtain ⟨f, hf, h⟩ := exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    hA G (isCompact_closedBall 0 1) (lt_min hε zero_lt_one)
  refine ⟨_, hf, fun u => ?_, fun u hu => ?_⟩
  · have h₁ := (h _ (hw u)).le.trans (min_le_right ..)
    have hG : G (w u) ∈ Set.Icc (0 : ℝ) (100 ^ 3) := bump_mem (unfoldCos ∘ w u)
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add h₁ ((Real.norm_of_nonneg hG.1).le.trans hG.2)).trans (by norm_num))
  · rw [← he u hu]
    exact (h _ (hw u)).le.trans (min_le_left ..)

/-! ### Conclusion of the grating design

First choose the saturation to get a small overall Lipschitz constant on the disks at
0 and 1 (using just a uniform bound for the modulation). Then choose the
accuracy of the spatial modulation so it is very small in the transition
zone away from the bump, absorbing even the large Lipschitz constant on a
bigger disk.
-/

private theorem design : ∃ g : Grating, g.Good := by
  let r : ℝ := 10 ^ (-7 : ℤ)
  have hr : 0 < r := zpow_pos (by norm_num) _
  obtain ⟨n, hn'⟩ : ∃ n : ℕ, 101 ^ 3 * (1 / 2) ^ (n + 1) ≤ r := ⟨50, by norm_num [r]⟩
  obtain ⟨C, hC, lip⟩ := it_lip (n + 1)
  obtain ⟨F, hF, hb, he⟩ := approx (lt_min (div_pos hr hC)
    (zpow_pos (by norm_num : (0 : ℝ) < 10) (-8)))
  obtain ⟨f, h, hi⟩ := rep_step n
  obtain ⟨g, hg, heval⟩ := (hF.mul h).grating
  have e (u : X 3) (z : ℂ) : g.eval u z = (F u : ℂ) * step^[n + 1] z := by
    rw [heval, hi]
    exact mul_assoc ..
  refine ⟨g, hg, ?_, ?_⟩
  · intro u hu
    have hi₁ : step^[n + 1] 1 = 1 := Function.IsFixedPt.iterate (fixed (.inr rfl)) _
    rw [e, hi₁, mul_one, ← Complex.ofReal_sub, Complex.norm_real]
    exact (he u (hu.trans (by norm_num))).trans (min_le_right ..)
  intro u z w hz hw
  rw [e, e, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  change _ ≤ r * ‖z - w‖
  have applyLip (L : ℝ) (hl : |F u| * L ≤ r)
      (h : ‖step^[n + 1] z - step^[n + 1] w‖ ≤ L * ‖z - w‖) :
      |F u| * ‖step^[n + 1] z - step^[n + 1] w‖ ≤ r * ‖z - w‖ := by
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)
  have near := applyLip _ ((mul_le_mul_of_nonneg_right (hb u) (by positivity)).trans hn')
  unfold Region at hz hw
  split_ifs at hz hw with h₀ h₁
  · exact near (it_close (.inr rfl) hz hw _)
  · refine applyLip C ?_ (lip z hz w hw)
    have h := he u h₁
    rw [bump_zero (not_le.mp h₀), sub_zero] at h
    exact (le_div_iff₀ hC).mp (h.trans (min_le_left ..))
  · exact near (it_close (.inl rfl) hz hw _)

/-- Our fixed grating recipe satisfies the specification. -/
public theorem good : grating.Good := Classical.epsilon_spec design

end Grating
end

/-!
## Calibration

One trial tent bump, after the first central blur, is fit to fire the grating.
Here we deduce the ordinary contraction and gain constants from Gaussian calibration.
-/

section
open scoped Price

open Grating Metric MeasureTheory
open Real (pi)

@[expose] public section
variable [Epoch] [Cur]

/-- Unit displacement relative to a site. -/
def rel (c x : X 3) : X 3 := σ⁻¹ • (x - c)

/-- The single-site trial. -/
def trial (c : X 3) : Scalar := fun x => bump (rel c x)

theorem trial_cont (c : X 3) : Continuous (trial c) :=
  Complex.continuous_ofReal.comp (continuous_bump.comp
    (by unfold rel; fun_prop))

theorem trial_bd (c x : X 3) : ‖trial c x‖ ≤ 100 ^ 3 := by
  rw [trial, Complex.norm_real, Real.norm_of_nonneg (bump_mem _).1]
  exact (bump_mem _).2

theorem trial_off {c x : X 3} (h : 0.01 * σ < dist x c) : trial c x = 0 := by
  have h' : 0.01 < ‖rel c x‖ := by
    rw [rel, norm_smul, norm_inv, Real.norm_of_nonneg σ_pos.le, ← dist_eq_norm]
    exact (lt_inv_mul_iff₀ σ_pos).mpr (by rwa [mul_comm])
  rw [trial, bump_zero h', Complex.ofReal_zero]

namespace Central

/-- Pointwise feedback polynomial, applied to the pre-smoothed signal. -/
def poly (S : Central) (c x : X 3) (z : ℂ) : ℂ :=
  ∑ j, grate j (x - c) * (S.coeff j x * z ^ grating.power j)

def disk (S : Central) (c x : X 3) : Set ℂ :=
  closedBall (S.pre (trial c) x) 0.0003

/-- Successful calibration at the observation point, for any site center.
Small Lipschitz constant on a disk about pre-smoothed trial; error bound
also gains when signal is small. -/
structure Check (S : Central) (x : X 3) : Prop where
  bound (c : X 3) (z : ℂ) : z ∈ S.disk c x → ‖z‖ ≤ 2
  lip (c : X 3) (z w : ℂ) : z ∈ S.disk c x → w ∈ S.disk c x →
    ‖S.poly c x z - S.poly c x w‖ ≤ 1 / 4 * ‖z - w‖
  gain (c : X 3) (z : ℂ) : z ∈ S.disk c x →
    ‖S.poly c x z - trial c x‖ ≤ 0.00001 * ‖z‖

end Central
end

public theorem gauss_one (w : ℝ) : gauss w 1 = 1 := by
  have e (i : Fin 3) : axisBlur w i 1 = 1 := by
    funext x
    simp only [axisBlur, Pi.one_apply]
    rw [integral_smul_const, integral_gaussian, div_self Real.pi_pos.ne', Real.sqrt_one, one_smul]
  rw [gauss, e, e, e]

/-- Partition of unity across a fine cell. -/
public theorem tent_add {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 0.01) :
    tent x + tent (x - 0.01) = 100 := by
  unfold tent
  price

open intervalIntegral in
private theorem tent_int : ∫ x : ℝ, tent x = 1 := by
  have hc : Continuous (fun x => tent (x - 0.01)) := continuous_tent.comp (by fun_prop)
  have h := integral_comp_sub_right (a := 0) (b := 0.01) tent 0.01
  rw [zero_sub, sub_self] at h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-0.01) 0.01),
    ← integral_of_le (by norm_num), ← integral_add_adjacent_intervals
      (continuous_tent.intervalIntegrable _ 0) (continuous_tent.intervalIntegrable ..),
    add_comm, ← h, ← intervalIntegral.integral_add (continuous_tent.intervalIntegrable ..)
      (hc.intervalIntegrable ..)]
  · refine (integral_congr (g := fun _ => 100) ?_).trans ?_
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact tent_add hx.1 hx.2
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
  · intro x hx
    apply tent_zero
    by_contra! hlt
    exact hx ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩

private def G (t : ℝ) := Real.exp (-pi * t ^ 2)

private theorem G_le (t : ℝ) : G t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg t))

private def response (x : ℝ) : ℝ := ∫ t, G t * tent (x + t)

/-- Gaussian response as a weighted average against the tent. -/
private theorem response_range {x a b : ℝ}
    (h : ∀ t : ℝ, |x + t| < 0.01 → G t ∈ Set.Icc a b) :
    response x ∈ Set.Icc a b := by
  have hm : ∫ t, tent (x + t) = 1 := by rw [integral_add_left_eq_self, tent_int]
  have hi : Integrable (fun t => tent (x + t)) := by
    by_contra hn
    exact one_ne_zero (hm.symm.trans (integral_undef hn))
  have hp (t : ℝ) : G t * tent (x + t) ∈ Set.Icc (a * tent (x + t)) (b * tent (x + t)) := by
    rcases lt_or_ge |x + t| 0.01 with ht | ht
    · exact ⟨mul_le_mul_of_nonneg_right (h _ ht).1 (tent_mem _).1,
        mul_le_mul_of_nonneg_right (h _ ht).2 (tent_mem _).1⟩
    rw [tent_zero ht, mul_zero, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hj : Integrable (fun t => G t * tent (x + t)) := by
    have hc : Continuous G := by unfold G; fun_prop
    refine hi.bdd_mul (c := 1) hc.aestronglyMeasurable (.of_forall fun t => ?_)
    rw [G, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact G_le _
  have hl := integral_mono (hi.const_mul a) hj (fun t => (hp t).1)
  have hu := integral_mono hj (hi.const_mul b) (fun t => (hp t).2)
  rw [integral_const_mul, hm, mul_one] at hl hu
  exact ⟨hl, hu⟩

private theorem response_mem (x : ℝ) : response x ∈ Set.Icc (0 : ℝ) 1 :=
  response_range (fun t _ => ⟨(Real.exp_pos _).le, G_le t⟩)

private theorem response_near {x : ℝ} (hx : |x| ≤ 0.01) : 0.998 ≤ response x := by
  refine (response_range (b := 1) ?_).1
  intro t ht
  refine ⟨le_trans ?_ (Real.add_one_le_exp _), G_le t⟩
  have ht' : |t| ≤ 0.02 := by price
  price only [ht', Real.pi_le_four]

private theorem response_far {x : ℝ} (hx : 3 < |x|) : response x ≤ 0.006 := by
  refine (response_range (a := 0) ?_).2
  intro t ht
  refine ⟨(Real.exp_pos _).le, ?_⟩
  have ht' : 2 ≤ |t| := by price
  unfold G
  rw [neg_mul, Real.exp_neg]
  apply (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
  calc
    _ ≤ (1 + 1) ^ 8 := by norm_num
    _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by price only [ht', Real.two_le_pi])

/-! ### Product response -/

section
variable [Epoch] [Cur]

private def factor (s : Finset (Fin 3)) (i : Fin 3) : ℝ → ℝ :=
  if i ∈ s then response else tent

private def tensor (s : Finset (Fin 3)) (c : X 3) : Scalar :=
  fun x => ((∏ i, factor s i (rel c x i) : ℝ) : ℂ)

private theorem rel_coord (c x : X 3) (i j : Fin 3) (t : ℝ) :
    rel c (x + (σ * t) • axis (X 3) i) j = rel c x j + if j = i then t else 0 := by
  unfold rel
  rw [add_sub_right_comm, smul_add, smul_smul, inv_mul_cancel_left₀ σ_pos.ne',
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, axis_apply]
  split
  · rw [smul_eq_mul t, mul_one]
  rw [smul_zero]

private theorem axis_tensor (c : X 3) (i : Fin 3) (s : Finset (Fin 3)) (hi : i ∉ s) :
    axisBlur σ i (tensor s c) = tensor (insert i s) c := by
  funext x
  unfold axisBlur tensor
  rw [← Finset.mul_prod_erase _ (fun j => factor (insert i s) j (rel c x j)) (Finset.mem_univ i),
    show factor (insert i s) i = response from ite_eq_left (Finset.mem_insert_self ..), response,
    ← integral_mul_const, ← integral_complex_ofReal]
  congr 1
  funext t
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), rel_coord, ite_eq_left rfl,
    show factor s i = tent from ite_eq_right hi, Complex.real_smul, ← Complex.ofReal_mul,
    mul_assoc, G]
  congr 3
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hji := (Finset.mem_erase.mp hj).1
  rw [rel_coord, ite_eq_right hji, add_zero]
  simp only [factor, Finset.mem_insert, hji, false_or]

private def resp3 (u : X 3) := ∏ i, response (u i)

private theorem gauss_trial (c x : X 3) :
    gauss σ (trial c) x = resp3 (rel c x) := by
  have e : trial c = tensor ∅ c := by
    funext y
    simp only [trial, bump, tensor, factor, Finset.notMem_empty, ite_false]
  rw [gauss, e, axis_tensor _ _ _ (by decide), axis_tensor _ _ _ (by decide),
    axis_tensor _ _ _ (by decide),
    show insert (1 : Fin 3) (insert (0 : Fin 3) (insert (2 : Fin 3) (∅ : Finset (Fin 3)))) =
      Finset.univ from by decide]
  simp only [tensor, factor, Finset.mem_univ, ite_true, resp3]

end

private theorem resp3_mem (u : X 3) : resp3 u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (response_mem _).1,
    Finset.prod_le_one₀ (fun _ _ => (response_mem _).1) (fun _ _ => (response_mem _).2)⟩

private theorem resp3_near {u : X 3} (hu : ‖u‖ ≤ 0.01) : 0.994 ≤ resp3 u := by
  have h (i : Fin 3) : 0.998 ≤ response (u i) :=
    response_near ((norm_le_pi_norm _ i).trans hu)
  have he := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => by norm_num) (fun i _ => h i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  exact le_trans (by norm_num) he

private theorem resp3_far {u : X 3} (hu : 3 < ‖u‖) : resp3 u ≤ 0.006 := by
  rw [← not_le, pi_norm_le_iff_of_nonneg (by norm_num)] at hu
  obtain ⟨i, hi⟩ := not_forall.mp hu
  rw [resp3, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine le_trans ?_ (response_far (x := u i) (not_le.mp hi))
  exact mul_le_of_le_one_right (response_mem _).1 (Finset.prod_le_one₀
    (fun _ _ => (response_mem _).1) (fun _ _ => (response_mem _).2))

private theorem region_of_near {u : X 3} {z : ℂ} (h : dist z (resp3 u) ≤ 0.001) :
    ‖z‖ ≤ 2 ∧ z ∈ Region u := by
  obtain ⟨hl, hu⟩ := resp3_mem u
  have hb := add_le_add h (Complex.norm_of_nonneg hl).le
  rw [dist_eq_norm] at hb
  have hz := (norm_le_norm_sub_add _ _).trans hb
  have hz' : ‖z‖ ≤ 2 := by price only [hz, hu]
  refine ⟨hz', ?_⟩
  unfold Region
  split_ifs with h₀ h₁
  · refine (dist_triangle z (resp3 u : ℂ) 1).trans ?_
    rw [← Complex.ofReal_one, Complex.isometry_ofReal.dist_eq, Real.dist_eq]
    price only [resp3_near h₀, h, hu]
  · exact mem_closedBall_zero_iff.mpr hz'
  · apply mem_closedBall_zero_iff.mpr
    price only [hz, resp3_far (not_le.mp h₁)]

private theorem eval_zero (u : X 3) : grating.eval u 0 = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [zero_pow (ne_of_gt (lt_of_lt_of_le (by decide) (grating.power_ge j))), mul_zero]

private theorem eval_gain {u : X 3} {z : ℂ} (hz : z ∈ Region u) :
    ‖grating.eval u z - bump u‖ ≤ 0.000001 * ‖z‖ := by
  by_cases hu : ‖u‖ ≤ 0.01
  · have h₁ : (1 : ℂ) ∈ Region u := by
      rw [Region, ite_eq_left hu]
      exact mem_closedBall_self (by norm_num)
    have he := good.gain u z 1 hz h₁
    rw [Region, ite_eq_left hu, mem_closedBall, dist_eq_norm] at hz
    have h₂ := norm_sub_norm_le 1 z
    rw [norm_one, norm_sub_rev] at h₂
    refine (norm_sub_le_norm_sub_add_norm_sub _ (grating.eval u 1) _).trans
      ((add_le_add he (good.peak u hu)).trans ?_)
    norm_num
    linarith only [hz, h₂]
  · rw [bump_zero (not_le.mp hu), Complex.ofReal_zero, ← eval_zero u]
    have h₀ : (0 : ℂ) ∈ Region u := by
      rw [Region, ite_eq_right hu]
      split <;> exact mem_closedBall_self (by norm_num)
    refine (good.gain u z 0 hz h₀).trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)

/-! ### Coefficient perturbation -/

private def cost (n : ℕ) : ℝ := n * 2 ^ (n - 1)

private theorem pow_lip {z w : ℂ} (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 2) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ cost n * ‖z - w‖ := by
  refine (convex_closedBall (0 : ℂ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => z ^ n) (fun x _ => (hasDerivAt_pow n x).hasDerivWithinAt) ?_
    (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hz)
  intro x hx
  rw [norm_mul, Complex.norm_natCast, norm_pow, cost]
  gcongr
  exact mem_closedBall_zero_iff.mp hx

variable [Epoch]

namespace Central

public theorem grate_norm [Cur] (j : Fin grating.n) (y : X 3) :
    ‖grate j y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

public theorem poly_zero [Cur] (S : Central) (c x : X 3) :
    S.poly c x 0 = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [zero_pow (ne_of_gt (lt_of_lt_of_le (by decide) (grating.power_ge j))),
    mul_zero, mul_zero]

private def coeffError (z : Fin grating.n → ℂ) : ℝ :=
  ∑ j, ‖z j - grating.coeff j‖ * cost (grating.power j)

private def err (S : Central) (x : X 3) := coeffError (fun j => S.coeff j x)

private theorem perturb [Cur] (S : Central) (c x : X 3)
    {z w : ℂ} (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 2) :
    ‖(S.poly c x z - S.poly c x w) -
      (grating.eval (rel c x) z - grating.eval (rel c x) w)‖ ≤ err S x * ‖z - w‖ := by
  unfold poly eval err coeffError
  rw [Finset.sum_mul]
  simp only [← Finset.sum_sub_distrib]
  refine norm_sum_le_of_le _ (fun j _ => ?_)
  rw [show grating.phase j (rel c x) = grate j (x - c) by rfl, mul_assoc, mul_assoc]
  simp only [← mul_sub, ← sub_mul]
  rw [norm_mul, grate_norm, one_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_lip hz hw _) (norm_nonneg _)

private theorem check_of [Cur] (S : Central) (x : X 3)
    (he : err S x ≤ 0.000001)
    (hp : ∀ c, dist (S.pre (trial c) x) (gauss σ (trial c) x) ≤ 0.0005) :
    Check S x := by
  have h (c z) (hz : z ∈ S.disk c x) : ‖z‖ ≤ 2 ∧ z ∈ Region (rel c x) := by
    apply region_of_near
    rw [← gauss_trial]
    exact (dist_triangle _ _ _).trans ((add_le_add hz (hp c)).trans (by norm_num))
  refine ⟨fun c z hz => (h c z hz).1, ?_, ?_⟩
  · intro c z w hz hw
    have h₁ := perturb S c x (h c z hz).1 (h c w hw).1
    have h₂ := good.gain _ z w (h c z hz).2 (h c w hw).2
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      ((add_le_add_left he _).trans (by norm_num)) (norm_nonneg _)
  · intro c z hz
    have h₁ := perturb S c x (w := 0) (h c z hz).1 (by norm_num)
    rw [poly_zero, eval_zero, sub_zero, sub_zero, sub_zero] at h₁
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add h₁ (eval_gain (h c z hz).2)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      ((add_le_add_left he _).trans (by norm_num)) (norm_nonneg _)

/-- Calibration everywhere infinitesimal. -/
public theorem Good.check {S : ℋ Central} (h : Good S) {x : ℋ (X 3)} (hx : Cv x 0) :
    Ev (Check S x) := by
  have he : Cv (err S x) 0 := by
    have hc : Cv (fun j => S.coeff j x) grating.coeff :=
      tendsto_pi_nhds.mpr (fun j => h.coeff_near j x hx)
    have hf : Continuous coeffError := by unfold coeffError; fun_prop
    have hz : coeffError grating.coeff = 0 := by simp [coeffError]
    rw [← hz]
    exact hc.post hf.continuousAt
  have hb := he.ev (ge_mem_nhds (by norm_num : (0 : ℝ) < 0.000001))
  have hp : Ev (∀ c, dist (S.pre (trial c) x) (gauss σ (trial c) x) ≤ 0.0005) := by
    refine Ev.forall_iff.mpr (fun c => ?_)
    have hc := h.pre.near x (trial c) hx (Ev.all (trial_cont c)) ⟨_, Ev.all (trial_bd c)⟩
    simp only [dist_eq_norm, ← mem_closedBall_zero_iff]
    exact hc.ev (closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 0.0005))
  evt [hb, hp]
  exact check_of S x hb hp

end Central
end

/-!
## The central dot: ordinary analysis

A finite-depth Picard solution works: the contraction is strong in the
ordinary sup norm. Exact reach supports the iterates on a small halo.

We also give ordinary sum control on dense dot families. We need the
aggregate error from replacing iterates by trials to be small at each
point; for this the calibration has some extra precision, allowing
relative bounds where signals are tiny.
-/

@[expose] public section
section

variable [Epoch]

/-- Picard and Neumann iteration depth. -/
abbrev rounds : ℋ ℕ := Ep.K.slowSteps + 1

def width [Cur] (L : ℝ) (n : ℕ) : ℝ := 0.01 * σ + n * L

/-- Supported within radius `r` of a center `c`. -/
def Around (c : X 3) (r : ℝ) (f : Scalar) : Prop :=
  ∀ x, r < dist x c → f x = 0

/-- Bounded linear smoother in the ordinary sense. -/
structure Tame (L : Scalar →ₗ[ℂ] Scalar) : Prop where
  cont (f : Scalar) (b : ℝ) : Continuous f → (∀ x, ‖f x‖ ≤ b) → Continuous (L f)
  bound (f : Scalar) (b : ℝ) : Continuous f → (∀ x, ‖f x‖ ≤ b) → ∀ x, ‖L f x‖ ≤ 2 * b

def LocalTo (L : Scalar →ₗ[ℂ] Scalar) (r : ℝ) : Prop :=
  ∀ f g x, (∀ y, dist y x ≤ r → f y = g y) → L f x = L g x

section
omit [Epoch]

variable {c : X 3} {r r' : ℝ} {f : Scalar} {L : Scalar →ₗ[ℂ] Scalar}

theorem Around.mono (h : Around c r f) (hle : r ≤ r') : Around c r' f :=
  fun x hx => h x (lt_of_le_of_lt hle hx)

theorem LocalTo.around (h : LocalTo L r') (hf : Around c r f) :
    Around c (r + r') (L f) := by
  intro x hx
  rw [h f 0, map_zero, Pi.zero_apply]
  intro y hy
  rw [dist_comm] at hy
  exact hf y (by linarith only [dist_triangle x y c, hy, hx])

/-- The scalar bound extends to pointwise sums of norms: align the output phases first. -/
theorem Tame.sum (h : Tame L) {ι : Type} (s : Finset ι) (g : ι → Scalar) {b : ℝ}
    (hg : ∀ i ∈ s, Continuous (g i)) (hb : ∀ x, ∑ i ∈ s, ‖g i x‖ ≤ b) (x : X 3) :
    ∑ i ∈ s, ‖L (g i) x‖ ≤ 2 * b := by
  choose a ha he using fun i => RCLike.exists_norm_eq_mul_self (L (g i) x)
  have hf : Continuous (∑ i ∈ s, a i • g i) := by
    rw [Finset.sum_fn]
    exact continuous_finsetSum _ fun i hi => (hg i hi).const_smul _
  have hf' (y) : ‖(∑ i ∈ s, a i • g i) y‖ ≤ b := by
    rw [Finset.sum_apply]
    refine (norm_sum_le_of_le _ (fun i _ => ?_)).trans (hb y)
    rw [Pi.smul_apply, norm_smul, ha, one_mul]
  have hl := h.bound _ _ hf hf' x
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← he] at hl
  rw [← RCLike.ofReal_sum, RCLike.norm_ofReal] at hl
  exact (le_abs_self _).trans hl

end

namespace Central

variable [Cur]

/-- Single-level conditions: calibration in radius 3r, smoother reach L so small
that the final site is supported within r of its center, coarse bounds and continuity. -/
structure Micro (S : Central) (r L : ℝ) : Prop where
  length : 0 ≤ L
  small : width L rounds ≤ r
  reach : LocalTo S.pre L
  tame : Tame S.pre
  coeff (j) : Continuous (S.coeff j)
  calibrated (x : X 3) : ‖x‖ ≤ 3 * r → S.Check x

def picard (S : Central) (c : X 3) : ℕ → Scalar
  | 0 => trial c
  | n + 1 => S.ret c (picard S c n)

/-- Single-site pilot value: approximately fixed point for return centered at c. -/
def site (S : Central) (c : X 3) : Scalar := picard S c rounds

/-- Derivative of the grating nonlinearity. -/
def dpoly (S : Central) (c x : X 3) (z : ℂ) : ℂ :=
  ∑ j, grate j (x - c) * (S.coeff j x * ((grating.power j : ℂ) * z ^ (grating.power j - 1)))

theorem ret_eq (S : Central) (c : X 3) (f : Scalar) (x : X 3) :
    S.ret c f x = S.poly c x (S.pre f x) := rfl

theorem dpoly_zero (S : Central) (c x : X 3) :
    S.dpoly c x 0 = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have h := grating.power_ge j
  rw [zero_pow (by omega), mul_zero, mul_zero, mul_zero]

private theorem poly_deriv (S : Central) (c x : X 3) (z : ℂ) :
    HasDerivAt (S.poly c x) (S.dpoly c x z) z := by
  unfold poly dpoly
  refine HasDerivAt.fun_sum (fun j _ => ?_)
  exact ((hasDerivAt_pow (grating.power j) z).const_mul (S.coeff j x)).const_mul _

theorem grate_cont (j : Fin grating.n) : Continuous (grate j) := by
  unfold grate Grating.phase dotProduct
  fun_prop

namespace Micro

variable {S : Central} {r L : ℝ} {c : X 3} {f g : Scalar}

theorem width_le (h : Micro S r L) {n : ℕ} (hn : n ≤ rounds) : width L n ≤ r :=
  (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) h.length) _).trans h.small

/-- Ordinary iteration domain about single trial. -/
structure Admissible (c : X 3) (r : ℝ) (f : Scalar) : Prop where
  cont : Continuous f
  near (x) : ‖f x - trial c x‖ ≤ 0.0001
  loc : Around c r f

theorem Admissible.bound (hf : Admissible c r f) (x) : ‖f x‖ ≤ 100 ^ 3 + 1 :=
  (norm_le_norm_sub_add _ _).trans ((add_le_add (hf.near x) (trial_bd c x)).trans (by norm_num))

private theorem trial_loc : Around c (width L 0) (trial c) := by
  rw [width, Nat.cast_zero, zero_mul, add_zero]
  exact fun _ => trial_off

section
variable (h : Micro S r L)
include h

theorem picard_loc (n : ℕ) : Around c (width L n) (S.picard c n) := by
  induction n with
  | zero => exact trial_loc
  | succ n ih =>
    rw [picard, width, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    intro x hx
    rw [ret_eq, h.reach.around ih x hx, poly_zero]

private theorem pre_mem_lt (hf : Admissible c r f) (x) :
    dist (S.pre f x) (S.pre (trial c) x) < 0.0003 := by
  rw [dist_eq_norm, ← Pi.sub_apply, ← map_sub]
  exact lt_of_le_of_lt (h.tame.bound _ _ (hf.cont.sub (trial_cont _)) hf.near x) (by norm_num)

private theorem pre_mem (hf : Admissible c r f) (x) :
    S.pre f x ∈ S.disk c x := (h.pre_mem_lt hf x).le

variable (hc : ‖c‖ ≤ r)
include hc

/-- For admissible signals, the pre-smoothed values vanish outside the calibrated region. -/
private theorem check_or_off (x : X 3) :
    S.Check x ∨ trial c x = 0 ∧ ∀ {f}, Admissible c r f → S.pre f x = 0 := by
  rcases le_or_gt ‖x‖ (3 * r) with hx | hx
  · exact .inl (h.calibrated x hx)
  have hl : L ≤ r := by
    have hn := h.width_le (show 1 ≤ rounds from Nat.succ_pos _)
    rw [width, Nat.cast_one, one_mul] at hn
    exact (le_add_of_nonneg_left (mul_nonneg (by norm_num) σ_pos.le)).trans hn
  have hd : r + L < dist x c := by
    rw [dist_eq_norm]
    linarith only [hc, hx, hl, norm_le_norm_sub_add x c]
  have hw := (h.width_le (Nat.zero_le _)).trans (le_add_of_nonneg_right h.length)
  exact .inr ⟨trial_loc x (hw.trans_lt hd), fun hf => h.reach.around hf.loc x hd⟩

private theorem pre_bound (hf : Admissible c r f) (x) : ‖S.pre f x‖ ≤ 2 := by
  rcases h.check_or_off hc x with hx | ⟨-, h0⟩
  · exact hx.bound c _ (h.pre_mem hf x)
  · rw [h0 hf, norm_zero]
    norm_num

private theorem gain (hf : Admissible c r f) (x) :
    ‖S.ret c f x - trial c x‖ ≤ 0.00001 * ‖S.pre f x‖ := by
  rcases h.check_or_off hc x with hx | ⟨ht, h0⟩
  · exact hx.gain c _ (h.pre_mem hf x)
  · rw [ret_eq, h0 hf, ht, poly_zero, sub_zero, norm_zero, mul_zero]

private theorem contract (hf : Admissible c r f) (hg : Admissible c r g)
    {b : ℝ} (hb : ∀ x, ‖f x - g x‖ ≤ b) (x) :
    ‖S.ret c f x - S.ret c g x‖ ≤ (1 / 2) * b := by
  rw [ret_eq, ret_eq]
  rcases h.check_or_off hc x with hx | ⟨-, h0⟩
  · refine (hx.lip c _ _ (h.pre_mem hf x) (h.pre_mem hg x)).trans ?_
    rw [← Pi.sub_apply, ← map_sub]
    linarith only [h.tame.bound _ _ (hf.cont.sub hg.cont) hb x]
  · rw [h0 hf, h0 hg, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (hb x))

theorem picard_ok {n : ℕ} (hn : n ≤ rounds) : Admissible c r (S.picard c n) := by
  have hl {k} (hk : k ≤ rounds) := (h.picard_loc (c := c) k).mono (h.width_le hk)
  induction n with
  | zero =>
    refine ⟨trial_cont _, fun x => ?_, hl hn⟩
    rw [picard]
    rw [sub_self, norm_zero]
    norm_num
  | succ n ih =>
    have hf := ih ((Nat.le_succ n).trans hn)
    refine ⟨?_, fun x => ?_, hl hn⟩ <;> rw [picard]
    · unfold ret term
      have hp := h.tame.cont _ _ hf.cont hf.bound
      exact continuous_finsetSum _ (fun j _ =>
        ((grate_cont j).comp (continuous_id.sub continuous_const)).mul
          ((h.coeff j).mul (hp.pow _)))
    · exact (h.gain hc hf x).trans ((mul_le_mul_of_nonneg_left (h.pre_bound hc hf x)
        (by norm_num)).trans (by norm_num))

theorem site_ok : Admissible c r (S.site c) := h.picard_ok hc le_rfl

theorem site_residual :
    ∀ x, ‖S.ret c (S.site c) x - S.site c x‖ ≤ (1 / 2) ^ rounds := by
  suffices ∀ n ≤ rounds, ∀ x, ‖S.picard c (n + 1) x - S.picard c n x‖ ≤ (1 / 2) ^ n by
    simpa only [site, picard] using this rounds le_rfl
  intro n hn
  induction n with
  | zero =>
    intro x
    rw [pow_zero]
    exact ((h.picard_ok hc (show 1 ≤ rounds from Nat.succ_pos _)).near x).trans (by norm_num)
  | succ n ih =>
    intro x
    have hn' := (Nat.le_succ n).trans hn
    rw [pow_succ']
    exact h.contract hc (h.picard_ok hc hn) (h.picard_ok hc hn') (ih hn') x

/-- Any approximate fixed point in the domain is close, with error controlled
by its residual, up to truncation error. -/
theorem stable (hf : Admissible c r f)
    {b : ℝ} (hb : ∀ x, ‖S.ret c f x - f x‖ ≤ b) :
    ∀ x, ‖S.site c x - f x‖ ≤ 2 * b + (1 / 2) ^ rounds := by
  suffices ∀ n ≤ rounds, ∀ x, ‖S.picard c n x - f x‖ ≤ 2 * b + (1 / 2) ^ n by
    exact this rounds le_rfl
  have hb₀ : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  intro n hn
  induction n with
  | zero =>
    intro x
    rw [picard, pow_zero, norm_sub_rev]
    exact (hf.near x).trans (by linarith only [hb₀])
  | succ n ih =>
    intro x
    rw [picard, pow_succ']
    have hn' := (Nat.le_succ n).trans hn
    have he := h.contract hc (h.picard_ok hc hn') hf (ih hn') x
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add he (hb x)).trans_eq (by ring))

theorem derivative (x : X 3) :
    ‖S.dpoly c x (S.pre (S.site c) x)‖ ≤ (1 / 4) := by
  have hf := h.site_ok hc
  rcases h.check_or_off hc x with hx | ⟨-, h0⟩
  · apply (poly_deriv ..).le_of_lip' (by norm_num)
    have he : S.disk c x ∈ nhds (S.pre (S.site c) x) :=
      Metric.closedBall_mem_nhds_of_mem (h.pre_mem_lt hf x)
    exact Filter.eventually_of_mem he (fun z hz => hx.lip c z _ hz (h.pre_mem hf x))
  · rw [h0 hf, dpoly_zero, norm_zero]
    norm_num

end

/-- If a trial array tiles with the natural density, it also controls the
aggregate errors of replacing trials by central sites. -/
theorem sum {ι : Type} (h : Micro S r L) (s : Finset ι) (c : ι → X 3)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ r)
    (ht : ∀ x, ∑ i ∈ s, ‖trial (c i) x‖ ≤ 100 ^ 3) :
    ∀ x, ∑ i ∈ s, ‖S.site (c i) x - trial (c i) x‖ ≤ 1000 := by
  suffices ∀ n ≤ rounds, ∀ x, ∑ i ∈ s, ‖S.picard (c i) n x - trial (c i) x‖ ≤ 1000 by
    exact this rounds le_rfl
  intro n hn
  induction n with
  | zero =>
    intro x
    simp only [picard, sub_self, norm_zero, Finset.sum_const_zero]
    norm_num
  | succ n ih =>
    have hn' := (Nat.le_succ n).trans hn
    have hf (i) (hi : i ∈ s) := h.picard_ok (hc i hi) hn'
    have hb (x) : ∑ i ∈ s, ‖S.picard (c i) n x‖ ≤ 1000 + 100 ^ 3 := by
      refine le_trans ?_ (add_le_add (ih hn' x) (ht x))
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun _ _ => norm_le_norm_sub_add ..)
    intro x
    have he := h.tame.sum s _ (fun i hi => (hf i hi).cont) hb x
    simp only [picard]
    refine (Finset.sum_le_sum (fun i hi => h.gain (hc i hi) (hf i hi) x)).trans ?_
    rw [← Finset.mul_sum]
    linarith only [he]

end Micro
end Central

omit [Epoch]

abbrev ScalarSeq := ℤ → Scalar

/-- Uniform sup bound and continuity. -/
structure BC (b : ℝ) (f : ScalarSeq) : Prop where
  cont (n : ℤ) : Continuous (f n)
  bound (n : ℤ) (x : X 3) : ‖f n x‖ ≤ b

namespace Central

/-- Linearized return on a scalar history. -/
def lin (S : Central) (d : ℤ) (μ : ScalarSeq) : ScalarSeq →ₗ[ℝ] ScalarSeq where
  toFun f n x := μ n x * S.pre (f (n - d)) x
  map_add' := by
    intro f g
    funext n x
    simp only [Pi.add_apply, map_add, mul_add]
  map_smul' := by
    intro z f
    funext n x
    simp only [Pi.smul_apply, LinearMap.map_smul_of_tower, RingHom.id_apply, mul_smul_comm]

open Neumann

variable {S : Central} {μ f : ScalarSeq} {b : ℝ}

theorem lin_bc (h : Tame S.pre) (hm : BC (1 / 4) μ) (hf : BC b f) (d : ℤ) :
    BC ((1 / 2) * b) (S.lin d μ f) where
  cont n := (hm.cont n).mul (h.cont _ _ (hf.cont _) (hf.bound _))
  bound n x := by
    rw [show (1 / 2) * b = (1 / 4) * (2 * b) by ring]
    exact norm_mul_le_of_le (hm.bound n x) (h.bound _ _ (hf.cont _) (hf.bound _) x)

theorem neumann_bc (h : Tame S.pre) (hm : BC (1 / 4) μ) (hf : BC b f) (d : ℤ) (k : ℕ) :
    BC (2 * b) (neumann (S.lin d μ) k f) := by
  have hb := (norm_nonneg _).trans (hf.bound 0 0)
  induction k with
  | zero =>
    rw [neumann_zero]
    refine ⟨fun _ => continuous_const, fun _ _ => ?_⟩
    rw [Pi.zero_apply, Pi.zero_apply, norm_zero]
    exact mul_nonneg (by norm_num) hb
  | succ k ih =>
    rw [neumann_succ]
    have hl := lin_bc h hm ih d
    refine ⟨fun n => (hf.cont n).add (hl.cont n), fun n x => ?_⟩
    exact (norm_add_le_of_le (hf.bound n x) (hl.bound n x)).trans_eq (by ring)

theorem neumann_err (h : Tame S.pre) (hm : BC (1 / 4) μ) (hf : BC b f) (d : ℤ) (k : ℕ) :
    BC ((1 / 2) ^ k * b) (neumann (S.lin d μ) (k + 1) f - neumann (S.lin d μ) k f) := by
  induction k with
  | zero =>
    rw [neumann_succ, neumann_zero, sub_zero, map_zero, add_zero, pow_zero, one_mul]
    exact hf
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    convert lin_bc h hm ih d using 1
    rw [map_sub, neumann_succ _ (k + 1)]
    exact add_sub_add_left_eq_sub ..

end Central
end

/-!
## Central kernel in powers

Bounds for central operations, central site pilots and the scalar
Neumann kernel. Uniformity in machine choice is handled later.
-/

open Ep (K)
open Scale
open Neumann

/-- Ordinary band on labels. Parameterized by exponent (not cost). -/
abbrev Band {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d b : ℝ) (f : ℋ (X 3 → E)) :=
  (View.all K (X 3)).Band 0 d b f

variable {d b a : ℝ}

theorem ev_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 3 → E)} (h : K.Rapid d b f) : Ev (Continuous f) := by
  have hc : Ev (∀ x, ContinuousAt f x) := by
    refine Ev.forall_iff.mpr (fun x => ?_)
    have he := (h.band 0 x trivial).uc 0 le_rfl
    evt [he]
    exact he.continuousAt
  evt [hc]
  exact continuous_iff_continuousAt.mpr hc

theorem rapid_smul_band {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {f : ℋ (X 3 → E)} {g : ℋ Scalar}
    (hf : K.Rapid d b f) (hg : Band d 0 g) :
    K.Rapid d b (fun x => g x • f x) := by
  refine Rapid.of_decay (fun n => ?_)
  simpa only [zero_add] using (hf.decay n).smul_left hg

private theorem band_pow {f : ℋ Scalar} (hf : Band d 0 f) (n : ℕ) :
    Band d 0 (fun x => f x ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact View.Band.const (K.const_bd _)
  | succ n ih =>
    simp only [pow_succ]
    simpa only [zero_add] using ih.mul_right hf

private theorem band_wave (c : ℋ (X 3)) (L : X 3 →L[ℝ] ℝ) {t : ℋ ℝ} (ht : K.Bd d t) :
    Band d 0 (fun x => Complex.exp ((t * L (x - c) : ℝ) * Complex.I)) := by
  refine band_all_iff_sym.mpr (fun x => ?_)
  simp only [Scale.Sym, Real.rpow_zero, map_sub, mul_sub]
  refine Gauge.Drift.phase (Gauge.Drift.sub ?_ (Gauge.Drift.const _))
  refine Gauge.Drift.of_linear (t • L) (fun i => ?_)
  have h : K.Bd d (t * L (axis _ i)) := by
    simpa only [add_zero] using ht.mul (K.const_bd (L (axis _ i)))
  simp only [one_mul]
  exact (h.mono (le_max_left d 0)).dom

section
variable [Epoch]

theorem grate_band (c : ℋ (X 3)) (j : Fin grating.n) :
    Band Ep.m 0 (fun x => grate j (x - c)) := by
  let L := dotCLM _ (grating.freq j)
  change Band _ 0 (fun x => Complex.exp ((L (σ⁻¹ • (x - c))) * Complex.I))
  simp only [map_smul, smul_eq_mul]
  exact band_wave c L (by simpa only [neg_neg] using σ_mag.inv.bd)

theorem tilt_band (c : ℋ (X 3)) :
    Band Ep.m 0 (fun x => tilt (x - c)) :=
  band_wave c (ContinuousLinearMap.proj 0)
    (τ_mag.bd.mono (sub_le_self _ (div_nonneg (Epoch.tiny_pos _).le (by norm_num))))

end

namespace Central
open scoped Dominance

variable {L : ℋ (Scalar →ₗ[ℂ] Scalar)} {f : ℋ Scalar}

-- To pass from smooth output to ordinary continuity at a level
-- (uniformly over all bounded continuous inputs), normalize first.

private theorem tame_criterion (A : Scalar →ₗ[ℂ] Scalar)
    (h : ∀ g : Scalar, Continuous g → (∀ x, ‖g x‖ ≤ 1) → Continuous (A g))
    (f : Scalar) (b : ℝ) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ b) : Continuous (A f) := by
  have hb' : 0 < b + 1 := add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (hb 0)) zero_lt_one
  have h' : Continuous (A ((b + 1)⁻¹ • f)) := by
    apply h _ (hf.const_smul _)
    intro x
    rw [Pi.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hb'.le,
      inv_mul_le_iff₀ hb', mul_one]
    exact (hb x).trans (le_add_of_nonneg_right zero_le_one)
  have h'' := h'.const_smul (b + 1)
  rwa [LinearMap.map_smul_of_tower, smul_inv_smul₀ hb'.ne'] at h''

theorem Smoother.tame (h : Smoother d L) : Ev (Tame L) := by
  have he : Ev (∀ f : Scalar, Continuous f → (∀ x, ‖f x‖ ≤ 1) → Continuous (L f)) := by
    refine Ev.forall_iff.mpr (fun f => Ev.imp_iff.mpr (fun hf => Ev.imp_iff.mpr (fun hb => ?_)))
    refine ev_cont (h.smooth _ hf (fun x => ?_))
    rw [neg_zero]
    exact (K.const_bd (1 : ℝ)).mono_left (by evt [hb]; rw [norm_one]; exact hb _)
  evt [he, h.bound] with he hb
  exact ⟨tame_criterion L he, hb⟩

theorem Smoother.rapid (h : Smoother d L) (hc : Ev (Continuous f)) (hf : K.Pays b f) :
    K.Rapid d b (L f) := by
  have hz := K.pow_mag b
  have hf' := hf.smul hz.bd
  rw [sub_self] at hf'
  have hr := h.smooth _ (by evt [hc]; exact hc.const_smul _) hf'
  have hr' := hr.smul hz.inv.bd
  rw [zero_sub, neg_neg] at hr'
  refine hr'.congr ?_
  evt []
  rw [LinearMap.map_smul_of_tower, inv_smul_smul₀ (Real.rpow_pos_of_pos K.pos b).ne']

variable [Epoch] {S : ℋ Central}

/-- Linearization multiplier about f. -/
def mult [Cur] (S : Central) (c : X 3) (f : Scalar) : Scalar :=
  fun x => S.dpoly c x (S.pre f x)

private theorem Good.rapid_grated (h : Good S) (c : ℋ (X 3)) (u : ℋ (Fin grating.n → Scalar))
    (hu : ∀ j : Fin grating.n, Band Ep.m 0 (u j)) :
    K.Rapid Ep.m 0 (fun x => ∑ j, grate j (x - c) * (S.coeff j x * u j x)) := by
  conv => arg 4; ext ω; rw [← Finset.sum_fn]
  refine Rapid.sum _ fun j _ => Rapid.of_decay fun n => ?_
  have hf : K.Rapid Ep.m 0 (S.coeff j) := (h.coeff j).mono (Epoch.tiny_pos _).le le_rfl
  simpa only [zero_add, add_zero] using ((hf.decay n).mul_right (hu j)).mul_left (grate_band c j)

theorem Good.ret_rapid (h : Good S) (c : ℋ (X 3))
    (hc : Ev (Continuous f)) (hf : K.Pays 0 f) :
    K.Rapid Ep.m 0 (S.ret c f) := by
  have hp : Band Ep.m 0 (S.pre f) := by
    simpa only [neg_zero] using (h.pre.smooth _ hc hf).band
  exact h.rapid_grated c (fun j x => S.pre f x ^ grating.power j) (fun j => band_pow hp _)

theorem Good.mult_rapid (h : Good S) (c : ℋ (X 3))
    (hc : Ev (Continuous f)) (hf : K.Pays 0 f) :
    K.Rapid Ep.m 0 (S.mult c f) := by
  have hp : Band Ep.m 0 (S.pre f) := by
    simpa only [neg_zero] using (h.pre.smooth _ hc hf).band
  refine h.rapid_grated c
    (fun j x => (grating.power j : ℂ) * S.pre f x ^ (grating.power j - 1)) (fun j => ?_)
  simpa only [zero_add] using (band_pow hp (grating.power j - 1)).const_mul
    (K.const_bd (grating.power j : ℂ))

omit [Epoch] in
private theorem rem_pow {q : ℝ} {z w : ℋ ℂ} (hq : 0 ≤ q)
    (hz : K.Bd 0 z) (hw : K.Bd (-q) w) (n : ℕ) :
    K.Bd (-(2 * q)) ((z + w) ^ n - z ^ n - ((n : ℂ) * z ^ (n - 1)) * w) := by
  induction n with
  | zero =>
    simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul]
    exact Bd.zero
  | succ n ih =>
    have hzw := hz.add (hw.mono (neg_nonpos.mpr hq))
    have h₁ := ih.mul hzw
    rw [add_zero] at h₁
    have h₂ := ((K.const_bd (n : ℂ)).mul (hz.pow (n - 1))).mul (hw.mul hw)
    rw [show 0 + 0 * ((n - 1 : ℕ) : ℝ) + (-q + -q) = -(2 * q) by ring] at h₂
    refine (h₁.add h₂).congr ?_
    evt []
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    cases n with
    | zero => rw [Nat.cast_zero]; ring
    | succ n => rw [Nat.succ_sub_one]; ring

theorem Good.ret_rem (h : Good S) (c : ℋ (X 3))
    (hc : Ev (Continuous f)) (hf : K.Pays 0 f)
    {g : ℋ Scalar} {q : ℝ} (hq : 0 ≤ q)
    (hc' : Ev (Continuous g)) (hg : K.Pays q g) :
    K.Pays (2 * q) (S.ret c (f + g) - S.ret c f - S.mult c f * S.pre g) := by
  intro x
  have hp := (h.pre.smooth _ hc hf).pays x
  rw [neg_zero] at hp
  have hp' := (h.pre.rapid hc' hg).pays x
  simp only [Pi.sub_apply, Pi.mul_apply, ret, term, mult, dpoly, map_add, Pi.add_apply,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Bd.sum
  intro j _
  have he := (h.coeff j).pays x
  rw [neg_zero] at he
  have hgr := (grate_band c j).bd.all_val x
  simpa only [zero_add, mul_sub, mul_assoc]
    using hgr.mul (he.mul (rem_pow hq hp hp' (grating.power j)))

/-! ### Scalar Neumann kernel about pilots -/

/-- A scalar pilot for grating centered at c and delay k: approximate return
fixed point (periodic in epoch with period k), fitting profiles,
and small linearization multiplier. -/
structure Pilot (S : ℋ Central) (c : ℋ (X 3)) (k : ℋ ℤ) (p : ℋ ScalarSeq) : Prop where
  good : Good S
  rapid (n : ℋ ℤ) : K.Rapid Ep.m 0 (p n)
  delay : Ev (∀ n, p (n - k) = p n)
  ret (n : ℋ ℤ) : K.Similar (S.ret c (p n)) (p n)
  derivative : Ev (∀ n x, ‖S.mult c (p n) x‖ ≤ (1 / 4))

def multiplier [Cur] (S : Central) (c : X 3) (p : ScalarSeq) : ScalarSeq :=
  fun n => S.mult c (p n)

/-- Linearization on a pilot. -/
def linAt [Cur] (S : Central) (c : X 3) (k : ℤ) (p : ScalarSeq) :=
  S.lin k (S.multiplier c p)

/-- Rough input control: values pay cost q, continuity. -/
structure SeqBound (q : ℝ) (u : ℋ ScalarSeq) : Prop where
  cont (n : ℋ ℤ) : Ev (Continuous (u n))
  pays (n : ℋ ℤ) : K.Pays q (u n)

variable {c : ℋ (X 3)} {k : ℋ ℤ} {p u : ℋ ScalarSeq} {q : ℝ}

omit [Epoch] in
theorem SeqBound.of_rapid (h : ∀ n : ℋ ℤ, K.Rapid d q (u n)) :
    SeqBound q u := ⟨fun n => ev_cont (h n), fun n => (h n).pays⟩

omit [Epoch] in
theorem SeqBound.bc (h : SeqBound q u) (ha : -q < a) : Ev (BC (K.val ^ a) u) := by
  have hc : Ev (∀ n, Continuous (u n)) := Ev.forall_iff.mpr h.cont
  have hb : Ev (∀ n x, ‖u n x‖ ≤ K.val ^ a) :=
    Ev.forall_iff.mpr fun n => Ev.forall_iff.mpr fun x => h.pays n x _ ha
  evt [hc, hb]
  exact ⟨hc, hb⟩

theorem Pilot.mult_rapid (h : Pilot S c k p) (n : ℋ ℤ) :
    K.Rapid Ep.m 0 (S.multiplier c p n) :=
  h.good.mult_rapid c (ev_cont (h.rapid n)) (h.rapid n).pays

theorem Pilot.mult_bc (h : Pilot S c k p) : Ev (BC (1 / 4) (S.multiplier c p)) := by
  have hc : Ev (∀ n, Continuous (S.multiplier c p n)) :=
    Ev.forall_iff.mpr (fun n => ev_cont (h.mult_rapid n))
  evt [hc, h.derivative] with hc hb
  exact ⟨hc, hb⟩

theorem Pilot.lin_rapid (h : Pilot S c k p) (hu : SeqBound q u) (n : ℋ ℤ) :
    K.Rapid Ep.m q (S.linAt c k p u n) := by
  have hb := (h.mult_rapid n).band
  rw [neg_zero] at hb
  exact rapid_smul_band (h.good.pre.rapid (hu.cont (n - k)) (hu.pays _)) hb

/-- The correction (positive-degree terms in the Neumann series), to any depth,
smooths even rough input and preserves cost. -/
theorem Pilot.corr_rapid (h : Pilot S c k p) (hu : SeqBound q u) (j : ℋ ℕ) (n : ℋ ℤ) :
    K.Rapid Ep.m q (corr (S.linAt c k p) j u n) := by
  -- The last application performs the regularization; only coarse
  -- sup-norm bounds are needed on the partial sum that precedes it.
  refine h.lin_rapid ?_ n
  have hb (a : ℝ) (ha : -q < a) :
      Ev (BC (2 * K.val ^ a) (neumann (S.linAt c k p) j u)) := by
    evt [h.good.pre.tame, h.mult_bc, hu.bc ha] with ht hm hf
    exact neumann_bc ht hm hf k j
  constructor
  · intro n
    evt [hb _ (lt_add_one _)] with hbc
    exact hbc.cont n
  · intro n x
    refine Bd.close (fun a ha => ?_)
    dominance only [(hb a ha).mono (fun hbc => hbc.bound n x)]

/-- The term at the chosen depth of truncation is negligible. -/
theorem Pilot.corr_err (h : Pilot S c k p) (hu : SeqBound q u) (n : ℋ ℤ) :
    K.Similar (corr (S.linAt c k p) rounds u n)
      (corr (S.linAt c k p) K.slowSteps u n) := by
  intro x
  let a := -q + 1
  have hn : K.Negl ((1 / 2) ^ rounds * K.val ^ a) :=
    K.slowSteps_negl.mul_modt (K.pow_mag a).bd.modt
  intro b
  refine (hn b).mono_left ?_
  evt [h.good.pre.tame, h.mult_bc, hu.bc (show -q < a from lt_add_one _)] with ht hm hf
  have he := neumann_err ht hm hf k rounds
  rw [id_corr _ rounds, show rounds = K.slowSteps + 1 from rfl, id_corr,
    add_sub_add_left_eq_sub] at he
  exact (he.bound n x).trans (le_abs_self _)

/-- Quadratic error in modeling the return by its linearization over the pilot. -/
theorem Pilot.affine (h : Pilot S c k p) (hq : 0 ≤ q) (hu : SeqBound q u) (n : ℋ ℤ) :
    K.Pays (2 * q) (S.ret c ((p + u) (n - k)) - p n - S.linAt c k p u n) := by
  have hp := h.rapid n
  have h₁ := h.good.ret_rem c (ev_cont hp) hp.pays hq (hu.cont (n - k)) (hu.pays _)
  refine (h₁.add ((h.ret n).vanish.pays _)).congr ?_
  evt [h.delay] with hd
  rw [Pi.add_apply, hd, sub_add_eq_add_sub, sub_add_sub_cancel]
  rfl

/-! ### Application to the single-site pilot -/

def Tested (S : ℋ Central) (r : ℝ) : Prop :=
  Ev (∀ x, ‖x‖ ≤ 3 * r → S.Check x)

/-- Central model calibrated out to positive radius. -/
structure Calibrated (S : ℋ Central) (r : ℝ) : Prop where
  good : Good S
  radius : 0 < r
  tested : Tested S r

variable {r : ℝ}

theorem width_bd {l : ℋ ℝ} {n : ℋ ℕ} (hl : K.Bd (-Ep.m) l) (hn : K.Bd 0 (n : ℋ ℝ)) :
    K.Bd (-Ep.m) (width l n) := by
  unfold width
  dominance only [hl, hn, σ_mag]

theorem Calibrated.micro (h : Calibrated S r) :
    ∃ l : ℋ ℝ, K.Bd (-Ep.m) l ∧ Ev (Micro S r l) := by
  obtain ⟨h, hr, ht⟩ := h
  obtain ⟨l, hl, hl', hloc⟩ := h.pre.reach
  have hw : K.Bd (-Ep.m) (width l rounds) := width_bd hl' K.slowSteps_bd
  have hw' : Ev (width l rounds ≤ r) := by
    have hm : 0 < Ep.m := Epoch.tiny_pos _
    dominance only [hr, hm, hw]
  have hc : Ev (∀ j, Continuous (S.coeff j)) :=
    Ev.forall_finite.mpr (fun j => ev_cont (h.coeff j))
  refine ⟨l, hl', ?_⟩
  evt [hl, hw', hloc, h.pre.tame, hc, ht] with hl hw hloc hta hc ht
  exact ⟨hl, hw, hloc, hta, hc, ht⟩

theorem Calibrated.site_rapid (h : Calibrated S r) (hc : Ev (‖c‖ ≤ r)) :
    K.Rapid Ep.m 0 (S.site c) := by
  obtain ⟨l, -, hm⟩ := h.micro
  -- Regularization by the last return suffices.
  let f : ℋ Scalar := S.picard c K.slowSteps
  have hf : Ev (Micro.Admissible c r f) := by
    evt [hm, hc]
    exact hm.picard_ok hc (Nat.le_succ _)
  have hb : K.Pays 0 f := by
    intro x
    dominance only [hf.mono (fun h => h.bound x)]
  exact h.good.ret_rapid c (by evt [hf]; exact hf.cont) hb

/-- Pilot concentrated at a single site. -/
theorem Calibrated.site_pilot (h : Calibrated S r) (hc : Ev (‖c‖ ≤ r)) (k : ℋ ℤ) :
    Pilot S c k (fun _ => S.site c) := by
  obtain ⟨l, -, hm⟩ := h.micro
  refine ⟨h.good, fun _ => h.site_rapid hc, Ev.all (fun _ => rfl), ?_, ?_⟩
  · intro _ x a
    refine (K.slowSteps_negl a).mono_left ?_
    evt [hm, hc]
    exact (hm.site_residual hc x).trans (le_abs_self _)
  · evt [hm, hc]
    exact fun _ x => hm.derivative hc x

/-- Stability in powers for the single-site pilot; used later when recentering. -/
theorem Calibrated.site_stable (h : Calibrated S r) (hc : Ev (‖c‖ ≤ r))
    (hf : Ev (Micro.Admissible c r f)) (hb : K.Pays b (S.ret c f - f)) :
    K.Pays b (S.site c - f) := by
  obtain ⟨l, -, hm⟩ := h.micro
  intro x
  apply Bd.close
  intro a ha
  have he : Ev (∀ y, ‖S.ret c f y - f y‖ ≤ K.val ^ a) :=
    Ev.forall_iff.mpr (fun y => hb y a ha)
  have h₂ := (K.const_bd (2 : ℝ)).mul (K.pow_mag a).bd
  rw [zero_add] at h₂
  refine (h₂.add (K.slowSteps_negl _)).mono_left ?_
  evt [hm, hc, hf, he]
  exact (hm.stable hc hf he x).trans (le_abs_self _)

theorem Micro.Admissible.shift [Cur] {c t : X 3} {f : Scalar}
    (h : Micro.Admissible c r f) :
    Micro.Admissible (c + t) r (fun y => f (y + -t)) where
  cont := h.cont.comp (continuous_id.add continuous_const)
  near x := by
    simpa only [trial, rel, ← sub_eq_add_neg, sub_sub, add_comm t c] using h.near (x + -t)
  loc x hx := h.loc _ (by rwa [← dist_add_right _ _ t, neg_add_cancel_right])

theorem Calibrated.site_admissible (h : Calibrated S r) (hc : Ev (‖c‖ ≤ r)) :
    Ev (Micro.Admissible c r (S.site c)) := by
  obtain ⟨_, -, hm⟩ := h.micro
  evt [hm, hc]
  exact hm.site_ok hc

end Central

/-- Proximity in powers at resolution d. -/
def Halo (d : ℝ) (x y : ℋ (X 3)) : Prop :=
  K.Bd (-d) (x - y)

variable {x y z : ℋ (X 3)}

theorem Halo.refl : Halo d x x :=
  Bd.zero.congr (by evt []; exact (sub_self _).symm)

theorem Halo.symm (h : Halo d x y) : Halo d y x := by
  unfold Halo at *
  simpa only [neg_sub] using h.neg

theorem Halo.trans (h : Halo d x y) (h' : Halo d y z) : Halo d x z := by
  unfold Halo at *
  simpa only [sub_add_sub_cancel] using h.add h'

theorem Halo.mono (h : Halo d x y) (ha : a ≤ d) : Halo a x y :=
  Bd.mono h (neg_le_neg ha)

theorem Halo.of_le {l : ℋ ℝ} (hl : K.Bd (-d) l) (hle : Ev (dist x y ≤ l)) : Halo d x y :=
  hl.mono_left (by evt [hle]; rw [← dist_eq_norm]; exact hle.trans (le_abs_self _))

theorem Halo.gt {l : ℋ ℝ} (h : ¬ Halo d x y) (hl : K.Bd (-d) l) : Ev (l < dist x y) := by
  simp only [← not_le, Ev.not_iff]
  exact fun he => h (Halo.of_le hl he)

namespace Central

theorem Smoother.halo_eq {L : ℋ (Scalar →ₗ[ℂ] Scalar)} (h : Smoother d L)
    {f g : ℋ Scalar} (he : ∀ y : ℋ (X 3), Halo d y x → Ev (f y = g y)) :
    Ev (L f x = L g x) := by
  obtain ⟨l, -, hl, hloc⟩ := h.reach
  have hf : Ev (∀ y, dist y x ≤ l → f y = g y) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => he y (Halo.of_le hl hy)
  evt [hf, hloc]
  exact hloc _ _ _ hf

variable [Epoch] {S : ℋ Central} {r : ℝ} {c : ℋ (X 3)}

theorem Calibrated.site_off (h : Calibrated S r)
    (hx : ¬ Halo Ep.m x c) : Ev (S.site c x = 0) := by
  obtain ⟨_, hl, hm⟩ := h.micro
  have hw := Halo.gt hx (width_bd hl K.slowSteps_bd)
  evt [hw, hm]
  exact hm.picard_loc rounds x hw

theorem Calibrated.site_pre_off (h : Calibrated S r)
    (hx : ¬ Halo Ep.m x c) : Ev (S.pre (S.site c) x = 0) := by
  simpa only [map_zero, Pi.zero_apply] using h.good.pre.halo_eq (g := 0)
    (fun y hy => h.site_off (fun hy' => hx (hy.symm.trans hy')))

theorem Calibrated.site_corr_off (h : Calibrated S r)
    (hx : ¬ Halo Ep.m x c) (k : ℋ ℤ) (u : ℋ ScalarSeq) (n : ℋ ℤ) :
    Ev (corr (S.linAt c k (fun _ => S.site c)) K.slowSteps u n x = 0) := by
  have hz := h.site_pre_off hx
  evt [hz]
  change S.dpoly c x (S.pre (S.site c) x) * _ = 0
  rw [hz, dpoly_zero, zero_mul]

end Central

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac
