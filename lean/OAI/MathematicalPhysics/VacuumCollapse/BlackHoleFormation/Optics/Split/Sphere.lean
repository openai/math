module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Vector operations and great circles

Includes the length calibration on the unit sphere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split

open scoped SmoothBranching.RealArith

set_option autoImplicit false

@[expose] public noncomputable section

open Filter Set Real
open scoped Matrix ContDiff Topology

/-- Euclidean magnitude. -/
def mag (x : E) : ℝ := √(x ⬝ᵥ x)

lemma smul_dot (a : ℝ) (x y : E) : a • x ⬝ᵥ y = a * (x ⬝ᵥ y) :=
  smul_dotProduct a x y

lemma dot_smul (x : E) (a : ℝ) (y : E) : x ⬝ᵥ a • y = a * (x ⬝ᵥ y) :=
  dotProduct_smul a x y

lemma dot_nn (x : E) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma mag_nn (x : E) : 0 ≤ mag x := sqrt_nonneg _

lemma mag_sq (x : E) : mag x ^ 2 = x ⬝ᵥ x := sq_sqrt (dot_nn x)

lemma mag_of_unit {x : E} (hx : x ⬝ᵥ x = 1) {a : ℝ} (ha : 0 ≤ a) :
    mag (a • x) = a := by
  rw [mag, smul_dot, dot_smul, hx, mul_one, ← sq, sqrt_sq ha]

lemma cross_sq (x y : E) :
    (x ⨯₃ y) ⬝ᵥ (x ⨯₃ y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y)^2 := by
  rw [cross_dot_cross, dotProduct_comm y x, sq]

lemma dot_cauchy (x y : E) : (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) :=
  sub_nonneg.mp (cross_sq x y ▸ dot_nn _)

lemma dot_unit {x y : E} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    x ⬝ᵥ y ∈ Icc (-1) 1 := by
  have h := dot_cauchy x y
  rw [hx, hy] at h
  exact ⟨by rarith [h, sq_nonneg (x ⬝ᵥ y + 1)], by rarith [h, sq_nonneg (x ⬝ᵥ y - 1)]⟩

lemma eq_of_dot {x y : E} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (h : 1 ≤ x ⬝ᵥ y) : x = y := by
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  refine le_antisymm ?_ (dot_nn _)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x]
  rarith [hx, hy, h]

lemma norm_unit {x : E} (hx : x ⬝ᵥ x = 1) : ‖x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  have h : x i * x i ≤ x ⬝ᵥ x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by rarith [h, hx, sq_nonneg (x i + 1)], by rarith [h, hx, sq_nonneg (x i - 1)]⟩

lemma deriv_dot {s : Set ℝ} {f g : ℝ → E} {x : ℝ} {f' g' : E}
    (hf : HasDerivWithinAt f f' s x) (hg : HasDerivWithinAt g g' s x) :
    HasDerivWithinAt (fun t => f t ⬝ᵥ g t) (f' ⬝ᵥ g x + f x ⬝ᵥ g') s x := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ =>
    (hasDerivWithinAt_pi.mp hf i).fun_mul (hasDerivWithinAt_pi.mp hg i)

lemma deriv_const_dot (v : E) {s : Set ℝ} {f : ℝ → E} {x : ℝ} {f' : E}
    (hf : HasDerivWithinAt f f' s x) :
    HasDerivWithinAt (fun t => v ⬝ᵥ f t) (v ⬝ᵥ f') s x := by
  have h := deriv_dot (hasDerivWithinAt_const x s v) hf
  rwa [zero_dotProduct, zero_add] at h

/-! ## Circle formulas -/

def arc (p v : E) (t : ℝ) : E := cos t • p + sin t • v

def vel (p v : E) (t : ℝ) : E := (-sin t) • p + cos t • v

structure Ortho (p v : E) : Prop where
  pp : p ⬝ᵥ p = 1
  vv : v ⬝ᵥ v = 1
  pv : p ⬝ᵥ v = 0

namespace Ortho

variable {p v : E}

lemma vp (h : Ortho p v) : v ⬝ᵥ p = 0 := (dotProduct_comm v p).trans h.pv

lemma neg (h : Ortho p v) : Ortho p (-v) := by
  constructor <;> simp [h.pp, h.vv, h.pv]

lemma cos_eq (h : Ortho p v) (t : ℝ) : p ⬝ᵥ arc p v t = cos t := by
  rw [arc, dotProduct_add, dot_smul, dot_smul, h.pp, h.pv]
  rarith

lemma rotate (h : Ortho p v) (t : ℝ) : Ortho (arc p v t) (vel p v t) := by
  constructor <;>
    simp only [arc, vel, dotProduct_add, add_dotProduct, dot_smul, smul_dot,
      h.pp, h.pv, h.vp, h.vv] <;>
    rarith [sin_sq_add_cos_sq t]

lemma parseval (h : Ortho p v) (e : E) :
    ((e ⨯₃ p) ⬝ᵥ v)^2 + (e ⬝ᵥ p)^2 + (e ⬝ᵥ v)^2 = e ⬝ᵥ e := by
  have c := cross_sq (e ⨯₃ p) v
  rw [cross_cross_eq_smul_sub_smul, h.pv, zero_smul, sub_zero, smul_dot, dot_smul,
    cross_sq, h.pp, h.vv] at c
  rarith [c]

end Ortho

section
variable (p v : E)

lemma arc_zero : arc p v 0 = p := by simp [arc]

lemma arc_pi : arc p v π = -p := by simp [arc]

lemma vel_zero : vel p v 0 = v := by simp [vel]

lemma vel_pi : vel p v π = -v := by simp [vel]

lemma arc_deriv (t : ℝ) : HasDerivAt (arc p v) (vel p v t) t :=
  ((hasDerivAt_cos t).smul_const p).fun_add ((hasDerivAt_sin t).smul_const v)

lemma vel_deriv (t : ℝ) : HasDerivAt (vel p v) (-arc p v t) t := by
  apply (((hasDerivAt_sin t).neg.smul_const p).fun_add
    ((hasDerivAt_cos t).smul_const v)).congr_deriv
  rw [arc, neg_smul, neg_smul, neg_add]

lemma arc_cont : Continuous (arc p v) :=
  continuous_iff_continuousAt.mpr fun x => (arc_deriv p v x).continuousAt

lemma vel_cont : Continuous (vel p v) :=
  continuous_iff_continuousAt.mpr fun x => (vel_deriv p v x).continuousAt

lemma axial (t : ℝ) (e : E) :
    (e ⨯₃ arc p v t) ⬝ᵥ vel p v t = (e ⨯₃ p) ⬝ᵥ v := by
  have h : p ⬝ᵥ (e ⨯₃ v) = -(v ⬝ᵥ (e ⨯₃ p)) := by
    rw [triple_product_permutation p, triple_product_permutation v,
      ← cross_anticomm p v, dotProduct_neg]
  rw [dotProduct_comm _ (vel p v t), dotProduct_comm _ v, arc, vel,
    LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul]
  simp only [dotProduct_add, add_dotProduct, dot_smul, smul_dot, dot_cross_self, h]
  rarith [sin_sq_add_cos_sq t * (v ⬝ᵥ (e ⨯₃ p))]

end

/-! ## Convergence -/

variable {ι : Type} {l : Filter ι}

/-- Shorthand for convergence. -/
abbrev Conv (l : Filter ι) {X : Type} [TopologicalSpace X] (f : ι → X) (x : X) : Prop :=
  Tendsto f l (𝓝 x)

lemma Conv.post {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ι → X} {x : X} (h : Conv l f x) {g : X → Y} (hg : Continuous g) :
    Conv l (fun i => g (f i)) (g x) := (hg.tendsto x).comp h

variable {f g : ι → E} {x y : E}

lemma lim_dot (hf : Conv l f x) (hg : Conv l g y) :
    Conv l (fun i => f i ⬝ᵥ g i) (x ⬝ᵥ y) :=
  tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp hf j).mul (tendsto_pi_nhds.mp hg j)

lemma lim_cross (hf : Conv l f x) (hg : Conv l g y) :
    Conv l (fun i => (f i) ⨯₃ (g i)) (x ⨯₃ y) := by
  have h (j k : Fin 3) :=
    (tendsto_pi_nhds.mp hf j).mul (tendsto_pi_nhds.mp hg k)
  simp only [cross_apply]
  refine tendsto_pi_nhds.mpr fun j => ?_
  fin_cases j
  · exact (h 1 2).sub (h 2 1)
  · exact (h 2 0).sub (h 0 2)
  · exact (h 0 1).sub (h 1 0)

lemma lim_mag (hf : Conv l f x) : Conv l (fun i => mag (f i)) (mag x) :=
  (lim_dot hf hf).post continuous_sqrt

variable {θ : ι → ℝ} {t : ℝ}

lemma lim_arc (hf : Conv l f x) (hg : Conv l g y) (ht : Conv l θ t) :
    Conv l (fun i => arc (f i) (g i) (θ i)) (arc x y t) :=
  ((ht.post continuous_cos).smul hf).add ((ht.post continuous_sin).smul hg)

lemma lim_vel (hf : Conv l f x) (hg : Conv l g y) (ht : Conv l θ t) :
    Conv l (fun i => vel (f i) (g i) (θ i)) (vel x y t) :=
  ((ht.post continuous_sin).neg.smul hf).add ((ht.post continuous_cos).smul hg)

end

/-!
# Length calibration on the unit sphere

If a curve has speed controlled by an increasing parameter, the parameter difference
controls angular distance. We also spell out rigidity across antipodes.
-/

@[expose] public noncomputable section

open Filter Set Real
open scoped Matrix ContDiff Topology

abbrev seg := Icc (0:ℝ) 1

lemma seg_zero : (0:ℝ) ∈ seg := left_mem_Icc.mpr zero_le_one
lemma seg_one : (1:ℝ) ∈ seg := right_mem_Icc.mpr zero_le_one

lemma mono_seg {f g : ℝ → ℝ}
    (h : ∀ s ∈ seg, HasDerivWithinAt f (g s) seg s)
    (p : ∀ s ∈ seg, 0 ≤ g s) : MonotoneOn f seg :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun s hs => (h s hs).continuousWithinAt)
    (fun s hs => (h s (interior_subset hs)).mono interior_subset)
    (fun s hs => p s (interior_subset hs))

/-- Available length `L` pays the speed along the sphere. -/
structure Course (n dn : ℝ → E) (L dL : ℝ → ℝ) : Prop where
  unit : ∀ s ∈ seg, n s ⬝ᵥ n s = 1
  hasN : ∀ s ∈ seg, HasDerivWithinAt n (dn s) seg s
  hasL : ∀ s ∈ seg, HasDerivWithinAt L (dL s) seg s
  start : L 0 = 0
  pace : ∀ s ∈ seg, mag (dn s) ≤ dL s

namespace Course
open scoped SmoothBranching.RealLinear

variable {n dn : ℝ → E} {L dL : ℝ → ℝ}
variable (h : Course n dn L dL) {s t : ℝ}

include h

lemma nonneg (hs : s ∈ seg) : 0 ≤ dL s :=
  (mag_nn _).trans (h.pace _ hs)

lemma tangent (hs : s ∈ seg) : dn s ⬝ᵥ n s = 0 := by
  have z := (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv seg
    (deriv_dot (h.hasN s hs) (h.hasN s hs))
    ((hasDerivWithinAt_const _ _ (1:ℝ)).congr h.unit (h.unit s hs))
  rarith [z, dotProduct_comm (n s) (dn s)]

private lemma regularized (p : E) (hp : p ⬝ᵥ p < 1)
    (hs : s ∈ seg) (ht : t ∈ seg) (hst : s ≤ t) :
    arccos (p ⬝ᵥ n t) - arccos (p ⬝ᵥ n s) ≤ L t - L s := by
  have safe (x : ℝ) (hx : x ∈ seg) : (p ⬝ᵥ n x)^2 < 1 := by
    have c := dot_cauchy p (n x)
    rw [h.unit x hx, mul_one] at c
    exact c.trans_lt hp
  suffices hm : MonotoneOn (fun x => L x - arccos (p ⬝ᵥ n x)) seg from
    by rarith [hm hs ht hst]
  refine mono_seg (fun x hx => (h.hasL x hx).fun_sub
    ((hasDerivAt_arccos ?_ ?_).comp_hasDerivWithinAt _ (deriv_const_dot p (h.hasN x hx)))) ?_
  · exact ne_of_gt (by rarith [safe x hx, sq_nonneg (p ⬝ᵥ n x + 1)])
  · exact ne_of_lt (by rarith [safe x hx, sq_nonneg (p ⬝ᵥ n x - 1)])
  intro x hx
  refine sub_nonneg.mpr (le_trans ?_ (h.pace x hx))
  have d := sub_pos.mpr (safe x hx)
  rw [← neg_div, div_mul_eq_mul_div, div_le_iff₀ (sqrt_pos.mpr d)]
  apply le_of_sq_le_sq _ (mul_nonneg (mag_nn _) (sqrt_nonneg _))
  rw [mul_pow (mag _), mag_sq, sq_sqrt d.le]
  have c := dot_cauchy (p ⨯₃ n x) (dn x ⨯₃ n x)
  rw [cross_dot_cross, cross_sq, cross_sq, dotProduct_comm (n x) (dn x),
    h.unit x hx, h.tangent hx] at c
  rarith [c, hp * dot_nn (dn x)]

private lemma angle (hs : s ∈ seg) (ht : t ∈ seg) (hst : s ≤ t) :
    arccos (n s ⬝ᵥ n t) ≤ L t - L s := by
  have ct : Continuous (fun c => arccos (c * (n s ⬝ᵥ n t)) - arccos c) :=
    (continuous_arccos.comp (continuous_id.mul continuous_const)).sub continuous_arccos
  have lim := (ct.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  simp only [one_mul, arccos_one, sub_zero] at lim
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
  have hc' : (c • n s) ⬝ᵥ (c • n s) < 1 := by
    rw [smul_dot, dot_smul, h.unit s hs]
    rarith [hc.2, hc.1 * hc.2]
  have a := h.regularized _ hc' hs ht hst
  rwa [smul_dot, smul_dot, h.unit s hs, mul_one] at a

variable {p v : E}

/-- Endpoint lower bound. -/
lemma direct (o : Ortho p v) {θ : ℝ} (r : θ ∈ Icc 0 π)
    (src : n 0 = p) (tgt : n 1 = arc p v θ) : θ ≤ L 1 := by
  have a := h.angle seg_zero seg_one zero_le_one
  rwa [src, tgt, o.cos_eq, arccos_cos r.1 r.2, h.start, sub_zero] at a

/-- Improvement if the curve visits the wrong side. -/
lemma indirect {θ : ℝ} (r : θ ∈ Icc 0 π)
    (src : n 0 = p) (tgt : n 1 = arc p v θ)
    (hs : s ∈ seg) (sp : p ⬝ᵥ n s ≤ 0) (sv : v ⬝ᵥ n s ≤ 0) :
    π ≤ L 1 := by
  have a := h.angle seg_zero hs hs.1
  rw [src, h.start] at a
  have b := h.angle hs seg_one hs.2
  have c : n s ⬝ᵥ n 1 ≤ -(p ⬝ᵥ n s) := by
    rw [dotProduct_comm, tgt, arc, add_dotProduct, smul_dot, smul_dot]
    rarith [neg_one_le_cos θ * sp, sin_nonneg_of_mem_Icc r * sv]
  have d := arccos_le_arccos c
  rw [arccos_neg] at d
  rarith [a, b, d]

private lemma dot_estimate (short : L 1 ≤ π) (hs : s ∈ seg) (ht : t ∈ seg) (hst : s ≤ t) :
    cos (L t - L s) ≤ n s ⬝ᵥ n t := by
  have m := mono_seg h.hasL (fun _ hx => h.nonneg hx)
  have r : L t - L s ∈ Icc 0 π := by
    rlinear [m seg_zero hs hs.1, h.start, m ht seg_one ht.2, short, m hs ht hst]
  have c := dot_unit (h.unit s hs) (h.unit t ht)
  rw [← cos_arccos c.1 c.2]
  exact antitoneOn_cos ⟨arccos_nonneg _, arccos_le_pi _⟩ r (h.angle hs ht hst)

lemma continuous : ContinuousOn L seg :=
  fun s hs => (h.hasL s hs).continuousWithinAt

/-- Antipodal rigidity. -/
lemma semicircle (src : n 0 = p) (tgt : n 1 = -p) (short : L 1 ≤ π) :
    L 1 = π ∧ ∃ v, Ortho p v ∧ ∀ s ∈ seg,
      n s = arc p v (L s) ∧
      dn s = dL s • vel p v (L s) ∧
      mag (dn s) = dL s := by
  have hp : p ⬝ᵥ p = 1 := src ▸ h.unit 0 seg_zero
  have full : L 1 = π := by
    have a := h.angle seg_zero seg_one zero_le_one
    rw [src, tgt, dotProduct_neg, hp, arccos_neg, arccos_one] at a
    rarith [short, a, h.start]
  obtain ⟨t, ht, mid⟩ := intermediate_value_Icc zero_le_one h.continuous
    (show π / 2 ∈ Icc (L 0) (L 1) by rlinear [full, h.start, pi_pos])

  have cp (s : ℝ) (hs : s ∈ seg) : n s ⬝ᵥ p = cos (L s) := by
    have a := h.dot_estimate short seg_zero hs hs.1
    have b := h.dot_estimate short hs seg_one hs.2
    rw [h.start, sub_zero, src, dotProduct_comm] at a
    rw [full, cos_pi_sub, tgt, dotProduct_neg] at b
    rarith [a, b]
  have o : Ortho p (n t) :=
    ⟨hp, h.unit t ht, by rw [dotProduct_comm, cp t ht, mid, cos_pi_div_two]⟩
  have eq (s : ℝ) (hs : s ∈ seg) : n s = arc p (n t) (L s) := by
    have m := mono_seg h.hasL (fun _ hx => h.nonneg hx)
    have r : L s ∈ Icc 0 π := by
      rlinear [m seg_zero hs hs.1, h.start, m hs seg_one hs.2, short]
    have cv : sin (L s) ≤ n s ⬝ᵥ n t := by
      rw [← cos_pi_div_two_sub, ← mid]
      rcases le_total s t with hs' | hs'
      · exact h.dot_estimate short hs ht hs'
      · rw [← cos_neg, neg_sub, dotProduct_comm]
        exact h.dot_estimate short ht hs hs'
    apply eq_of_dot (h.unit s hs) (o.rotate _).pp
    rw [arc, dotProduct_add, dot_smul, dot_smul, cp s hs]
    rarith [sin_nonneg_of_mem_Icc r * cv, sin_sq_add_cos_sq (L s)]

  refine ⟨full, n t, o, fun s hs => ?_⟩
  have der := (arc_deriv p (n t) (L s)).scomp_hasDerivWithinAt _ (h.hasL s hs)
  have de := (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv seg (h.hasN s hs)
    (der.congr eq (eq s hs))
  exact ⟨eq s hs, de, by rw [de, mag_of_unit (o.rotate _).vv (h.nonneg hs)]⟩

end Course

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split
