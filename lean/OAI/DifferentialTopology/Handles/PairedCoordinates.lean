module

public import OAI.DifferentialTopology.Handles.ScaleSelection

/-! Coordinates and offset arcs in a common chart for two collars. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- Region in torus coordinates containing the transverse arcs. -/
def normalSquare (r : ℝ) : Set ℂ := {z | |z.re| ≤ r ∧ |z.im| ≤ r}

/-- The normal arc from (-r,-η) to (-r,η). -/
def crossingArc (r η s : ℝ) : ℂ := toComplex (-r+(2*r+η)*(1-(2*s)^2)) (η*(2*s))

@[fun_prop] lemma smoothAt_crossingArc (r η s) : SmoothAt (crossingArc r η) s := by
 unfold crossingArc
 fun_prop

variable {δ r η θ s t : ℝ}

@[simp] lemma crossingArc_mid : crossingArc r η 0 = r+η := by
 unfold crossingArc; simp; ring

def signedEndpoint : Bool → ℝ := fun c => if c then halfInterval.upperEndpoint else halfInterval.lowerEndpoint
@[simp] lemma parameter_mem_interval (c) : signedEndpoint c ∈ Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint := by cases c <;>norm_num [signedEndpoint, halfInterval]

lemma crossingArc_end (c) : crossingArc r η (signedEndpoint c) = toComplex (-r)
    (signedValue η c) := by
 cases c <;> simp [signedEndpoint, halfInterval, crossingArc, signedValue]

lemma crossingArc_real (h : 0<η) (m : (crossingArc r η s).im = 0) :
    s = 0 := by simpa [crossingArc, h.ne'] using m
lemma arc_avoids_cut (e : 0<r) (h : 0<η) :
    0<(crossingArc r η s).re ∨ (crossingArc r η s).im ≠ 0 := by
  by_cases v : (crossingArc r η s).im = 0
  · left; rw [crossingArc_real h v, crossingArc_mid]; simp; linarith
  exact Or.inr v
lemma crossingArc_ne (e : 0<r) (h : 0<η) : crossingArc r η s ≠ 0 := by
 intro d
 rcases arc_avoids_cut (s := s) e h with v|v <;> simp_all

lemma crossingArc_fit
  (h : s ∈ Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint) (e : 0<η) (p : η ≤ r) :
  (crossingArc r η s).re ∈ Icc (-r) (r+η) ∧ |(crossingArc r η s).im| ≤ η := by
 simp only[halfInterval, mem_Icc] at h
 simp only[crossingArc, toComplex_re, toComplex_im, abs_le, mem_Icc]
 have w : (2*s)^2 ≤ 1 := by nlinarith
 have r': 0<r := by linarith
 constructor
 · constructor
   · have := mul_nonneg (show 0 ≤ 2*r+η by linarith) (sub_nonneg.mpr w)
     linarith
   nlinarith [mul_nonneg (show 0 ≤ 2*r+η by linarith) (sq_nonneg (2*s))]
 constructor <;> nlinarith

lemma exists_endpoint_parameter (e : 0<η) (p : η ≤ r) (m : (crossingArc r η s).re = -r) :
  ∃ i, s = signedEndpoint i := by
 have x : 2*r+η ≠ 0 := by linarith
 have : 1-(2*s)^2 = 0 := (mul_eq_zero.mp (add_eq_left.mp m)).resolve_left x
 rcases eq_or_ne s halfInterval.upperEndpoint with d|d
 · exact ⟨true, d⟩
 refine ⟨false,?_⟩; change s = -(1/2); change s ≠ 1/2 at d
 have := (mul_eq_zero.mp
    (show (s-1/2)*(s+1/2) = 0 by nlinarith)).resolve_left (sub_ne_zero.mpr d)
 linarith

lemma arc_ends_ne
    (u : 0<r) (e : 0<η) (p : η<θ)
    (w : s ∈ Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint) :
    crossingArc r η s ≠ crossingArc r θ t := by
 intro j
 have l := congr_arg Complex.re j
 have h := congr_arg Complex.im j
 simp only[crossingArc, toComplex_re, toComplex_im] at l h
 -- because |t| = |s|*η/θ, get 1−4t² ≥ 1−4s² and >0.
 have n : |2*t| ≤ |2*s| := (mul_le_mul_iff_right₀ (show 0<θ by linarith)).mp (by
   rw[←abs_of_pos (a := θ) (by linarith),←abs_mul,←h, abs_mul]; gcongr)
 have g : |2*t|<1 := by
   have v : |2*s| ≤ 1 := by simp only[halfInterval, mem_Icc] at w; rw[abs_le]; constructor <;>linarith
   apply (mul_lt_mul_iff_right₀ (show 0<θ by linarith)).mp
   conv_lhs => rw[←abs_of_pos (a := θ) (by linarith), ←abs_mul,←h, abs_mul, abs_of_pos e]
   nlinarith
 have o : 0<1-(2*t)^2 := by nlinarith[sq_lt_sq.mpr (show |2*t|< |1| by simpa using g)]
 have q : (2*r+η)*(1-(2*s)^2)< (2*r+θ)*(1-(2*t)^2) :=
   (mul_le_mul_of_nonneg_left (sub_le_sub_left (sq_le_sq.mpr n) (1 : ℝ)) (by positivity : 0 ≤ 2*r+η)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith : 2*r+η<2*r+θ) o)
 linarith

lemma crossingArc_inj (e : 0<η) : Injective (crossingArc r η) := by
 intro _ _ j
 have := congr_arg Complex.im j
 simp only[crossingArc, toComplex_im] at this
 exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) <|mul_left_cancel₀ e.ne' this
lemma offset_unique
    (u : 0<r) (e : 0<η) (p : 0<θ)
    (x : s ∈ Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint) (y : t ∈ Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint)
    (j : crossingArc r η s = crossingArc r θ t) :
    η = θ := by
 by_contra n
 rcases lt_or_gt_of_ne n with w|w
 · exact arc_ends_ne u e w x j
 exact arc_ends_ne u p w y j.symm

lemma arc_boundary_parameters
  (e : 0<η) (h : η ≤ r) (p : 0<θ)
  (x : s ∈ Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint)
  (m : t ≥ r)
  (v : Bool)
  (j : crossingArc r η s = toComplex (-t) (signedValue θ v)) :
  η = θ ∧ t = r ∧ s = signedEndpoint v := by
 have w := (crossingArc_fit x e h).1.1
 rw[j, toComplex_re] at w
 obtain rfl : t = r := by linarith
 obtain ⟨i, rfl⟩ := exists_endpoint_parameter e h (by rw[j, toComplex_re])
 rw[crossingArc_end] at j
 have := congrArg Complex.im j
 obtain ⟨rfl, rfl⟩ := signedValue_pos_eq e p this
 exact ⟨rfl, rfl, rfl⟩

lemma isCompact_normalSquare (r) : IsCompact (normalSquare r) := by
 refine (isCompact_closedBall (0 : ℂ) (r+r)).of_isClosed_subset
    ((isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)) ?_
 exact fun z h => mem_closedBall_zero_iff.mpr ((Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add h.1 h.2))

lemma eventually_on_product {X : Type}[TopologicalSpace X] {K : Set X}
   (k : IsCompact K) {p : X × ℂ → Prop}
   (v:∀x∈K,∀ᶠy in 𝓝 (x,0),p y):
   ∀ᶠr in 𝓝 (0:ℝ),∀y∈K ×ˢ normalSquare r,p y:= by
 have h:∀ᶠz in 𝓝 (0:ℂ),∀x∈K,p (x,z):=
    k.eventually_uniform_on_compact fun x w => continuous_swap.continuousAt.eventually (v _ w)
 obtain ⟨r, u, o⟩ := Metric.eventually_nhds_iff.mp h
 filter_upwards[eventually_lt_nhds (half_pos u)] with t d y h
 exact o (show dist y.2 (0 : ℂ)<r from by
   rw[dist_zero_right]; exact lt_of_le_of_lt ((Complex.norm_le_abs_re_add_abs_im _).trans
        (add_le_add h.2.1 h.2.2)) (by linarith)) _ h.1

end DifferentialTopology.Handles

end

end

end OAI
