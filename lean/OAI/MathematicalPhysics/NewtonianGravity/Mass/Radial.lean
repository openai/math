module

import Mathlib.Analysis.Convex.Deriv
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import Mathlib.Tactic.LinearCombination

public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs
public import Mathlib.Analysis.Convex.Function

/-!
# Radial inequalities and anomalous ends

Paper I §2.1, and no-return estimates also used in Paper IV. All quantities are in the
laboratory frame. To use centered inertia, simply apply the result to the centered orbit.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass

open Filter Topology

variable {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι} {s : Side} {z : Phase ι d}

section

variable {S : Set ℝ} {f g h : ℝ → ℝ}

lemma convex_of_derivs (hs : Convex ℝ S)
    (hf : ∀ t ∈ S, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ S, HasDerivAt g (h t) t)
    (hh : ∀ t ∈ S, 0 ≤ h t) : ConvexOn ℝ S f :=
  convexOn_of_hasDerivWithinAt2_nonneg (f' := g) (f'' := h) hs
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hh t (interior_subset ht))

lemma convex_tangent (hc : ConvexOn ℝ S f) {x y g : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hd : HasDerivAt f g x) :
    g * (y - x) ≤ f y - f x := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [← le_div_iff₀ (sub_pos.mpr h), ← slope_def_field, ← hd.deriv]
    exact hc.deriv_le_slope hx hy h hd.differentiableAt
  · rw [sub_self, mul_zero, sub_self]
  · rw [← div_le_iff_of_neg (sub_neg.mpr h), ← slope_def_field, ← hd.deriv, slope_comm]
    exact hc.slope_le_deriv hy hx h hd.differentiableAt

end

private lemma time_sq (s : Side) (t : ℝ) : s.time t ^ 2 = t ^ 2 := by
  cases s
  · rfl
  · exact neg_sq t

namespace Pos

variable (hm : m.Pos)
include hm

omit hm in
private lemma corrected_deriv {t : ℝ} (ht : t ∈ (m.vf d).times z) :
    HasDerivAt (fun t => m.inertia ((m.vf d).flow t z).1 - m.H z * t ^ 2)
      (2 * (m.pairing ((m.vf d).flow t z).1 ((m.vf d).flow t z).2 - m.H z * t)) t := by
  have h : HasDerivAt (fun x => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  rw [mul_sub, mul_left_comm 2 (m.H z)]
  exact (m.hasDerivAt_inertia ht).sub (h.const_mul _)

/-- Convexity after subtracting an energy quadratic. -/
lemma convexOn_inertia (z : Phase ι d) :
    ConvexOn ℝ ((m.vf d).times z)
      (fun t => m.inertia ((m.vf d).flow t z).1 - m.H z * t ^ 2) := by
  refine convex_of_derivs (h := fun t => 2 * m.K ((m.vf d).flow t z).2)
    ((m.vf d).ordConnected_times z).convex (fun _ ht => corrected_deriv ht)
    (fun t ht => ?_) (fun _ _ => mul_nonneg zero_le_two (hm.K_nonneg _))
  have h := (m.hasDerivAt_pairing ht).sub ((hasDerivAt_id' t).const_mul (m.H z))
  rw [mul_one, add_sub_cancel_right] at h
  exact h.const_mul _

/-- Integrated Lagrange–Jacobi inequality. -/
lemma virial {t : ℝ} (ht : t ∈ (m.vf d).times z) :
    m.inertia ((m.vf d).flow t z).1 - m.inertia z.1 + m.H z * t ^ 2 ≤
      2 * t * m.pairing ((m.vf d).flow t z).1 ((m.vf d).flow t z).2 := by
  have h0 := (m.vf d).zero_mem_times.mpr ((m.vf d).mem_dom ht)
  have h := convex_tangent (hm.convexOn_inertia z) ht h0 (corrected_deriv ht)
  rw [VF.flow_zero] at h
  linear_combination h

/-- Past the energy-dependent quadratic envelope, the system has at least
a fixed fraction of the "ballistic" radial speed (with appropriate time orientation). -/
lemma speed_far {t : ℝ} (ht : t ∈ (m.vf d).times z)
    (h : 2 * (m.inertia z.1 + |m.H z| * t ^ 2) ≤ m.inertia ((m.vf d).flow t z).1) :
    m.radius ((m.vf d).flow t z).1 ≤ 4 * t * m.radSpeed ((m.vf d).flow t z) := by
  have hv := hm.virial ht
  generalize (m.vf d).flow t z = y at *
  rcases (m.radius_nonneg y.1).eq_or_lt with he | hr
  · rw [radSpeed, ← he, div_zero, mul_zero]
  · rw [radSpeed, ← mul_div_assoc, le_div_iff₀ hr, ← sq, hm.radius_sq]
    have H := mul_le_mul_of_nonneg_right (neg_abs_le (m.H z)) (sq_nonneg t)
    linear_combination 2 * hv + h + 2 * H

omit hm in
private lemma chord {I : ℝ → ℝ} {H v x : ℝ} {S : Set ℝ}
    (hc : ConvexOn ℝ S (fun t => I t - H * t ^ 2)) (hz : 0 ∈ S) (hv : v ∈ S)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hIv : 0 ≤ I v)
    (h : 2 * (I 0 + |H| * v ^ 2) ≤ I (x * v)) :
    I (x * v) ≤ I v := by
  have hn := sub_nonneg.mpr hx'
  have hc' : I (x * v) ≤ (1 - x) * (I 0 - x * H * v ^ 2) + x * I v := by
    have hh := hc.2 hz hv hn hx (sub_add_cancel ..)
    rw [smul_zero, zero_add, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hh
    linear_combination hh
  by_contra! hf
  have hg : I 0 - x * H * v ^ 2 < I (x * v) := by
    have hH : x * -H ≤ |H| :=
      (mul_le_mul_of_nonneg_left (neg_le_abs _) hx).trans
        (mul_le_of_le_one_left (abs_nonneg _) hx')
    linear_combination h / 2 + (hIv.trans_lt hf) / 2 +
      mul_le_mul_of_nonneg_right hH (sq_nonneg v)
  exact hc'.not_gt (convex_Iio _ (Set.mem_Iio.mpr hg) (Set.mem_Iio.mpr hf) hn hx (sub_add_cancel ..))

/-- If inertia is sufficiently large at one elapsed time `t`, it stays at least this
large up to a prescribed horizon `L`, and can then be controlled by kinetic energy.
The chord inequality for the corrected inertia gives the former; `speed_far` gives
the latter. -/
lemma no_return {t u L : ℝ}
    (ht : 0 ≤ t) (htu : t ≤ u) (huL : u ≤ L) (hu : s.time u ∈ (m.vf d).times z)
    (h : 2 * (m.inertia z.1 + |m.H z| * L ^ 2) ≤ m.inertia ((m.vf d).flow (s.time t) z).1) :
    m.inertia ((m.vf d).flow (s.time t) z).1 ≤ m.inertia ((m.vf d).flow (s.time u) z).1 ∧
    m.inertia ((m.vf d).flow (s.time u) z).1 ≤ 32 * L ^ 2 * m.K ((m.vf d).flow (s.time u) z).2 := by
  have hu0 := ht.trans htu
  have hL : s.time u ^ 2 ≤ L ^ 2 := (time_sq ..).trans_le (pow_le_pow_left₀ hu0 huL _)
  have h' : 2 * (m.inertia z.1 + |m.H z| * s.time u ^ 2) ≤ _ :=
    (mul_le_mul_of_nonneg_left (by gcongr) zero_le_two).trans h
  have hI : m.inertia ((m.vf d).flow (s.time t) z).1 ≤
      m.inertia ((m.vf d).flow (s.time u) z).1 := by
    rcases htu.eq_or_lt with rfl | htu
    · exact le_rfl
    have h0 := (m.vf d).zero_mem_times.mpr ((m.vf d).mem_dom hu)
    have hu' := ht.trans_lt htu
    have he : t / u * s.time u = s.time t := by
      cases s
      · exact div_mul_cancel₀ _ hu'.ne'
      · exact (mul_neg ..).trans (congrArg Neg.neg (div_mul_cancel₀ _ hu'.ne'))
    rw [← he] at h' ⊢
    refine chord (hm.convexOn_inertia z) h0 hu (div_nonneg ht hu0)
      ((div_le_one hu').mpr htu.le) (hm.inertia_nonneg _) ?_
    rwa [VF.flow_zero]
  refine ⟨hI, ?_⟩
  have hr := hm.speed_far hu (h'.trans hI)
  rw [← hm.radius_sq]
  apply (pow_le_pow_left₀ (m.radius_nonneg _) hr 2).trans
  rw [mul_pow, mul_pow]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hL (sq_nonneg _))
    (hm.radSpeed_sq_le _) (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq
  ring

end Pos

namespace Anomalous

variable (h : m.Anomalous s z)
include h

lemma mem : z ∈ ordinary :=
  h.elim (fun h => h.1) (fun h => h.1)

lemma tendsto_diameter :
    Tendsto (fun t => diameter ((m.vf d).flow (s.time t) z).1)
      ((m.vf d).endFilter s z) atTop := by
  rcases h with h | h
  · rw [VF.endFilter, h.2.1, endFilter_top]
    exact (h.2.2.atTop_mul_atTop₀ tendsto_id).congr' ((eventually_gt_atTop 0).mono
      fun _ ht => div_mul_cancel₀ _ ht.ne')
  · exact h.2.2

lemma tendsto_diameter_div :
    Tendsto (fun t => diameter ((m.vf d).flow (s.time t) z).1 / t)
      ((m.vf d).endFilter s z) atTop := by
  rcases h with h | h
  · rw [VF.endFilter, h.2.1, endFilter_top]
    exact h.2.2
  · have hT := ENNReal.toReal_pos ((m.vf d).life_pos s h.1).ne' h.2.1
    simp only [div_eq_mul_inv]
    apply h.2.2.atTop_mul_pos (inv_pos.mpr hT)
    rw [VF.endFilter, endFilter_of_ne_top h.2.1]
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).inv₀ hT.ne'

variable [Nontrivial ι] (hm : m.Pos)
include hm

lemma tendsto_radius :
    Tendsto (fun t => m.radius ((m.vf d).flow (s.time t) z).1)
      ((m.vf d).endFilter s z) atTop := by
  have hc := div_pos zero_lt_two (Real.sqrt_pos.2 hm.minMass_pos)
  exact tendsto_atTop_mono' _
    (Eventually.of_forall fun _ => (div_le_iff₀' hc).mpr (hm.diameter_le_radius _))
    (h.tendsto_diameter.atTop_div_const hc)

lemma tendsto_radius_div :
    Tendsto (fun t => m.radius ((m.vf d).flow (s.time t) z).1 / t)
      ((m.vf d).endFilter s z) atTop := by
  have hc := div_pos zero_lt_two (Real.sqrt_pos.2 hm.minMass_pos)
  refine tendsto_atTop_mono' _ ?_ (h.tendsto_diameter_div.atTop_div_const hc)
  filter_upwards [(m.vf d).eventually_time_mem_times s h.mem] with t ht
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right
    ((div_le_iff₀' hc).mpr (hm.diameter_le_radius _)) ht.1.le

lemma tendsto_radSpeed :
    Tendsto (fun t => s.time (m.radSpeed ((m.vf d).flow (s.time t) z)))
      ((m.vf d).endFilter s z) atTop := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have sqTop := tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)
  have hd := h.tendsto_radius_div hm
  refine tendsto_atTop_mono' _ ?_ (hd.atTop_div_const h4)
  filter_upwards [(m.vf d).eventually_time_mem_times s h.mem,
    (sqTop.comp (h.tendsto_radius hm)).eventually (eventually_ge_atTop (4 * m.inertia z.1)),
    (sqTop.comp hd).eventually (eventually_ge_atTop (4 * |m.H z|))]
    with t ht h₁ h₂
  rw [Function.comp_apply, div_pow, le_div_iff₀ (pow_pos ht.1 _)] at h₂
  rw [Function.comp_apply] at h₁
  have hmul (x : ℝ) : 4 * t * s.time x = 4 * s.time t * x := by cases s <;> simp
  rw [div_right_comm, div_div, div_le_iff₀' (mul_pos h4 ht.1), hmul]
  apply hm.speed_far ht.2
  rw [time_sq]
  rw [hm.radius_sq] at h₁ h₂
  linear_combination h₁ / 2 + h₂ / 2

lemma tendsto_K :
    Tendsto (fun t => m.K ((m.vf d).flow (s.time t) z).2)
      ((m.vf d).endFilter s z) atTop := by
  refine tendsto_atTop_mono' _ ?_
    (((tendsto_pow_atTop (n := 2) (by decide)).comp (h.tendsto_radSpeed hm)).atTop_div_const
      zero_lt_two)
  refine Eventually.of_forall fun t => ?_
  simp only [Function.comp_apply, time_sq]
  exact (div_le_iff₀' zero_lt_two).mpr (hm.radSpeed_sq_le _)

lemma tendsto_U :
    Tendsto (fun t => m.U ((m.vf d).flow (s.time t) z).1)
      ((m.vf d).endFilter s z) atTop := by
  refine ((h.tendsto_K hm).atTop_add (tendsto_const_nhds (x := -m.H z))).congr fun t => ?_
  rw [m.K_eq_H_add_U ((m.vf d).flow (s.time t) z), H_flow, add_right_comm,
    add_neg_cancel, zero_add]

lemma tendsto_minSep :
    Tendsto (fun t => minSep ((m.vf d).flow (s.time t) z).1)
      ((m.vf d).endFilter s z) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => minSep_nonneg _) ?_
    ((h.tendsto_U hm).const_div_atTop (m.total ^ 2 / 2))
  filter_upwards [(m.vf d).eventually_time_mem_times s h.mem] with t ht
  have ho := m.flow_ordinary ht.2
  rw [le_div_iff₀' (hm.U_pos ho), ← le_div_iff₀ (minSep_pos_iff.mpr ho), div_div]
  exact hm.U_le ho

end Anomalous
end OAI.MathematicalPhysics.NewtonianGravity.Mass
