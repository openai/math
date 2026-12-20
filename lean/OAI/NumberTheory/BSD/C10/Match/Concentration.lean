module
public import OAI.NumberTheory.BSD.Prob.Law.Square
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Slope concentration package

Unnormalized means and variances so computations apply also to zero
mass. Compatible with multiplication of laws (convolution) and
change of units.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.Law
open MeasureTheory

/-- Concentration specification with mass, location, variance bound
(before multiplying by the mass). -/
structure Concentrated (m : Law) (d x u : ℝ) : Prop where
  sq : m.Sq
  mass : m.mass = d
  mean : m.mean = d * x
  variance : m.variance ≤ d * u

variable {m n : Law} {d d' x y u v : ℝ}

private theorem moment_eq (h : m.Sq) (hmean : m.mean = m.mass * x) :
    m.second = m.variance + m.mass * x^2 := by
  rw [second_eq h]
  by_cases hz : m.mass = 0
  · simp [hz]
  · rw [show m.avg = x by exact mul_left_cancel₀ hz ((mass_mul_avg m).trans hmean)]

/-- On [0,a], variance ≤ a times the call at the center. -/
theorem variance_le_call {a : ℝ} (lo : m.Lower 0) (hi : m.Upper a)
    (hmean : m.mean = m.mass * x) :
    m.variance ≤ a * m.call x := by
  have h := sq_of_bounds lo hi
  have i := integral_mono_ae (h.int.sub (m.int.const_mul x))
    ((m.call_int x).const_mul a)
    (show (fun t => t^2 - x*t) ≤ᵐ[m.μ] (fun t => a * max (t-x) 0) by
      filter_upwards [lo,hi] with t ht ht'
      rw [show t^2 - x*t = t * (t-x) by ring]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) ht).trans
        (mul_le_mul_of_nonneg_right ht' (le_max_right ..)))
  rw [integral_sub' h.int (m.int.const_mul x), integral_const_mul, integral_const_mul] at i
  change m.second - x * m.mean ≤ a * m.call x at i
  rw [moment_eq h hmean, hmean] at i
  cash only [i]

namespace Concentrated

theorem of_call {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (lo : m.Lower 0) (hi : m.Upper a)
    (hm : m.mass = d) (hmean : m.mean = d * x)
    (hc : m.call (x+δ) ≤ δ * d) :
    m.Concentrated d x (2 * a * δ) := by
  subst d
  refine ⟨sq_of_bounds lo hi, rfl, hmean, (variance_le_call lo hi hmean).trans ?_⟩
  have hl := (le_abs_self _).trans (m.call_lip x (x+δ))
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg, abs_of_nonneg hδ] at hl
  have hh : m.call x ≤ 2*δ*m.mass := by cash only [hc,hl]
  exact (mul_le_mul_of_nonneg_left hh ha).trans_eq (by ring)

theorem one : (1 : Law).Concentrated 1 0 0 := by constructor <;> simp

theorem zero (x u : ℝ) : (0 : Law).Concentrated 0 x u := by constructor <;> simp

variable (h : m.Concentrated d x u)
include h

theorem nonneg : 0 ≤ d := h.mass ▸ m.mass_nonneg

theorem second : m.second ≤ d * (u + x^2) := by
  rw [moment_eq h.sq (by rw [h.mean, h.mass]), h.mass, mul_add]
  exact add_le_add h.variance le_rfl

theorem mono (hu : u ≤ v) : m.Concentrated d x v :=
  { h with variance := h.variance.trans (mul_le_mul_of_nonneg_left hu h.nonneg) }

theorem shift (t : ℝ) : (m.shift t).Concentrated d (x+t) u :=
  ⟨h.sq.shift _, by rw [mass_shift, h.mass], by rw [mean_shift, h.mean, h.mass, mul_add],
    by rw [variance_shift]; exact h.variance⟩

theorem second_shift :
    (m.shift (-x)).second ≤ d * u := by
  simpa using (h.shift (-x)).second

theorem amp {t : ℝ} (ht : 0 ≤ t) : (m.amp t).Concentrated (t*d) x u := by
  refine ⟨h.sq.amp _, by rw [mass_amp _ ht, h.mass], by rw [mean_amp _ ht, h.mean, mul_assoc], ?_⟩
  rw [variance_amp _ ht, mul_assoc]
  exact mul_le_mul_of_nonneg_left h.variance ht

theorem scale (t : ℝ) : (m.scale t).Concentrated d (t*x) (t^2*u) := by
  refine ⟨h.sq.scale _, by rw [mass_scale, h.mass], by rw [mean_scale, h.mean, mul_left_comm], ?_⟩
  rw [variance_scale, mul_left_comm d]
  exact mul_le_mul_of_nonneg_left h.variance (sq_nonneg _)

theorem mul (k : n.Concentrated d' y v) :
    (m*n).Concentrated (d*d') (x+y) (u+v) := by
  refine ⟨h.sq.mul k.sq, by rw [mass_mul, h.mass, k.mass], ?_, ?_⟩
  · rw [mean_mul, h.mass, k.mass, h.mean, k.mean]
    ring
  · rw [variance_mul h.sq k.sq, h.mass, k.mass]
    exact (add_le_add (mul_le_mul_of_nonneg_right h.variance k.nonneg)
      (mul_le_mul_of_nonneg_left k.variance h.nonneg)).trans_eq (by ring)

omit h

theorem prod {ι : Type*} {s : Finset ι} {m : ι → Law} {d x u : ι → ℝ}
    (h : ∀ i ∈ s, (m i).Concentrated (d i) (x i) (u i)) :
    (∏ i ∈ s, m i).Concentrated (∏ i ∈ s, d i) (∑ i ∈ s, x i) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Concentrated
end OAI.NumberTheory.BSD.Law
