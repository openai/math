module

public import OAI.Analysis.AsymptoticField.Length
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.RepOn.IntegralRep
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Integral

/-!
# Arctangent and a square-perimeter integral formula

`area_inverse_eq`: given two independent vectors, the inverse of
their area is, up to a factor of pi, an integral of inverse squared
lengths of linear combinations. We use coefficients (1, t) and (t, 1)
along two adjacent edges of the square.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Set
open scoped FastCol

variable [Scale]

/-- Arctangent, by its derivative. -/
def catan (x : 𝓡) := intervalIntegral 0 x (fun y => (1 + y ^ 2)⁻¹)

lemma catan_represents {x : 𝓡} {X} (h : Represents X x) :
    Represents (fun i => Real.arctan (X i)) (catan x) := by
  have hg : RepOn (fun _ y => (1 + y ^ 2)⁻¹) (fun y => (1 + y ^ 2)⁻¹) (uIcc 0 x) :=
    fun _ _ _ hy => (Represents.one.add (hy.pow 2)).inv (by positivity)
  have hc : Continuous (fun y : ℝ => (1 + y ^ 2)⁻¹) :=
    (continuous_const.add (continuous_id'.pow 2)).inv₀
      (fun x => by change 1 + x ^ 2 ≠ 0; positivity)
  refine (hg.intervalIntegral Represents.zero h
    (Filter.Eventually.of_forall fun _ => hc.continuousOn)).congr
      (Filter.Eventually.of_forall fun i => ?_)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => Real.hasDerivAt_arctan' y) (hc.intervalIntegrable _ _)).trans (by simp)

private lemma catan_density : Regular (fun y : 𝓡 => (1 + y ^ 2)⁻¹) :=
  ((RegularOn.const 1).add (RegularOn.id.pow 2)).inv fun _ _ => by positivity

lemma catan_regular : Regular catan :=
  regular_intervalIntegral_right catan_density 0

lemma catan_deriv (x) : HasDerivAt catan ((1 + x ^ 2)⁻¹) x :=
  hasDerivAt_intervalIntegral catan_density.ni 0 x

lemma catan_cd (x v) : HasRegularDerivAlongAt x v catan (v * (1 + x ^ 2)⁻¹) := by
  refine ⟨catan_regular.regAt Filter.univ_mem, ?_⟩
  rw [dirDerivWithin_univ, (catan_deriv x).hasFDerivAt.fderiv]
  rfl

lemma catan_trig (x) :
    ccos (catan x) = 1 / csqrt (1 + x ^ 2) ∧ csin (catan x) = x / csqrt (1 + x ^ 2) := by
  let h := represents_reprSeq x
  have k := (Represents.one.add (h.pow 2)).csqrt
  have ne : csqrt (1 + x ^ 2) ≠ 0 := (csqrt_pos.mpr (by positivity)).ne'
  constructor
  · exact ((catan_represents h).ccos.congr (Filter.Eventually.of_forall fun _ =>
      Real.cos_arctan _)).eq (Represents.one.div k ne)
  · exact ((catan_represents h).csin.congr (Filter.Eventually.of_forall fun _ =>
      Real.sin_arctan _)).eq (h.div k ne)

lemma catan_bound (x) : ‖catan x‖ ≤ 1 := by
  have h : |catan x| ≤ fixed (Real.pi / 2) :=
    (catan_represents (represents_reprSeq x)).abs.le (represents_fixed _)
      (Filter.Eventually.of_forall fun _ =>
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
  rw [← norm_abs_eq_norm]
  exact (AsymptoticField.norm_mono (abs_nonneg _) h).trans_eq (norm_fixed (by positivity))

lemma catan_neg (x) : catan (-x) = -catan x :=
  let h := represents_reprSeq x
  ((catan_represents h.neg).congr (Filter.Eventually.of_forall fun _ => Real.arctan_neg _)).eq
    (catan_represents h).neg

omit [Scale] in
open Real in
private lemma arctan_add_pos {x y : ℝ} (h : 0 < x + y) :
    arctan x + arctan y = π / 2 + arctan ((x * y - 1) / (x + y)) := by
  wlog hx : 0 < x generalizing x y
  · rw [add_comm, mul_comm x y, add_comm x y]
    exact this (by rwa [add_comm]) (h.trans_le (add_le_of_nonpos_left (le_of_not_gt hx)))
  have p : -x⁻¹ * y < 1 := by
    rw [neg_mul, ← mul_neg, inv_mul_lt_iff₀ hx]
    rwa [mul_one, neg_lt_iff_pos_add]
  have id : (-x⁻¹ + y) / (1 - (-x⁻¹) * y) = (x * y - 1) / (x + y) := by
    rw [div_eq_div_iff (sub_pos.mpr p).ne' h.ne']
    field_simp
    ring
  rw [← id, ← arctan_add p, arctan_neg, arctan_inv_of_pos hx]
  abel

lemma catan_add_pos {x y : 𝓡} (h : 0 < x + y) :
    catan x + catan y = cpi / 2 + catan ((x * y - 1) / (x + y)) := by
  have hx := represents_reprSeq x
  have hy := represents_reprSeq y
  have hz := catan_represents (((hx.mul hy).sub Represents.one).div (hx.add hy) h.ne')
  have hp := represents_cpi.div (.ofNat 2) two_ne_zero
  refine (((catan_represents hx).add (catan_represents hy)).congr ?_).eq (hp.add hz)
  exact (Represents.zero.lt (hx.add hy) h).mono fun _ => arctan_add_pos

namespace Perimeter

variable {a b c d : 𝓡}

private lemma side (hb : 0 < b) (e : a * b - c ^ 2 = 1) :
    intervalIntegral (-1) 1 (fun t => (d * (a + 2 * c * t + b * t ^ 2))⁻¹) =
      d⁻¹ * (catan (c + b) + catan (-c + b)) := by
  let F (t : 𝓡) := d⁻¹ * catan (c + b * t)
  have hn : NearlyInternalOn F (uIcc (-1) 1) := (NearlyInternalOn.const _).mul
    (catan_regular.ni.after ((NearlyInternalOn.const _).add
      ((NearlyInternalOn.const _).mul NearlyInternalOn.id)))
  rw [intervalIntegral_eq_sub hn]
  · dsimp only [F]
    rw [mul_one, show c + b * (-1) = -(-c + b) by ring, catan_neg, mul_neg, mul_add, sub_neg_eq_add]
  · intro t _
    have id : a + 2 * c * t + b * t ^ 2 = (1 + (c + b * t) ^ 2) / b := by
      rw [eq_div_iff hb.ne']
      linear_combination e
    have h : HasDerivAt (fun t => c + b * t) b t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul b).const_add c
    rw [id, mul_inv, inv_div, div_eq_inv_mul]
    exact (((catan_deriv _).comp t h).const_mul _).hasDerivWithinAt

private lemma corner (hb : 0 < b) (e : a * b - c ^ 2 = 1) :
    catan (c + b) + catan (c + a) = cpi / 2 + catan c := by
  have id : c + b + (c + a) = (1 + (c + b) ^ 2) / b := by
    rw [eq_div_iff hb.ne']
    linear_combination e
  have pos : 0 < c + b + (c + a) := id.symm ▸ (by positivity : 0 < (1 + (c + b) ^ 2) / b)
  have id' : ((c + b) * (c + a) - 1) / (c + b + (c + a)) = c := by
    rw [div_eq_iff pos.ne']
    linear_combination e
  rw [catan_add_pos pos, id']

/-- Two adjacent edges, for a normalized positive definite quadratic form. -/
lemma total (ha : 0 < a) (hb : 0 < b) (e : a * b - c ^ 2 = 1) (d : 𝓡) :
    intervalIntegral (-1) 1 (fun t => (d * (a + 2 * c * t + b * t ^ 2))⁻¹) +
    intervalIntegral (-1) 1 (fun t => (d * (b + 2 * c * t + a * t ^ 2))⁻¹) = d⁻¹ * cpi := by
  rw [side hb e, side ha (by rwa [mul_comm]), ← mul_add,
    add_add_add_comm, corner hb e, corner hb (by rwa [neg_sq]), catan_neg]
  rw [add_add_add_comm, add_neg_cancel, add_zero, add_halves]

open scoped Matrix

def edge (x y : AsymptoticVector3) :=
  intervalIntegral (-1) 1 (fun t => ((x + t • y) ⬝ᵥ (x + t • y))⁻¹)

private lemma edge_normalize (x y : AsymptoticVector3) {d : 𝓡} (hd : d ≠ 0) :
    edge x y = intervalIntegral (-1) 1 (fun t => (d *
      (x ⬝ᵥ x / d + 2 * (x ⬝ᵥ y / d) * t + (y ⬝ᵥ y / d) * t ^ 2))⁻¹) := by
  apply intervalIntegral_congr
  intro t _
  dsimp only
  rw [dotProduct_add, add_dotProduct, add_dotProduct, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_comm y x]
  simp only [smul_eq_mul]
  congr 1
  field_simp
  ring

end Perimeter

open Perimeter
open scoped Matrix

lemma area_inverse_eq {x y : AsymptoticVector3} (h : x ⨯₃ y ≠ 0) :
    (clen (x ⨯₃ y))⁻¹ = (edge x y + edge y x) * cpi⁻¹ := by
  have hx : x ≠ 0 := by rintro rfl; exact h (by simp)
  have hy : y ≠ 0 := by rintro rfl; exact h (by simp)
  have hd := clen_pos.mpr h
  rw [edge_normalize _ _ hd.ne', edge_normalize _ _ hd.ne', dotProduct_comm y x,
    Perimeter.total (div_pos (asymptoticVector_dot_self_pos hx) hd)
      (div_pos (asymptoticVector_dot_self_pos hy) hd)]
  · rw [mul_assoc, mul_inv_cancel₀ cpi_pos.ne', mul_one]
  · rw [div_mul_div_comm, div_pow, ← sq, ← sub_div, div_eq_one_iff_eq (pow_ne_zero 2 hd.ne'),
      sq_clen, cross_dot_cross, dotProduct_comm y x, sq]

end AsymptoticField

end

end OAI.Analysis
