module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Machine

/-!
# Fee estimates for the side planner
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Plan

open Film
open Real (log exp)

variable {O : Type} [CommRing O]

variable {P : Params O} {A : Type} {g M : ℝ}

lemma light (hm : 1 ≤ M) {c : Cut} {r : ℝ} (hr : exp r ≤ c.dir.sign * c.r) :
    (c.edge M).mass ≤ (Cone.broad hm).arch * 54 * exp (-(2*r)) := by
  have hMp : 0 < M := by linarith
  have hr' : M * exp r ≤ (c.edge M).dir.sign * (c.edge M).slope := by
    refine (mul_le_mul_of_nonneg_left hr hMp.le).trans ?_
    simp [Cut.edge,mul_left_comm]
  calc
    _ ≤ 1 / (c.edge M).slope ^ 2 := Edge.mass_bound _ (lt_of_lt_of_le (by positivity) hr')
    _ ≤ 1 / (M * exp r)^2 := by
      rw [show (c.edge M).slope ^ 2 = ((c.edge M).dir.sign * (c.edge M).slope)^2 by
        simp [mul_pow]]
      gcongr
    _ = (1 / (54*M^2)) * 54 * exp (-(2*r)) := by
      rw [Real.exp_neg, two_mul,Real.exp_add]
      field_simp
    _ ≤ _ := by gcongr; apply Cone.broad_lower

lemma excess (hm : 1 ≤ M) (hg : 100 ≤ g) {c : Cut} {r x : ℝ}
    (hr : exp r ≤ c.dir.sign * c.r) (hx : x ≤ exp (2*r-4*g)) :
    (c.edge M).mass * x ≤ exp (-g) * (Cone.broad hm).arch / 2 := by
  calc
    _ ≤ (c.edge M).mass * exp (2*r-4*g) :=
      mul_le_mul_of_nonneg_left hx (Edge.mass_pos _).le
    _ ≤ ((Cone.broad hm).arch * 54 * exp (-(2*r))) * exp (2*r-4*g) := by
      gcongr; apply light hm hr
    _ = (Cone.broad hm).arch * (108 * exp (-(4*g))) / 2 := by
      rw [mul_assoc,← Real.exp_add]
      ring_nf
    _ ≤ _ := by
      have ha := (Cone.broad hm).arch_pos
      rw [mul_comm (exp (-g))]
      gcongr
      calc
        _ ≤ exp (3*g) * exp (-(4*g)) := by
          gcongr; linarith [Real.add_one_le_exp (3*g)]
        _ = _ := by rw [← Real.exp_add]; ring_nf


lemma log_clip {b : Frame O} (hg : 100 ≤ g) (hd : (Fintype.card b.Index : ℝ) ≤ exp g) :
    points b ⌊exp g⌋₊ ≤ exp (2*(5*g)-4*g) := by
  have h := Real.add_one_le_exp g
  rw [show (2*(5*g)-4*g) = g+5*g by ring,Real.exp_add,points]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
    (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)
  calc
    _ ≤ (2*⌊exp g⌋₊ + 1 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ ≤ exp g * exp g := by nlinarith [Nat.floor_le (Real.exp_pos g).le]
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

lemma log_split {b : Frame O} {n : ℕ} (hn : exp (8*g) ≤ n)
    (hd : (Fintype.card b.Index : ℝ) ≤ exp g) :
    points b (⌊exp g⌋₊ + n) - points b n ≤ exp (2*(-g)-4*g) := by
  rw [points,points,← mul_sub,show (2*(-g)-4*g) = g+(g-8*g) by ring,Real.exp_add]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
    (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)
  rw [← Real.log_div (by positivity) (by positivity),Real.exp_sub]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [Nat.cast_add, div_sub_one (by positivity)]
  field_simp
  nlinarith [Nat.floor_le (Real.exp_pos g).le, Real.exp_pos g, Real.exp_pos (8*g)]


lemma width_split (hg : 100 ≤ g) :
    (⌊exp g⌋₊ : ℝ) + ⌈exp (8*g)⌉₊ ≤ exp (10*g) := by
  rw [show 10*g = 2*g + 8*g by ring, Real.exp_add]
  have he := Real.add_one_le_exp (2*g)
  have h : exp g ≤ exp (8*g) := Real.exp_le_exp.mpr (by linarith)
  nlinarith [Real.add_one_le_exp g, Nat.floor_le (Real.exp_pos g).le,
    Nat.ceil_lt_add_one (Real.exp_pos (8*g)).le]


end Plan

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
