module

public import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Elementary polynomial bounds on the unit disk
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open Polynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {x y z : K} {c d : ℝ}

namespace Ultra

lemma add (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x + y‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

lemma sub (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x - y‖ ≤ c := by
  rw [sub_eq_add_neg]
  apply add hx
  rwa [norm_neg]

lemma sum (hc : 0 ≤ c) {ι : Type*} {s : Finset ι} {f : ι → K} (hf : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hf _ (by simp)) (ih (fun i hi => hf i (by simp [hi])))

omit [IsUltrametricDist K] in
lemma mul (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ d) : ‖x * y‖ ≤ c * d := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

omit [IsUltrametricDist K] in
lemma left (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ d) : ‖x * y‖ ≤ d := by
  simpa using mul hx hy

omit [IsUltrametricDist K] in
lemma right (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ c := by
  simpa using mul hx hy

lemma trans (hxy : dist x y ≤ c) (hyz : dist y z ≤ c) : dist x z ≤ c :=
  (dist_triangle_max x y z).trans (max_le hxy hyz)

lemma via (hxy : dist x y ≤ c) (hy : ‖y‖ ≤ c) : ‖x‖ ≤ c := by
  rw [← dist_zero_right] at hy ⊢
  exact trans hxy hy

lemma norm_eq (h : dist x y < ‖y‖) : ‖x‖ = ‖y‖ := by
  apply le_antisymm (via h.le le_rfl)
  have h' := via ((dist_comm y x).trans_le (le_max_left _ _))
    (le_max_right _ ‖x‖)
  exact (le_max_iff.mp h').resolve_left (not_le.mpr h)

end Ultra

def PolyBound (P : K[X]) (c : ℝ) : Prop :=
  ∀ i, ‖P.coeff i‖ ≤ c

namespace PolyBound

variable {P : K[X]}

omit [IsUltrametricDist K] in
lemma nonneg (h : PolyBound P c) : 0 ≤ c := (norm_nonneg _).trans (h 0)

omit [IsUltrametricDist K] in
lemma induction {P : K[X]} {motive : K[X] → Prop} (h : PolyBound P c)
    (zero : motive 0)
    (step : ∀ Q a, PolyBound Q c → ‖a‖ ≤ c → motive Q → motive (Q * X + C a)) :
    motive P := by
  by_cases hz : P = 0
  · rwa [hz]
  have h' : PolyBound (divX P) c := fun i => by rw [coeff_divX]; apply h
  rw [← divX_mul_X_add P]
  exact step _ _ h' (h 0) (induction h' zero step)
termination_by P.degree
decreasing_by exact degree_divX_lt hz

lemma eval (h : PolyBound P c) (hx : ‖x‖ ≤ 1) : ‖P.eval x‖ ≤ c := by
  refine h.induction (motive := fun Q => ‖Q.eval x‖ ≤ c) (by simpa using h.nonneg) ?_
  intro Q a _ ha ih
  rw [eval_add, eval_mul, eval_X, eval_C]
  exact Ultra.add (Ultra.right ih hx) ha

lemma deriv (h : PolyBound P c) : PolyBound (derivative P) c := by
  intro i
  rw [coeff_derivative]
  exact Ultra.right (h _) (by
    simpa using IsUltrametricDist.norm_natCast_le_one (R := K) (i + 1))

lemma dist_eval (h : PolyBound P c) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    dist (P.eval x) (P.eval y) ≤ c * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  refine h.induction (motive := fun Q => ‖Q.eval x - Q.eval y‖ ≤ _) ?_ ?_
  · simpa using mul_nonneg h.nonneg (norm_nonneg (x - y))
  intro Q a hQ _ ih
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [show Q.eval x * x + a - (Q.eval y * y + a) =
    (Q.eval x - Q.eval y) * x + Q.eval y * (x - y) by ring]
  exact Ultra.add (Ultra.right ih hx) (Ultra.mul (hQ.eval hy) le_rfl)

lemma taylor (h : PolyBound P c) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖P.eval x - P.eval y - (derivative P).eval y * (x - y)‖ ≤
      c * dist x y * dist x y := by
  rw [dist_eq_norm]
  refine h.induction (motive := fun Q =>
    ‖Q.eval x - Q.eval y - (derivative Q).eval y * (x - y)‖ ≤ _) ?_ ?_
  · have := h.nonneg
    simp
    positivity
  intro Q a hQ _ ih
  simp only [map_add, derivative_mul, derivative_C, derivative_X,
    eval_add, eval_mul, eval_C, eval_X, mul_one, add_zero]
  convert Ultra.add (Ultra.right ih hy) (Ultra.mul (show ‖Q.eval x - Q.eval y‖ ≤ _
    from by simpa [dist_eq_norm] using hQ.dist_eval hx hy) (le_refl ‖x - y‖)) using 2
  ring

lemma taylor_center (h : PolyBound P c) {r : ℝ} (hz : ‖z‖ ≤ 1) (hr : r ≤ 1)
    (hx : dist x z ≤ r) (hy : dist y z ≤ r) :
    ‖P.eval x - P.eval y - (derivative P).eval z * (x - y)‖ ≤
      c * r * dist x y := by
  have hy' := Ultra.via (hy.trans hr) hz
  have hxy := h.taylor (Ultra.via (hx.trans hr) hz) hy'
  have h₁ := hxy.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Ultra.trans hx ((dist_comm ..).trans_le hy)) h.nonneg) dist_nonneg)
  have hd := (h.deriv.dist_eval hy' hz).trans (mul_le_mul_of_nonneg_left hy h.nonneg)
  rw [dist_eq_norm] at hd
  convert Ultra.add h₁ (Ultra.mul hd (show ‖x - y‖ ≤ dist x y by rw [dist_eq_norm])) using 2
  ring

lemma dist_eval_eq (h : PolyBound P c) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hd : c * dist x y < ‖(derivative P).eval y‖) :
    dist (P.eval x) (P.eval y) = ‖(derivative P).eval y‖ * dist x y := by
  obtain rfl | hn := eq_or_ne x y
  · simp
  rw [dist_eq_norm, dist_eq_norm, ← norm_mul]
  apply Ultra.norm_eq
  rw [dist_eq_norm, norm_mul, ← dist_eq_norm x y]
  exact (h.taylor hx hy).trans_lt
    (mul_lt_mul_of_pos_right hd (dist_pos.mpr hn))

end PolyBound

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
