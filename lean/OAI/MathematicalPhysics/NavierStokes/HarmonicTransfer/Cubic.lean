module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
public import OAI.Analysis.AsymptoticField.Scalar
public import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import Mathlib.Tactic.LinearCombination

/-!
# Small-root calculus

A scalar primitive for the layer construction. We will need to invert volume
and to normalize strand lengths in several different field algebras, always
at a consistent branch. Both operations use the same cubic solver.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Cub

open Analysis.AsymptoticField Filter Topology

variable {R : Type*} [NormedCommRing R]

def rhs (a b c x : R) := a + b * x ^ 2 + c * x ^ 3

def approx (a b c : R) : ℕ → R
  | 0 => 0
  | n + 1 => rhs a b c (approx a b c n)

/-- Solve `x = a + b x² + c x³` in the open unit ball (in the
complete ultrametric case, with `a` small and `b`, `c` bounded by one). -/
def root (a b c : R) := limUnder atTop (approx a b c)

variable [IsUltrametricDist R] {a b c x y : R} {r : ℝ}

private lemma coeff (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hr : r ≤ 1)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖b * (x + y) + c * (x * (x + y) + y * y)‖ ≤ r :=
  um_add (um_mul_left hb (um_add hx hy))
    (um_mul_left hc (um_add (um_mul_left (hx.trans hr) (um_add hx hy))
      (um_mul_left (hy.trans hr) hy)))

omit [IsUltrametricDist R] in
private lemma base : rhs a b c 0 = a := by simp [rhs]

theorem norm_sub_rhs (a : R) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hr : r ≤ 1)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖rhs a b c x - rhs a b c y‖ ≤ r * ‖x - y‖ := by
  rw [show rhs a b c x - rhs a b c y = (b * (x + y) + c * (x * (x + y) + y * y)) * (x - y) by
    unfold rhs; ring]
  exact norm_mul_le_of_le (coeff hb hc hr hx hy) le_rfl

theorem unique (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (h : x - (b * x ^ 2 + c * x ^ 3) = y - (b * y ^ 2 + c * y ^ 3)) : x = y := by
  have h' : rhs 0 b c x - rhs 0 b c y = x - y := by
    simpa only [rhs, zero_add] using (sub_eq_sub_iff_sub_eq_sub.mp h).symm
  have hr := max_lt hx hy
  have hh := norm_sub_rhs 0 hb hc hr.le (le_max_left ..) (le_max_right ..)
  rw [h'] at hh
  by_contra hne
  exact hh.not_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hr)

variable (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)

section Solve
include ha hb hc

theorem norm_approx (n) : ‖approx a b c n‖ ≤ ‖a‖ := by
  induction n with
  | zero => exact norm_zero.trans_le (norm_nonneg _)
  | succ _ ih =>
    refine um_transfer (y := rhs a b c _) (by rw [base])
      (norm_sub_rhs a hb hc ha.le ih (by simp)) ?_
    rw [sub_zero]
    exact mul_le_of_le_one_right (norm_nonneg _) (ih.trans ha.le)

variable [CompleteSpace R]

theorem tendsto : Tendsto (approx a b c) atTop (𝓝 (root a b c)) := by
  have hd : CauchySeq (approx a b c) := by
    refine cauchySeq_of_le_geometric ‖a‖ ‖a‖ ha fun n => ?_
    rw [dist_eq_norm]
    induction n with
    | zero => simp [approx, base]
    | succ n ih =>
      rw [pow_succ']
      refine (norm_sub_rhs a hb hc ha.le (norm_approx ha hb hc n)
        (norm_approx ha hb hc (n + 1))).trans
          (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  obtain ⟨_, h⟩ := cauchySeq_tendsto_of_complete hd
  rwa [root, h.limUnder_eq]

theorem norm_root : ‖root a b c‖ ≤ ‖a‖ :=
  le_of_tendsto' (tendsto ha hb hc).norm (norm_approx ha hb hc)

theorem root_eq : root a b c = a + b * (root a b c) ^ 2 + c * (root a b c) ^ 3 :=
  tendsto_nhds_unique ((tendsto ha hb hc).comp (tendsto_add_atTop_nat 1))
    ((show Continuous (rhs a b c) by unfold rhs; fun_prop).continuousAt.tendsto.comp
      (tendsto ha hb hc))

/-- Propagate closed estimates and identities through the small root. -/
theorem induction {P : R → Prop} (hp : IsClosed {x | P x}) (h0 : P 0)
    (hs : ∀ x, P x → P (a + b * x ^ 2 + c * x ^ 3)) : P (root a b c) := by
  refine hp.mem_of_tendsto (tendsto ha hb hc) (Eventually.of_forall fun n => ?_)
  induction n with
  | zero => exact h0
  | succ _ ih => exact hs _ ih

end Solve

variable [Scale]

@[fun_prop] theorem disc_root [CompleteSpace R] [NormedAlgebra 𝓡 R] {a b c : 𝓡 → R}
    (da : Disc a) (db : Disc b) (dc : Disc c)
    (ha : ∀ z, ‖z‖ < 1 → ‖a z‖ < 1) (hb : ∀ z, ‖z‖ < 1 → ‖b z‖ ≤ 1)
    (hc : ∀ z, ‖z‖ < 1 → ‖c z‖ ≤ 1) :
    Disc (fun z => root (a z) (b z) (c z)) := by
  refine Disc.of_tendsto (f := fun n z => approx (a z) (b z) (c z) n)
    (fun n => ?_) (fun z hz => tendsto (ha z hz) (hb z hz) (hc z hz))
  induction n with
  | zero => exact Disc.const _
  | succ _ ih => exact (da.add (db.mul (ih.pow 2))).add (dc.mul (ih.pow 3))

/-! ## Square root of near-unit -/

variable [NormedAlgebra 𝓒 R]

def half : R := algebraMap 𝓒 R (2⁻¹)

/-- Square root near one in a 𝓒-algebra. -/
def sqrt (x : R) : R :=
  1 + root (half * (x - 1)) (-half) 0

omit [IsUltrametricDist R] in
theorem two_mul_half : 2 * (half : R) = 1 := by
  rw [half, ← map_ofNat (algebraMap 𝓒 R), ← map_mul, mul_inv_cancel₀, map_one]
  exact two_ne_zero

variable [NormOneClass R]

section

omit [IsUltrametricDist R]

theorem norm_half : ‖(half : R)‖ = 1 := by
  rw [half, norm_algebraMap, norm_inv, norm_ofNat_col, inv_one, norm_one, mul_one]

theorem half_small (hx : ‖x - 1‖ < 1) : ‖half * (x - 1)‖ < 1 :=
  (um_mul_left norm_half.le le_rfl).trans_lt hx

private lemma neg_half_le : ‖-(half : R)‖ ≤ 1 := by rw [norm_neg, norm_half]

end

theorem sq_inj (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (h : (1 + x) ^ 2 = (1 + y) ^ 2) : x = y := by
  refine unique (b := -half) (c := 0) neg_half_le (by simp) hx hy ?_
  linear_combination half * h - (x - y) * (two_mul_half (R := R))

theorem sqrt_induction [CompleteSpace R] {P : R → Prop}
    (h : ‖x - 1‖ < 1) (closed : IsClosed {y | P y}) (h0 : P 0)
    (step : ∀ y, P y → P (half * ((x - 1) - y * y))) :
    P (sqrt x - 1) := by
  rw [sqrt, add_sub_cancel_left]
  refine induction (half_small h) neg_half_le (by simp) closed h0 fun y hy => ?_
  rw [zero_mul, add_zero, sq, neg_mul, ← sub_eq_add_neg, ← mul_sub]
  exact step y hy

variable [CompleteSpace R]

theorem norm_sqrt_sub_one (hx : ‖x - 1‖ < 1) : ‖sqrt x - 1‖ ≤ ‖x - 1‖ := by
  rw [sqrt, add_sub_cancel_left]
  exact (norm_root (half_small hx) neg_half_le (by simp)).trans
    (um_mul_left norm_half.le le_rfl)

omit [IsUltrametricDist R] [NormOneClass R] [CompleteSpace R] in
private theorem sqrt_aux {y : R}
    (h : y = half * (x - 1) + -half * y ^ 2) : (1 + y) ^ 2 = x := by
  linear_combination 2 * h + (x - 1 - y ^ 2) * (two_mul_half (R := R))

theorem sq_sqrt (hx : ‖x - 1‖ < 1) : (sqrt x) ^ 2 = x := by
  unfold sqrt
  refine sqrt_aux ?_
  simpa using root_eq (b := -half) (c := 0) (half_small hx)
    neg_half_le (by simp)

@[fun_prop] theorem disc_sqrt [NormedAlgebra 𝓡 R] {x : 𝓡 → R}
    (dx : Disc x) (hx : ∀ z, ‖z‖ < 1 → ‖x z - 1‖ < 1) :
    Disc (fun z => sqrt (x z)) := by
  unfold sqrt
  refine (Disc.const 1).add (disc_root ((Disc.const _).mul (dx.sub (Disc.const _)))
    (Disc.const _) (Disc.const _) (fun z hz => half_small (hx z hz))
    (fun _ _ => neg_half_le) ?_)
  simp

/-- Normalization on the positive branch (positive real part). -/
theorem unit_inj {x y z : 𝓒} (hx : z * x ^ 2 = 1) (hy : z * y ^ 2 = 1)
    (u : 0 < cre x) (v : 0 < cre y) : x = y := by
  have ne := left_ne_zero_of_mul_eq_one hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ ne (hx.trans hy.symm)) with e | e
  · exact e
  · rw [e, map_neg] at u
    exact (u.not_gt (neg_lt_zero.mpr v)).elim

end HarmonicTransfer.Cub

namespace HarmonicTransfer.FiberEquations.Page

open Analysis.AsymptoticField

/-- After normalizing the cubic by its linear coefficient, the derivative
is close to one at small heights. -/
lemma delta_small {A : Type*} [NormedCommRing A] [IsUltrametricDist A] {q c h : A}
    (hq : ‖q‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hh : ‖h‖ < 1) : ‖2 * q * h + 3 * c * h ^ 2‖ < 1 := by
  rw [show 2 * q * h + 3 * c * h ^ 2 = q * (h + h) + c * (h * (h + h) + h * h) by ring]
  exact (Cub.coeff hq hc hh.le le_rfl le_rfl).trans_lt hh

end HarmonicTransfer.FiberEquations.Page

end

end OAI.MathematicalPhysics.NavierStokes
