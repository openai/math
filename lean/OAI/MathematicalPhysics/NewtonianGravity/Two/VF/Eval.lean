module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Tensor
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Reg

/-!
# Evaluating packed polynomials

Here we define jet-valued evaluation, explicitly as a sum of monomials.
`raw` uses raw integer coefficients; `Packed.eval` scales the result back
from fixed point. The packed input has no validity requirements: *any*
bit string specifies a polynomial.

We give the estimates needed for enclosure arithmetic. We mostly estimate
at the raw scale (`Near x y e` means close with an integer cost).
For example `near_raw_mul` controls the error between the big integer
product and the actual product, using the tail bounds from `Tensor`.

There are two uses of evaluation:

* to specify actual solution approximations and frame data in the BVP
  (evaluated even a little off-center in the last variable, and with
  exact differentiation in the fourth variable);
* for the centers of polynomial enclosures (evaluated at "valid"
  variables, i.e., in closed unit balls and with nilpotency in the
  last variable).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

open Finset Kronecker

variable {α : Type*} {b : Box}

/-- Convert from the fixed point units. -/
def units (n : ℕ) : ℝ := (n : ℝ) / scale

/-- Jet arguments for evaluation. -/
structure Vars where
  m : Jet
  y : Jet
  s : Jet
  t : Jet
  h : Jet

namespace Vars

variable {v : Vars}

structure Valid (v : Vars) : Prop where
  m : ‖v.m‖ ≤ 1
  y : ‖v.y‖ ≤ 1
  s : ‖v.s‖ ≤ 1
  t : ‖v.t‖ ≤ 1
  h : ‖v.h‖ ≤ 1
  nil : v.h * v.h = 0

def flip (v : Vars) : Vars := { v with h := -v.h }

theorem Valid.flip (hv : v.Valid) : v.flip.Valid :=
  ⟨hv.m, hv.y, hv.s, hv.t, (norm_neg _).trans_le hv.h, (neg_mul_neg _ _).trans hv.nil⟩

theorem Valid.setT (hv : v.Valid) {t : Jet} (ht : ‖t‖ ≤ 1) : Valid { v with t } :=
  ⟨hv.m, hv.y, hv.s, ht, hv.h, hv.nil⟩

end Vars

namespace Kronecker

def mon₄ (v : Vars) (d : Deg) :=
  v.m ^ d.m * v.y ^ d.y * v.s ^ d.s * v.t ^ d.t

def mon (v : Vars) (d : Deg) := mon₄ v d * v.h ^ d.h

def raw (b : Box) (p : ℕ) (v : Vars) := dot b p (mon v)

def rawDt (b : Box) (p : ℕ) (v : Vars) :=
  ∑ d ∈ terms b, dcoef b p d • mon v d.lowerT

end Kronecker

/-- Exact polynomial evaluation in jet arithmetic. -/
def Packed.eval (p : Packed b) (v : Vars) : Jet :=
  (scale : ℝ)⁻¹ • raw b p.bits v

/-- Evaluation of the derivative (in `t`). -/
def Packed.evalDt (p : Packed b) (v : Vars) : Jet :=
  (scale : ℝ)⁻¹ • rawDt b p.bits v

/-! ### Scale and cost lemmas -/

namespace Kronecker

theorem scale_pos : 0 < scale := by decide
theorem scale_pos' : 0 < (scale : ℝ) := Nat.cast_pos.mpr scale_pos

end Kronecker

namespace units
variable {m n : ℕ}

theorem nonneg (n : ℕ) : 0 ≤ units n :=
  div_nonneg (Nat.cast_nonneg _) scale_pos'.le

theorem pos (h : 0 < n) : 0 < units n :=
  div_pos (Nat.cast_pos.mpr h) scale_pos'

theorem mono (h : m ≤ n) : units m ≤ units n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) scale_pos'.le

theorem le_units {x : ℝ} : x ≤ units n ↔ scale * x ≤ n := le_div_iff₀' scale_pos'

theorem cancel (n : ℕ) : scale * units n = (n : ℝ) :=
  mul_div_cancel₀ _ scale_pos'.ne'

theorem zero : units 0 = 0 := by rw [units, Nat.cast_zero, zero_div]

theorem add (m n) : units (m + n) = units m + units n := by
  rw [units, Nat.cast_add, add_div]; rfl

theorem mul (m n) : units (m * n) = m * units n := by
  rw [units, Nat.cast_mul, mul_div_assoc]; rfl

theorem scale : units scale = 1 := div_self scale_pos'.ne'

theorem half : units (Kronecker.scale / 2) = 1 / 2 := by
  have h := mul 2 (Kronecker.scale / 2)
  rw [show 2 * (Kronecker.scale / 2) = Kronecker.scale from rfl, scale, Nat.cast_ofNat] at h
  rw [eq_div_iff two_ne_zero, mul_comm, ← h]

end units

namespace Kronecker

theorem norm_z (c : ℤ) (x : Jet) : ‖c • x‖ = c.natAbs * ‖x‖ := by
  rw [norm_zsmul ℝ, Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]

theorem norm_scaled (n : ℕ) (x : Jet) : ‖(n : ℝ) • x‖ = n * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]

def Near (x y : Jet) (e : ℕ) : Prop := ‖x - y‖ ≤ e

namespace Near

variable {x y z x' y' : Jet} {e f n m : ℕ}

theorem refl (x) : Near x x 0 := by rw [Near, sub_self, norm_zero, Nat.cast_zero]

theorem symm (h : Near x y e) : Near y x e :=
  (norm_sub_rev y x).trans_le h

theorem mono (h : Near x y e) (le : e ≤ f) : Near x y f :=
  le_trans h (Nat.cast_le.mpr le)

theorem norm_left (h : Near x y e) (hy : ‖y‖ ≤ n) : ‖x‖ ≤ (↑(n + e) : ℝ) := by
  rw [Nat.cast_add, add_comm]
  exact (norm_le_norm_sub_add x y).trans (add_le_add h hy)

theorem add (h : Near x y e) (h' : Near x' y' f) :
    Near (x + x') (y + y') (e + f) := by
  rw [Near, add_sub_add_comm, Nat.cast_add]
  exact (norm_add_le _ _).trans (add_le_add h h')

theorem neg (h : Near x y e) : Near (-x) (-y) e := by
  rw [Near, neg_sub_neg]; exact h.symm

theorem trans (h : Near x y e) (h' : Near y z f) : Near x z (e + f) := by
  rw [Near, ← sub_add_sub_cancel x y z, Nat.cast_add]
  exact (norm_add_le _ _).trans (add_le_add h h')

theorem sum {s : Finset α} {a b : α → Jet} {c : α → ℕ}
    (h : ∀ i ∈ s, Near (a i) (b i) (c i)) :
    Near (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  rw [Near, ← sum_sub_distrib, Nat.cast_sum]
  exact norm_sum_le_of_le _ h

theorem mul_right (h : Near x y e) (hz : ‖z‖ ≤ n) : Near (x * z) (y * z) (e * n) := by
  rw [Near, ← sub_mul, Nat.cast_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul h hz (norm_nonneg _) (Nat.cast_nonneg _))

theorem mul (h : Near x y e) (h' : Near x' y' f)
    (hy : ‖y‖ ≤ n) (hy' : ‖y'‖ ≤ m) :
    Near (x * x') (y * y') (e * m + f * (n + e)) := by
  rw [add_comm]
  refine trans ?_ (h.mul_right hy')
  rw [mul_comm x x', mul_comm x y']
  exact h'.mul_right (h.norm_left hy)

theorem unscale (hn : 0 < n) (h : Near ((n : ℝ) • x) ((n : ℝ) • y) (n * e)) :
    Near x y e := by
  rw [Near, ← smul_sub, norm_scaled, Nat.cast_mul] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr hn)

theorem units_iff : Near ((scale : ℝ) • x) ((scale : ℝ) • y) e ↔ ‖x - y‖ ≤ units e := by
  rw [Near, ← smul_sub, norm_scaled, units.le_units]

end Near

/-! ### Monomial bounds -/

variable {v : Vars}

theorem mon_add (v : Vars) (d e : Deg) : mon v (d + e) = mon v d * mon v e := by
  simp only [mon, mon₄,
    show d + e = (⟨_, _, _, _, _⟩ : Deg) from rfl, pow_add]
  ac_rfl

theorem mon_zero (v : Vars) : mon v 0 = 1 := by
  simp only [mon, mon₄, show (0 : Deg) = ⟨0, 0, 0, 0, 0⟩ from rfl, pow_zero, mul_one]

private theorem unit_mul {x y : Jet} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)

private theorem unit_pow {x : Jet} (hx : ‖x‖ ≤ 1) {n : ℕ} : ‖x ^ n‖ ≤ 1 :=
  (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hx)

theorem norm_mon₄ (hv : v.Valid) (d) : ‖mon₄ v d‖ ≤ 1 :=
  unit_mul (unit_mul (unit_mul (unit_pow hv.m) (unit_pow hv.y)) (unit_pow hv.s)) (unit_pow hv.t)

theorem norm_mon (hv : v.Valid) (d) : ‖mon v d‖ ≤ 1 :=
  unit_mul (norm_mon₄ hv d) (unit_pow hv.h)

theorem norm_term (hv : v.Valid) (c : ℤ) (d) : ‖c • mon v d‖ ≤ c.natAbs :=
  (norm_z ..).trans_le (mul_le_of_le_one_right (Nat.cast_nonneg _) (norm_mon hv d))

theorem norm_terms (hv : v.Valid) (s : Finset Deg) (c : Deg → ℤ) :
    ‖∑ d ∈ s, c d • mon v d‖ ≤ mass s c := by
  rw [mass, Nat.cast_sum]
  exact norm_sum_le_of_le _ fun _ _ ↦ norm_term hv _ _

theorem norm_raw (hv : v.Valid) (b p) : ‖raw b p v‖ ≤ weight b.size p := by
  rw [← mass_entry]
  exact norm_terms hv _ _

/-! ### Rounding -/

variable {p q : ℕ}

theorem near_round (hv : v.Valid) {k} (hk : 0 < k) (hk' : k ≤ prec)
    (hp : weight b.size p ≤ productLimit) :
    Near (raw b p v)
      ((↑(2 ^ k : ℕ) : ℝ) • raw b (roundSlots b.size k p) v)
      (2 ^ k * b.n₄) := by
  have e : ∑ _ ∈ terms b, 2 ^ (k - 1) = 2 ^ k * b.n₄ := by
    rw [sum_const, terms_card, smul_eq_mul]
    change b.n₄ * 2 * _ = _
    rw [mul_assoc, twice_half hk, mul_comm]
  rw [← e, raw, dot, raw, dot, smul_sum]
  refine Near.symm (Near.sum fun d hd ↦ ?_)
  rw [Near, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℤ, ← mul_smul, ← sub_smul]
  refine (norm_term hv _ _).trans (Nat.cast_le.mpr ?_)
  exact roundSlots_error hk hk' hp (idx_lt (mem_terms.mp hd))

/-! ### Multiplication -/

private def wrapped (b : Box) (v : Vars) (d : Deg) :=
  if idx b d < b.size then mon v (degree b (idx b d)) else 0

private theorem mon_eq_wrapped (hv : v.Valid) {d : Deg} (h : fits₄ b d) :
    mon v d = wrapped b v d := by
  by_cases ht : d.h < 2
  · have hd : fits b d := ⟨h, ht⟩
    rw [wrapped, ite_eq_left (idx_lt hd), degree_idx hd]
  · have ge := Nat.le_of_not_gt ht
    have high : b.size ≤ idx b d :=
      (Nat.mul_le_mul_left b.n₄ ge).trans (Nat.le_add_left ..)
    rw [wrapped, ite_eq_right (not_lt_of_ge high), mon,
      ← Nat.sub_add_cancel ge, pow_add, sq, hv.nil, mul_zero, mul_zero]

private theorem near_wrapped (hv : v.Valid) (b p q) (i : Deg × Deg) :
    Near (cross b p q i • mon v (i.1 + i.2))
      (cross b p q i • wrapped b v (i.1 + i.2)) (2 * fee b p q i) := by
  rw [fee]
  split
  · rename_i h
    rw [mon_eq_wrapped hv h, mul_zero]
    exact Near.refl _
  · rw [Near, two_mul, Nat.cast_add]
    refine (norm_sub_le ..).trans (add_le_add (norm_term hv ..) ?_)
    rw [wrapped]
    split
    · exact norm_term hv ..
    · rw [smul_zero, norm_zero]
      exact Nat.cast_nonneg _

private theorem raw_mul_eq (b p q v) : raw b p v * raw b q v =
    ∑ i ∈ pairs b, cross b p q i • mon v (i.1 + i.2) := by
  rw [pairs, sum_product, raw, dot, raw, dot, sum_mul]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, ← mul_smul, ← mon_add]
  rfl

/-- Error estimate for aliasing in packed multiplication. -/
theorem near_raw_mul (hb : b.Good) (hv : v.Valid)
    (hp : weight b.size p ≤ productLimit) (hq : weight b.size q ≤ productLimit)
    (hpq : weight b.size p * weight b.size q ≤ productLimit) :
    Near (raw b p v * raw b q v) (raw b (mulBlocks b.size p q) v)
      (2 * highSum b (margins b p) (margins b q)) := by
  rw [raw_mul_eq, raw, dot_eq (stores_mul hpq)]
  refine Near.mono ?_ (Nat.mul_le_mul_left 2 (alias_le hb hp hq hpq))
  rw [Finset.mul_sum]
  exact Near.sum fun _ _ ↦ near_wrapped hv ..

/-! ### Small variation of h

Only the evaluation used for the center of the enclosure needs nilpotency.
For the actual approximation we want to evaluate also at a tiny shift, which
costs at most one unit at the input.
-/

private theorem diff_h (hv : v.Valid) (h : Jet) (c : ℤ) {d : Deg} (hd : d.h < 2) :
    ‖c • mon { v with h } d - c • mon v d‖ ≤ c.natAbs * ‖h - v.h‖ := by
  rw [← smul_sub, norm_z]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change ‖mon₄ v d * h ^ d.h - mon₄ v d * v.h ^ d.h‖ ≤ _
  rw [← mul_sub]
  rcases (show d.h = 0 ∨ d.h = 1 by omega) with e | e
  · rw [e, pow_zero, pow_zero, sub_self, mul_zero, norm_zero]
    exact norm_nonneg _
  · rw [e, pow_one, pow_one]
    exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_mon₄ hv d))

end Kronecker

/-- Allowed variation of the last argument for input data. -/
def driftLimit : ℝ := 1 / productLimit

theorem driftLimit_pos : 0 < driftLimit :=
  one_div_pos.mpr (Nat.cast_pos.mpr (by decide))

theorem driftLimit_le : driftLimit ≤ units 1 := by
  rw [driftLimit, units, Nat.cast_one]
  exact one_div_le_one_div_of_le scale_pos' (Nat.cast_le.mpr (by decide))

namespace Kronecker

theorem near_shift_h {v : Vars} (hv : v.Valid) {h : Jet} (hh : ‖h - v.h‖ ≤ driftLimit)
    {p} (hp : weight b.size p ≤ productLimit) : Near (raw b p { v with h }) (raw b p v) 1 := by
  rw [Near, Nat.cast_one]
  calc
    _ ≤ weight b.size p * ‖h - v.h‖ := by
      rw [← mass_entry, mass, Nat.cast_sum, Finset.sum_mul, raw, dot, raw, dot, ← sum_sub_distrib]
      exact norm_sum_le_of_le _ fun _ hd ↦ diff_h hv _ _ (mem_terms.mp hd).2
    _ ≤ productLimit * driftLimit :=
      mul_le_mul (Nat.cast_le.mpr hp) hh (norm_nonneg _) (Nat.cast_nonneg _)
    _ = 1 := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by decide))

end Kronecker

/-! ### Exact semantics and regularity -/

theorem Jet.deriv_on_real {f : ℂ → Jet} {x : ℝ} {z : Jet}
    (h : HasDerivAt f z (x : ℂ)) : HasDerivAt (fun r : ℝ ↦ f r) z x :=
  (h.scomp (h := Complex.ofRealCLM) x Complex.ofRealCLM.hasDerivAt).congr_deriv (by
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul])

namespace Packed

theorem scale_eval (p : Packed b) (v) :
    (scale : ℝ) • p.eval v = raw b p.bits v :=
  smul_inv_smul₀ scale_pos'.ne' _

theorem scale_evalDt (p : Packed b) (v) :
    (scale : ℝ) • p.evalDt v = rawDt b p.bits v :=
  smul_inv_smul₀ scale_pos'.ne' _

private theorem deriv_mon (v : Vars) (d : Deg) (z : ℂ) :
    HasDerivAt (fun t ↦ mon { v with t := Jet.ofComplex t } d)
      ((d.t : ℤ) • mon { v with t := Jet.ofComplex z } d.lowerT) z := by
  have h : HasDerivAt (fun t ↦ algebraMap ℂ Jet t) 1 z := by
    simp_rw [Algebra.algebraMap_eq_smul_one]
    exact ((hasDerivAt_id' z).smul_const _).congr_deriv (one_smul ..)
  let a := v.m ^ d.m * v.y ^ d.y * v.s ^ d.s
  refine (((h.fun_pow d.t).const_mul a).mul_const (v.h ^ d.h)).congr_deriv ?_
  rw [mul_one, mul_left_comm, mul_assoc, zsmul_eq_mul, Int.cast_natCast]
  rfl

theorem deriv_complex (p : Packed b) (v : Vars) (z : ℂ) :
    HasDerivAt (fun t ↦ p.eval { v with t := Jet.ofComplex t })
      (p.evalDt { v with t := Jet.ofComplex z }) z := by
  unfold eval raw dot evalDt rawDt
  refine HasDerivAt.fun_const_smul _ (HasDerivAt.fun_sum fun d _ ↦ ?_)
  refine ((deriv_mon v d z).fun_const_smul _).congr_deriv ?_
  rw [← mul_smul, mul_comm]
  rfl

theorem deriv_real (p : Packed b) (v : Vars) (x : ℝ) :
    HasDerivAt (fun t ↦ p.eval { v with t := Jet.ofReal t })
      (p.evalDt { v with t := Jet.ofReal x }) x :=
  Jet.deriv_on_real (p.deriv_complex v (x : ℂ))

theorem continuous_evalDt (p : Packed b) (v : Vars) :
    Continuous (fun t ↦ p.evalDt { v with t := Jet.ofReal t }) := by
  have h : Continuous (Jet.ofReal : ℝ → Jet) := continuous_algebraMap ℝ Jet
  have hmon (d : Deg) : Continuous (fun t ↦ mon { v with t := Jet.ofReal t } d) := by
    dsimp only [mon, mon₄]
    exact (continuous_const.fun_mul (h.fun_pow d.t)).fun_mul continuous_const
  have hr : Continuous (fun t ↦ rawDt b p.bits { v with t := Jet.ofReal t }) :=
    continuous_finsetSum _ fun d _ ↦ (hmon d.lowerT).zsmul _
  exact hr.const_smul _

end Packed

section Reg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Regular argument family, componentwise. -/
structure Vars.Reg (B : Jet.Base E) (v : E → Vars) : Prop where
  m : B.Reg (fun z ↦ (v z).m)
  y : B.Reg (fun z ↦ (v z).y)
  s : B.Reg (fun z ↦ (v z).s)
  t : B.Reg (fun z ↦ (v z).t)
  h : B.Reg (fun z ↦ (v z).h)

variable {B : Jet.Base E} {v : E → Vars}

private theorem reg_term (hv : Vars.Reg B v) (c : ℤ) (d : Deg) :
    B.Reg (fun z ↦ c • mon (v z) d) := by
  simp_rw [← Int.cast_smul_eq_zsmul ℝ]
  exact (((((hv.m.pow _).mul (hv.y.pow _)).mul (hv.s.pow _)).mul (hv.t.pow _)).mul
    (hv.h.pow _)).smul _

theorem Packed.reg_eval (p : Packed b) (hv : Vars.Reg B v) :
    B.Reg (fun z ↦ p.eval (v z)) := by
  unfold Packed.eval raw dot
  exact .smul (.sum (fun _ _ ↦ reg_term hv _ _)) _

theorem Packed.reg_evalDt (p : Packed b) (hv : Vars.Reg B v) :
    B.Reg (fun z ↦ p.evalDt (v z)) := by
  unfold Packed.evalDt rawDt
  exact .smul (.sum (fun _ _ ↦ reg_term hv _ _)) _

end Reg

/-! ### Slices by h degree

These implement both projection to jet components on the central
sweep (with `h` the canonical nilpotent and other arguments scalar) and sign-flipping in
`h` to be able to mirror panel data.
-/

namespace Kronecker

variable {p : ℕ} {d : Deg}

def part (b : Box) (second : Bool) : Finset Deg :=
  cond second {d ∈ terms b | ¬d.h = 0} {d ∈ terms b | d.h = 0}

/-- Layer of `h`-degree zero or one, evaluated without the `h` factor. -/
def layer (b : Box) (p : ℕ) (second : Bool) (v : Vars) :=
  ∑ d ∈ part b second, entry b p d • mon₄ v d

theorem part_sub (second) : part b second ⊆ terms b := by
  cases second <;> exact filter_subset ..

theorem fits_part {second} (h : d ∈ part b second) : fits b d :=
  mem_terms.mp (part_sub _ h)

private theorem h_low (h : d ∈ part b false) : d.h = 0 := (mem_filter.mp h).2

private theorem h_high (h : d ∈ part b true) : d.h = 1 := by
  have h₁ := (fits_part h).2
  have h₂ : d.h ≠ 0 := (mem_filter.mp h).2
  omega

private theorem sum_parts {R : Type*} [AddCommMonoid R] (b : Box) (f : Deg → R) :
    ∑ d ∈ terms b, f d =
      ∑ d ∈ part b false, f d + ∑ d ∈ part b true, f d :=
  (sum_filter_add_sum_filter_not ..).symm

theorem raw_layers (b p v) :
    raw b p v = layer b p false v + layer b p true v * v.h := by
  rw [raw, dot, sum_parts, layer, layer, sum_mul]
  refine congrArg₂ _ (sum_congr rfl fun d hd ↦ ?_) (sum_congr rfl fun d hd ↦ ?_)
  · rw [mon, h_low hd, pow_zero, mul_one]
  · rw [mon, h_high hd, pow_one, smul_mul_assoc]

private theorem serial_parts (b : Box) (c : Deg → ℤ) :
    serial (terms b) c (idx b) =
      serial (part b false) c (idx₄ b) + base b.n₄ * serial (part b true) c (idx₄ b) := by
  unfold serial
  rw [sum_parts, mul_sum]
  refine congrArg₂ _ (sum_congr rfl fun d hd ↦ ?_) (sum_congr rfl fun d hd ↦ ?_)
  · rw [idx, grid, h_low hd, slot_zero]
  · rw [idx, grid, slot, h_high hd, mul_one, add_comm, base_add, Nat.cast_mul, mul_left_comm]

private def block (b : Box) (p : ℕ) (second : Bool) :=
  cond second (hi b.n₄ p) p

private theorem size_eq (b : Box) : b.size = b.n₄ + b.n₄ := mul_two _

private theorem mass_part (b p second) :
    mass (part b second) (entry b p) ≤ weight b.size p :=
  (mass_mono_set (part_sub second)).trans_eq (mass_entry ..)

private theorem low_small (hp : weight b.size p ≤ productLimit) :
    4 * (serial (part b false) (entry b p) (idx₄ b)).natAbs ≤ base b.n₄ :=
  serial_small ((mass_part ..).trans hp) (fun _ hd _ ↦ idx₄_lt (fits_part hd).1)

private theorem block_stores (hp : weight b.size p ≤ productLimit) (second) :
    Stores b.n₄ (block b p second) (part b second) (entry b p) (idx₄ b) := by
  have h := rep_terms b p
  rw [serial_parts, size_eq] at h
  have s := block_split h (low_small hp)
  refine ⟨?_, (mass_part ..).trans hp⟩
  cases second
  · exact (lo_modEq ..).symm.trans s.1
  · exact s.2

private def nh (d : Deg) := { d with h := 0 }

private theorem idx_nh (b : Box) (d) : idx₄ b d = idx b (nh d) :=
  (slot_zero ..).symm

theorem slice_spec {x : Poly b} (hp : weight b.size x.bits ≤ productLimit) (second) (v) :
    weight b.size (x.slice second).bits ≤ weight b.size x.bits ∧
    raw b (x.slice second).bits v = layer b x.bits second v := by
  have s := (block_stores hp second).pad b.n₄ (fun _ hd _ ↦ idx₄_lt (fits_part hd).1)
  rw [← size_eq] at s
  have h := s.congr_pos (fun d _ ↦ idx_nh b d)
  refine ⟨h.weight_le.trans (mass_part ..), ?_⟩
  refine (dot_idx (D := nh) h _ (fun d hd _ ↦ ⟨(fits_part hd).1, Nat.zero_lt_succ 1⟩)).trans ?_
  refine sum_congr rfl fun d _ ↦ ?_
  rw [mon, show (nh d).h = 0 from rfl, pow_zero, mul_one]
  rfl

private def flipCoef (b : Box) (p : ℕ) (d : Deg) :=
  if d.h = 0 then entry b p d else -entry b p d

private theorem mass_flip (b p) : mass (terms b) (flipCoef b p) = weight b.size p := by
  rw [← mass_entry, mass, mass]
  exact sum_congr rfl fun d _ ↦ by rw [flipCoef]; split <;> simp only [Int.natAbs_neg]

private theorem stores_flip {x : Poly b} (hp : weight b.size x.bits ≤ productLimit) :
    Stores b.size x.flipH.bits (terms b) (flipCoef b x.bits) (idx b) := by
  have low : serial (part b false) (flipCoef b x.bits) (idx₄ b) =
      serial (part b false) (entry b x.bits) (idx₄ b) :=
    serial_congr (fun d hd ↦ ite_eq_left (h_low hd)) (fun _ _ _ ↦ rfl)
  have high : serial (part b true) (flipCoef b x.bits) (idx₄ b) =
      serial (part b true) (fun d ↦ -entry b x.bits d) (idx₄ b) :=
    serial_congr (fun d hd ↦ ite_eq_right (mem_filter.mp hd).2) (fun _ _ _ ↦ rfl)
  have h := block_cat (block_stores hp false).rep
    (block_stores hp true).neg.rep (low_small hp)
  rw [← low, ← high, ← serial_parts, ← size_eq] at h
  exact ⟨h, (mass_flip ..).trans_le hp⟩

theorem flip_spec {x : Poly b} (hp : weight b.size x.bits ≤ productLimit) (v) :
    weight b.size x.flipH.bits ≤ weight b.size x.bits ∧
    raw b x.flipH.bits v = raw b x.bits v.flip := by
  have h := stores_flip hp
  refine ⟨h.weight_le.trans_eq (mass_flip ..), ?_⟩
  refine (dot_idx (D := id) h _ (fun _ hd _ ↦ mem_terms.mp hd)).trans ?_
  refine sum_congr rfl fun d hd ↦ ?_
  change flipCoef b x.bits d • (mon₄ v d * v.h ^ d.h) =
      entry b x.bits d • (mon₄ v d * (-v.h) ^ d.h)
  have hlt := (mem_terms.mp hd).2
  rcases (show d.h = 0 ∨ d.h = 1 by omega) with e | e
  · rw [flipCoef, ite_eq_left e, e, pow_zero, pow_zero]
  · rw [flipCoef, ite_eq_right (e ▸ Nat.succ_ne_zero _), e, pow_one, pow_one,
      neg_smul, mul_neg, smul_neg]

end Kronecker

/-! ### Evaluation at real arguments -/

def Vars.onReal (m y s t : ℝ) (h : Jet) : Vars :=
  ⟨Jet.ofReal m, Jet.ofReal y, Jet.ofReal s, Jet.ofReal t, h⟩

namespace Kronecker

def layerReal (b : Box) (p : ℕ) (second : Bool) (m y s t : ℝ) :=
  ∑ d ∈ part b second, entry b p d • (m ^ d.m * y ^ d.y * s ^ d.s * t ^ d.t)

theorem layer_real (b p second m y s t h) :
    layer b p second (.onReal m y s t h) = Jet.ofReal (layerReal b p second m y s t) := by
  simp only [layerReal, map_sum, map_zsmul, map_mul, map_pow]
  rfl

theorem layer_mass (p : ℕ) (second) {v : Vars} {m y : ℝ}
    (hm : v.m = Jet.ofReal m) (hy : v.y = Jet.ofReal y) (hs : b.s = 1) (ht : b.t = 1) :
    layer b p second v = Jet.ofReal (layerReal b p second m y 0 0) := by
  rw [← layer_real _ _ _ _ _ _ _ 0]
  refine sum_congr rfl fun d hd ↦ ?_
  have hs' := (fits_part hd).1.1.2
  have ht' := (fits_part hd).1.2
  rw [hs] at hs'
  rw [ht] at ht'
  simp only [mon₄, hm, hy, Nat.lt_one_iff.mp hs', Nat.lt_one_iff.mp ht', pow_zero]
  rfl

end Kronecker

namespace Packed

/-- Evaluation over the reals with `h` set to zero. -/
def evalReal (p : Packed b) (m y s t : ℝ) :=
  (scale : ℝ)⁻¹ * layerReal b p.bits false m y s t

/-- For polynomials with no s or t dependence. -/
def evalMass (p : Packed b) (m y : ℝ) := p.evalReal m y 0 0

theorem eval_onReal (p : Packed b) (m y s t) :
    p.eval (.onReal m y s t 0) = Jet.ofReal (p.evalReal m y s t) := by
  rw [eval, raw_layers, show (Vars.onReal m y s t 0).h = 0 from rfl,
    mul_zero, add_zero, layer_real, evalReal, Algebra.smul_def, map_mul]

theorem evalMass_y (p : Packed b) (hy : b.y = 1) (m y y') :
    p.evalMass m y = p.evalMass m y' := by
  unfold evalMass evalReal layerReal
  refine congrArg (_ * ·) (sum_congr rfl (fun d hd ↦ ?_))
  have h := (fits_part hd).1.1.1.2
  rw [hy] at h
  rw [Nat.lt_one_iff.mp h, pow_zero, pow_zero]

theorem continuous_evalMass (p : Packed b) {α : Type*} [TopologicalSpace α] {m y : α → ℝ}
    (hm : Continuous m) (hy : Continuous y) :
    Continuous (fun x ↦ p.evalMass (m x) (y x)) := by
  unfold evalMass evalReal layerReal
  exact continuous_const.fun_mul (continuous_finsetSum _ fun d _ ↦
    ((((hm.pow d.m).mul (hy.pow d.y)).mul continuous_const).mul continuous_const).zsmul _)

end Packed
end OAI.MathematicalPhysics.NewtonianGravity.Two.VF
