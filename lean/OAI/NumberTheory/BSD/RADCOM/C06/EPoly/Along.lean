module

public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.DiffOp
import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Affinity along a direction

`p.Along v` means affinity along `v`, i.e. second derivative zero.
A single second-difference equation for all basepoints already suffices.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul.Poly

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Affinity along v. -/
@[expose] def Along (p : Poly E) (v : E) : Prop := d v ^ 2 • p = 0

variable {p q : Poly E} {v : E}

namespace Along

theorem sq (h : p.Along v) : d v ^ 2 • p = 0 := h

theorem zero : (0 : Poly E).Along v := smul_zero _

theorem add (hp : p.Along v) (hq : q.Along v) : (p + q).Along v :=
  by rw [Along, smul_add, hp.sq, hq.sq, add_zero]

theorem neg (hp : p.Along v) : (-p).Along v := by rw [Along, smul_neg, hp.sq, neg_zero]

theorem sub (hp : p.Along v) (hq : q.Along v) : (p - q).Along v :=
  by rw [Along, smul_sub, hp.sq, hq.sq, sub_self]

theorem smul (hp : p.Along v) (r : ℝ) : (r • p).Along v :=
  by rw [Along, smul_comm, hp.sq, smul_zero]

theorem op (hp : p.Along v) (A : DiffOp E) : (A • p).Along v :=
  by rw [Along, smul_comm, hp.sq, smul_zero]

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Poly E}
    (h : ∀ i ∈ s, (f i).Along v) : (∑ i ∈ s, f i).Along v := by
  rw [Along, Finset.smul_sum]
  exact Finset.sum_eq_zero h

theorem smul_dir (hp : p.Along v) (r : ℝ) : p.Along (r • v) := by
  rw [Along, map_smul, smul_pow, smul_assoc, hp.sq, smul_zero]

theorem aff {L : F →L[ℝ] E} {w : F} (hp : p.Along (L w)) (x : E) : (aff L x p).Along w := by
  rw [Along, smul_aff, map_pow, DiffOp.push_d, hp.sq, map_zero]

theorem comp {L : F →L[ℝ] E} {w : F} (hp : p.Along (L w)) : (comp L p).Along w := by
  rw [comp_eq_aff]
  exact hp.aff _

theorem shift (hp : p.Along v) (x : E) : (shift x p).Along v := by
  rw [Along, smul_shift, hp.sq, map_zero]

end Along

@[simp] theorem along_zero_dir (p : Poly E) : p.Along 0 := by simp [Along]

open Polynomial

theorem derivative_line (p : Poly E) (x v : E) :
    derivative (line x v p) = line x v (d v • p) := by
  induction p using Poly.induction with
  | algebraMap r => rw [line_const, derivative_C, d_const, map_zero]
  | lin L =>
    rw [line_lin, d_lin, line_const, map_add, derivative_C, derivative_mul, derivative_X,
      derivative_C, mul_zero, add_zero, one_mul, zero_add]
  | add p q hp hq => simp only [map_add, smul_add, hp, hq]
  | mul p q hp hq => simp only [map_add, map_mul, derivative_mul, d_mul, hp, hq]

theorem line_eq_const (h : d v • p = 0) (x : E) : line x v p = C (p x) := by
  rw [eq_C_of_derivative_eq_zero (p := line x v p)
    (by rw [derivative_line, h, map_zero]), coeff_zero_line]

theorem eval_add_of_d_zero (h : d v • p = 0) (x : E) : p (x + v) = p x := by
  simpa using congrArg (eval (1 : ℝ)) (line_eq_const h x)

theorem Along.line_eq (h : p.Along v) (x : E) :
    line x v p = C (p x) + X * C ((d v • p) x) := by
  have h' : d v • (d v • p) = 0 := by rw [← mul_smul, ← pow_two, h.sq]
  rw [← sub_eq_iff_eq_add]
  have hd : derivative (line x v p - X * C ((d v • p) x)) = 0 := by
    rw [map_sub, derivative_line, line_eq_const h', derivative_mul, derivative_X, derivative_C,
      one_mul, mul_zero, add_zero, sub_self]
  rw [eq_C_of_derivative_eq_zero hd, coeff_sub, coeff_zero_line, coeff_mul_C]
  simp

theorem Along.eval_add_smul (h : p.Along v) (x : E) (t : ℝ) :
    p (x + t • v) = p x + t * (d v • p) x := by
  rw [← eval_line, h.line_eq, eval_add, eval_mul, eval_X, eval_C, eval_C]

theorem Along.eval_add (h : p.Along v) (x : E) :
    p (x + v) = p x + (d v • p) x := by simpa using h.eval_add_smul x 1

theorem Along.d_eval (h : p.Along v) (x : E) :
    (d v • p) x = p (x + v) - p x := by rw [h.eval_add, add_sub_cancel_left]

theorem Along.shift_eq (h : p.Along v) : Poly.shift v p = (1 + d v) • p := by
  ext x
  rw [shift_apply, h.eval_add, add_smul, one_smul, add_apply]

theorem along_of_line
    (h : ∀ x, ∃ a b, line x v p = C a + X * C b) : p.Along v := by
  rw [Along, pow_two, mul_smul]
  ext x
  obtain ⟨a, b, hx⟩ := h x
  rw [← coeff_one_line, ← derivative_line, hx, map_add, derivative_C, derivative_mul,
    derivative_X, derivative_C, zero_apply]
  simp

theorem along_of_affine
    (h : ∀ x, ∃ a b, ∀ t : ℝ, p (x + t • v) = a + t * b) : p.Along v := by
  refine along_of_line fun x => ?_
  obtain ⟨a, b, hx⟩ := h x
  refine ⟨a, b, Polynomial.funext fun t => ?_⟩
  rw [eval_line, eval_add, eval_mul, eval_X, eval_C, eval_C, hx]

theorem d_eq_zero_iff :
    d v • p = 0 ↔ ∀ x, p (x + v) = p x := by
  refine ⟨eval_add_of_d_zero, fun h => ?_⟩
  ext x
  have hl : line x v p = C (p x) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n, rfl⟩
    rw [Set.mem_ofPred_eq, eval_line, eval_C]
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, h, ih]
  rw [← coeff_one_line, hl, zero_apply]
  simp

/-- Affinity already follows from a single second-difference equation. -/
theorem along_iff :
    p.Along v ↔ ∀ x, p (x + v + v) - p (x + v) = p (x + v) - p x := by
  have hd (q : Poly E) : d v • q = 0 ↔ shift v q - q = 0 := by
    rw [sub_eq_zero, d_eq_zero_iff, DFunLike.ext_iff]
    simp
  rw [Along, pow_two, mul_smul, hd, ← smul_shift, ← smul_sub, d_eq_zero_iff]
  simp

theorem isClosed_along (p : Poly E) : IsClosed {v | p.Along v} := by
  simp_rw [along_iff]
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)

open Filter Topology

theorem along_of_tendsto {ι : Type*} {f : ι → Poly E} {l : Filter ι} [l.NeBot]
    (hf : ∀ x, Tendsto (fun i => f i x) l (𝓝 (p x)))
    (h : ∀ᶠ i in l, (f i).Along v) : p.Along v := by
  simp_rw [along_iff] at h ⊢
  intro x
  exact tendsto_nhds_unique_of_eventuallyEq ((hf _).sub (hf _)) ((hf _).sub (hf _))
    (h.mono fun i hi => hi x)

theorem Along.d_nonneg (h : p.Along v) {x : E}
    (hh : ∀ t : ℝ, 0 ≤ t → 0 ≤ p (x + t • v)) : 0 ≤ (d v • p) x := by
  by_contra! hd
  have hz : 0 ≤ p x := by simpa using hh 0 le_rfl
  have ht : 0 ≤ -(p x + 1) / (d v • p) x :=
    div_nonneg_of_nonpos (neg_nonpos.mpr (add_nonneg hz zero_le_one)) hd.le
  have := hh _ ht
  rw [h.eval_add_smul, div_mul_cancel₀ _ hd.ne, neg_add_rev, add_left_comm, add_neg_cancel,
    add_zero, Left.nonneg_neg_iff] at this
  exact not_le_of_gt zero_lt_one this

theorem Along.d_zero_of_nonneg (h : p.Along v) {x : E}
    (hh : ∀ t : ℝ, 0 ≤ p (x + t • v)) : (d v • p) x = 0 := by
  suffices h' : 0 ≤ (d ((-1 : ℝ) • v) • p) x from
    le_antisymm (by simpa using h') (h.d_nonneg fun t _ => hh t)
  apply (h.smul_dir _).d_nonneg
  intro t _
  rw [← mul_smul]
  exact hh _

variable {ι : Type*} {s : Finset ι} {v : ι → E}

/-- Multi-affine expansion. -/
theorem shift_sum (h : ∀ i ∈ s, p.Along (v i)) :
    shift (∑ i ∈ s, v i) p = (∏ i ∈ s, (1 + d (v i))) • p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, shift_add,
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)), mul_smul]
    exact ((h i (Finset.mem_insert_self ..)).op _).shift_eq

theorem eval_add_sum (h : ∀ i ∈ s, p.Along (v i)) (x : E) :
    p (x + ∑ i ∈ s, v i) = ((∏ i ∈ s, (1 + d (v i))) • p) x := by
  rw [← shift_apply, shift_sum h]

theorem eval_add_sum_smul (h : ∀ i ∈ s, p.Along (v i)) (x : E) (t : ι → ℝ) :
    p (x + ∑ i ∈ s, t i • v i) = ((∏ i ∈ s, (1 + t i • d (v i))) • p) x := by
  rw [eval_add_sum (v := fun i => t i • v i) (fun i hi => (h i hi).smul_dir _)]
  simp

end OAI.NumberTheory.BSD.RADCOM.Eul.Poly
