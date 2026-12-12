module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.LabelBounds
import Mathlib.RingTheory.PrincipalIdealDomain
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# The target label

Choose the auxiliary t tuple so that the linear combination of the
Jacobian powers divides them all.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open Finset

private lemma cancel_short {a b : ℤ} {r : ℝ} (ha : a ≠ 0) (h : Short r (a * b)) :
    Short r b := by
  refine le_trans ?_ h
  rw [norm_mul]
  apply le_mul_of_one_le_left (norm_nonneg _)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs ha

-- Reduce Bézout coefficients mod any nonzero entry and use the entry
-- itself to take care of the error.
private lemma bezout {I : Type} [Fintype I] {f : I → ℤ} {r : ℝ}
    {a : I} (ha : f a ≠ 0) (hr : 0 ≤ r) (hf : ∀ i, Short r (f i)) :
    ∃ t : I → ℤ, (∀ i, Short (Fintype.card I + (r + r) + 1 + 1) (t i)) ∧
      ∀ i, (∑ j, t j * f j) ∣ f i := by
  classical
  obtain ⟨g, hg⟩ := gcd_eq_sum_mul univ f
  have bs : Short r (univ.gcd f) := by
    obtain ⟨z, hz⟩ := gcd_dvd (f := f) (mem_univ a)
    apply cancel_short (right_ne_zero_of_mul (hz ▸ ha))
    rw [mul_comm, ← hz]
    exact hf _
  let u i := g i % f a
  have bu i : Short r (u i) := by
    refine le_trans ?_ (hf a)
    rw [Int.norm_eq_abs, Int.norm_eq_abs]
    have h : |u i| ≤ |f a| := by
      rw [abs_of_nonneg (Int.emod_nonneg _ ha), ← Int.natCast_natAbs]
      exact (Int.emod_lt _ ha).le
    exact_mod_cast h
  obtain ⟨c, hc⟩ : f a ∣ (∑ i, u i * f i) - univ.gcd f := by
    rw [hg, ← sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    rw [mul_comm (f i), ← sub_mul]
    exact dvd_mul_of_dvd_left Int.dvd_emod_sub_self _
  have hb : r ≤ Fintype.card I + (r + r) := by linarith only [hr]
  have bc : Short (Fintype.card I + (r + r) + 1) c := by
    apply cancel_short ha
    rw [← hc]
    exact (Short.sum (fun i => (bu i).mul (hf i))).sub (bs.mono hb)
  refine ⟨fun i => u i - if i = a then c else 0, fun i => ?_, fun i => ?_⟩
  · refine ((bu i).mono (hb.trans (le_add_of_nonneg_right zero_le_one))).sub ?_
    split
    · exact bc
    · rw [Short, norm_zero]
      positivity
  · simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [mul_comm c, ← hc, sub_sub_cancel]
    exact gcd_dvd (mem_univ _)

open MvPolynomial

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ}
local notation "M" => (C.m : ℝ)

variable (C) in
/-- Target data including the gcd condition on t (all we use is divisibility). -/
public structure Target (H : ℝ) (u : LabelData I A) : Prop where
  valid : C.Valid u
  w : u.w = 1
  sx : ∀ i, Short H (u.x i)
  sy : ∀ a i, Short H (u.y a i)
  sz : Short (M ^ 20 * H) (C.z u.x)
  size : ∀ i, Short (M ^ 20 * H) (C.label u i)
  jac_ne : ∀ a, C.jac u.x a ≠ 0
  dvd : ∀ a, C.linear u ∣ C.j u.x a

public lemma exists_target (h : C.Bounds n H)
    (x : I → ℤ) (y : A → I → ℤ)
    (hx : ∀ i, Short H (x i)) (hy : ∀ a i, Short H (y a i))
    (hz : C.z x ≠ 0) (hj : ∀ a, C.jac x a ≠ 0)
    (hval : ∀ a i, eval x (C.N a i) = C.z x * y a i) :
    ∃ u, C.Target H u ∧ u.x = x ∧ u.y = y := by
  have hm : 1 ≤ M := by linarith only [h.n0, h.n_le]
  have h0 : 0 ≤ H := zero_le_one.trans h.one
  have grow (k : ℕ) : H ≤ M ^ k * H := le_mul_of_one_le_left h0 (one_le_pow₀ hm)
  have sx i := (hx i).mono (grow 2)
  have jne : C.j x C.star ≠ 0 := pow_ne_zero _ (hj _)
  obtain ⟨t, st, hd⟩ := bezout jne (h0.trans (grow 10)) (h.short_j sx)
  have room :
      Fintype.card A + (M ^ 10 * H + M ^ 10 * H) + 1 + 1 ≤ M ^ 12 * H := by
    scl only [h.n0, h.n_le, h.ca, h.one]
  let u : LabelData I A := ⟨x, 1, y, t⟩
  have valid : C.Valid u := ⟨hz, fun a i => (mul_one _).trans (hval a i)⟩
  have sw : Short (M ^ 12 * H) u.w := by
    change ‖(1 : ℤ)‖ ≤ _
    rw [norm_one]
    exact Real.one_le_exp (h0.trans (grow 12))
  obtain ⟨sz, size⟩ := h.short_label (u := u) sx sw
    (fun a i => (hy a i).mono (grow 12)) (fun a => (st a).mono room)
  exact ⟨u, ⟨valid, rfl, hx, hy, sz, size, hj, hd⟩, rfl, rfl⟩

namespace Target

variable {u : LabelData I A} (t : C.Target H u)
include t

public lemma j_ne (a : A) : C.j u.x a ≠ 0 := pow_ne_zero _ (t.jac_ne _)

public lemma linear_ne : C.linear u ≠ 0 :=
  ne_zero_of_dvd_ne_zero (t.j_ne C.star) (t.dvd _)

public lemma twist_ne : C.twist u.x ≠ 0 := pow_ne_zero _ t.valid.1

public lemma d_ne : C.label u .d ≠ 0 := mul_ne_zero (t.j_ne _) t.twist_ne

public lemma b_ne : C.label u .b ≠ 0 :=
  mul_ne_zero (mul_ne_zero t.linear_ne
    (mul_ne_zero (pow_ne_zero _ t.valid.1)
      (pow_ne_zero _ (t.w.trans_ne one_ne_zero)))) (t.j_ne _)

end Target

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
