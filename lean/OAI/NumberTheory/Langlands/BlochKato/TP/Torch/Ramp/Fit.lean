module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Cost
import Mathlib.Tactic.Linarith

/-!
# Interpolation polynomials
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open Polynomial

variable {K : Type*} [Field K] {p q : K[X]} {d k l : ℕ} {x y : K}

/-- Recursively divide Taylor data by a linear factor `1+cX`. -/
def strip (c : K) (f : ℕ → K) : ℕ → K
  | 0 => f 0
  | n+1 => f (n+1) - c * strip c f n

def solve (x : K) (k : ℕ) : List K → (ℕ → K) → K[X]
  | [], f => pack k f
  | y :: ys, f =>
    let c := (x-y)⁻¹
    let q := solve x k ys (strip c f)
    q + X * (C c * q)

theorem solve_coeff (x : K) (k : ℕ) (ys : List K) (f : ℕ → K) :
    ∀ n < k, (solve x k ys f).coeff n = f n := by
  induction ys generalizing f with
  | nil => intro n lt; rw [solve, coeff_pack, ite_eq_left lt]
  | cons y ys ih =>
    rintro (_|n) lt
    · rw [solve, coeff_add, coeff_X_mul_zero, add_zero, ih _ _ lt, strip]
    · rw [solve, coeff_add, coeff_X_mul, coeff_C_mul, ih _ _ lt, ih _ _ (Nat.lt_of_succ_lt lt),
        strip, sub_add_cancel]

theorem solve_short (x : K) (k : ℕ) (ys : List K) (f : ℕ → K) :
    Short (solve x k ys f) (k+ys.length) := by
  induction ys generalizing f with
  | nil => rw [solve]; exact short_pack _ _
  | cons y ys ih =>
    rw [solve, List.length_cons]
    refine Short.add ((ih _).mono (by omega)) (short_iff.mpr ?_)
    rintro (_|n) le
    · omega
    rw [coeff_X_mul, coeff_C_mul, (ih _).coeff (by omega), mul_zero]

theorem strip_zero (c : K) : strip c 0 = 0 := by
  ext n
  induction n with
  | zero => rfl
  | succ n ih => simp [strip, ih]

theorem solve_zero (x : K) (k : ℕ) (ys : List K) :
    solve x k ys 0 = 0 := by
  induction ys with
  | nil => ext; simp [solve, coeff_pack]
  | cons y ys ih => simp [solve, strip_zero, ih]

theorem solve_vanish [DecidableEq K] (hne : x ≠ y) (k : ℕ) (ys : List K) (f : ℕ → K) :
    Vanish y (ys.count y) (taylor (-x) (solve x k ys f)) := by
  unfold Vanish
  induction ys generalizing f with
  | nil => simp
  | cons z ys ih =>
    rw [solve, map_add, taylor_mul, taylor_X, taylor_mul, taylor_C, ← mul_assoc, ← one_add_mul]
    by_cases e : z = y
    · subst z
      rw [List.count_cons_self, pow_succ']
      refine mul_dvd_mul ?_ (ih _)
      refine ⟨C ((x-y)⁻¹), ?_⟩
      have : (C x - C y) * C ((x-y)⁻¹) = 1 := by
        rw [← map_sub, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one]
      rw [map_neg, ← this, ← add_mul]
      ring
    · rw [List.count_cons_of_ne e]
      exact dvd_mul_of_dvd_right (ih _) _

namespace Cost

variable {v : Cost K} {a b h : ℝ}

theorem strip_bound (f : ℕ → K) (hc : v.allows x h)
    (hf : ∀ n < k, v.allows (f n) (a+n*(h+v.w))) :
    ∀ n < k, v.allows (strip x f n) (a+v.w+n*(h+v.w)) := by
  intro n lt
  induction n with
  | zero => exact v.weaken (hf _ lt) (by linarith [v.w0])
  | succ n ih =>
    rw [strip]
    exact v.weaken (v.sub (hf _ lt)
      (v.weaken (v.mul hc (ih (by omega))) (by push_cast; linarith))) (by linarith)

theorem solve_bound (ys : List K) (f : ℕ → K) (hh : 0 ≤ h)
    (hc : ∀ y ∈ ys, v.allows (x-y)⁻¹ h)
    (hf : ∀ n < k, v.allows (f n) (a+n*(h+v.w))) :
    v.Bound (solve x k ys f) (a+(k+(ys.length:ℝ))*(h+2*v.w)) := by
  induction ys generalizing f a with
  | nil =>
    intro n
    rw [solve, coeff_pack]
    split
    · rename_i lt
      refine v.weaken (hf n lt) (add_le_add le_rfl ?_)
      exact mul_le_mul (by simpa using lt.le) (by linarith [v.w0])
        (add_nonneg hh v.w0) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · exact v.zero
  | cons y ys ih =>
    have cy := hc y List.mem_cons_self
    have c := ih _ (fun z hz => hc z <| List.mem_cons_of_mem _ hz) (strip_bound f cy hf)
    rw [solve, List.length_cons]
    refine Bound.mono ((c.mono (le_add_of_nonneg_left hh)).add ?_) (by push_cast; linarith)
    rintro (_|n)
    · rw [coeff_X_mul_zero]; exact v.zero
    · rw [coeff_X_mul, coeff_C_mul]; exact v.mul cy (c n)

end Cost

/-- Match the input polynomial through depth `k` at `x`, while vanishing at a
prescribed list of other sites (with multiplicity). -/
def fit (x : K) (k : ℕ) (ys : List K) (p : K[X]) : K[X] :=
  taylor (-x) (solve x k ys (taylor x p).coeff)

theorem fit_zero (x : K) (k) (ys) : fit x k ys 0 = 0 := by
  rw [fit, map_zero]
  change taylor (-x) (solve x k ys 0) = 0
  rw [solve_zero, map_zero]

theorem fit_short (x : K) (k) (ys) (p) : Short (fit x k ys p) (k+ys.length) :=
  (solve_short ..).tay _

theorem fit_here (x : K) (k) (ys) (p) : Vanish x k (p - fit x k ys p) := by
  rw [vanish_sub, fit, tay_cancel]
  exact fun n lt => (solve_coeff _ _ _ _ _ lt).symm

theorem fit_there [DecidableEq K] (hne : x ≠ y) (k) (ys : List K) (p) :
    Vanish y (ys.count y) (fit x k ys p) :=
  solve_vanish hne ..

namespace Cost

variable {v : Cost K} {a b h : ℝ}

theorem fit_low (ys : List K) (hx : v.allows x b) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hc : ∀ y ∈ ys, v.allows (x-y)⁻¹ h)
    (hp : ∀ n < k, v.allows ((taylor x p).coeff n) a) :
    v.Bound (fit x k ys p) (a + (k+(ys.length:ℝ))*(h+b+3*v.w)) := by
  have c := solve_bound ys _ hh hc (fun n lt => v.weaken (hp n lt)
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hh v.w0))))
  exact (c.translate (v.neg hx) hb (solve_short ..)).mono (by push_cast; linarith)

theorem Bound.fit_bound (hp : v.Bound p a) (hs : Short p d)
    (ys : List K) (le : k+ys.length ≤ d)
    (hx : v.allows x b) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hc : ∀ y ∈ ys, v.allows (x-y)⁻¹ h) :
    v.Bound (fit x k ys p) (a + (k+(ys.length:ℝ))*h + d*(2*b+4*v.w)) := by
  refine (fit_low ys hx hb hh hc (fun n _ => hp.translate hx hb hs n)).mono ?_
  have : (k+(ys.length:ℝ)) * (b+3*v.w) ≤ d * (b+3*v.w) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by linarith [v.w0])
  linarith

end Cost

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
