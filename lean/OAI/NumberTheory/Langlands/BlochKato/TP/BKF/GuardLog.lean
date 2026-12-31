module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.CharP.Lemmas

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.SmallLog
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Complete
import Mathlib.Tactic.Ring

/-!
## Logarithm bounded under guards

If all powers of x are bounded up to a guard, so are all powers
of log(1+px)/p, at the same cost. The solution is to work in a
larger bounded ring. The output logarithm must give exact answers
on nilpotent jets; we have no topology to rely on there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

variable {p : ℕ} {A : Type*} [CommRing A]

section Multiplier
variable (D : Subring A)

def Guards (s a : A) := ∀ n : ℕ, a * s ^ n ∈ D

def hull (s : A) : Subring A where
  carrier := {x | ∀ a, Guards D s a → a * x ∈ D}
  zero_mem' _ _ := by simp
  one_mem' _ h := by simpa using h 0
  neg_mem' {x} h a ha := by rw [mul_neg]; exact neg_mem (h _ ha)
  add_mem' h k a ha := by rw [mul_add]; exact add_mem (h _ ha) (k _ ha)
  mul_mem' {x y} h k a ha := by
    rw [← mul_assoc]
    apply k
    intro n
    rw [mul_right_comm]
    exact h _ (fun j => by rw [mul_assoc, ← pow_add]; exact ha _)

lemma hull_mem (s) : s ∈ hull D s := fun _ h => by simpa using h 1

variable {D} {s : A}

def Guards.pay {a : A} (ha : Guards D s a) (x : hull D s) : D := ⟨a * x, x.property a ha⟩

def Guards.home {a : A} (ha : Guards D s a) : D := ⟨a, by simpa using ha 0⟩

lemma hull_closed {a} (h : Closed (p : D)) (ha : Guards D s a) (ua : IsUnit a) :
    Closed (p : hull D s) where
  sep x hx := by
    have : ha.pay x = 0 := h.sep _ fun n => by
      obtain ⟨y, e⟩ := hx n
      refine ⟨ha.pay y, Subtype.ext ?_⟩
      rw [e]; simp [Guards.pay, mul_left_comm a]
    exact Subtype.ext (ua.mul_right_eq_zero.mp (congrArg Subtype.val this))
  solve x := by
    obtain ⟨w, e⟩ := h.solve (fun i => ha.pay (x i))
    choose y ey using fun i => (show a ∣ (w i).val from ua.dvd)
    have inside (i) : y i ∈ hull D s := by
      intro b hb
      obtain ⟨v, f⟩ := h.solve (fun j => hb.pay (x j))
      have t := h.sep.unique (fun j => hb.home * w j) (fun j => ha.home * v j)
        (fun j => by
          have : hb.home * ha.pay (x j) = ha.home * hb.pay (x j) := Subtype.ext (mul_left_comm ..)
          rw [e j, f j, mul_add, mul_add, this]
          ring) i
      have cross : b * (w i).val = a * (v i).val := congrArg Subtype.val t
      rw [ey, mul_left_comm] at cross
      rw [ua.mul_left_cancel cross]
      exact Subtype.property _
    refine ⟨fun i => ⟨_, inside i⟩, fun i => Subtype.ext (ua.mul_left_cancel ?_)⟩
    have t := congrArg Subtype.val (e i)
    simpa only [Subring.coe_add, Subring.coe_mul, Subring.coe_natCast, ey, mul_add,
      Guards.pay, mul_left_comm a (p : A)] using t

end Multiplier

namespace Closed

variable (h : Closed (p : A)) [Fact p.Prime]
include h

lemma factorial_single (n : ℕ) : ((n + 1 : ℕ) : A) ∣ (p : A) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp : p.Prime := Fact.out
    by_cases d : p ∣ n + 1
    · obtain ⟨_|k, e⟩ := d
      · simp at e
      have lt : k < n := by
        have := Nat.mul_le_mul_right (k + 1) hp.two_le
        omega
      rw [e, Nat.cast_mul]
      exact (mul_dvd_mul_left _ (ih k lt)).trans (by rw [← pow_succ']; exact pow_dvd_pow _ lt)
    obtain ⟨u, v, e⟩ := (hp.coprime_iff_not_dvd.mpr d).cast (R := A)
    have unit : IsUnit (v * ((n + 1 : ℕ) : A)) := by
      rw [eq_sub_iff_add_eq'.mpr e]
      exact (h.dvd (dvd_mul_left ..)).unit
    exact (isUnit_of_dvd_unit (dvd_mul_left ..) unit).dvd

end Closed

/-- An integral logarithm certificate. Write x = 1 + ps, 1−x ^ p = p²t.
Then b = p⁻²log(x ^ p) can be written as
`∑ (-t) * (p * t) ^ i * c_i`, with c_i = p ^ i / (i + 1). -/
def BoundedLog (p : ℕ) (x b : A) : Prop :=
  ∃ (t : A) (u : ℕ → A), 1 - x ^ p = (p : A) ^ 2 * t ∧ b = u 0 ∧
    ∀ i : ℕ, (i + 1 : A) * (u i - p * t * u (i + 1)) = -t * p ^ i

namespace BoundedLog

open RingTheory.Langlands

variable {x b : A}

lemma map {B : Type*} [CommRing B] (h : BoundedLog p x b) (f : A →+* B) : BoundedLog p (f x) (f b) := by
  obtain ⟨t, u, e, rfl, h⟩ := h
  exact ⟨f t, fun i => f (u i), by simpa using congrArg f e, rfl, fun i => by simpa using congrArg f (h i)⟩

lemma exists_of_closed [Fact p.Prime] (h : Closed (p : A)) (s : A) : ∃ b, BoundedLog p (1 + p * s) b := by
  have hp : p.Prime := Fact.out
  obtain ⟨t, e⟩ : (p : A) ^ 2 ∣ 1 - (1 + p * s) ^ p := by
    rw [dvd_sub_comm, add_comm]
    nth_rw 2 [← one_pow p]
    apply hp.dvd_add_pow_sub_pow_of_dvd
    · exact (pow_dvd_pow _ hp.two_le).trans (pow_dvd_pow_of_dvd (dvd_mul_right ..) _)
    · rw [← mul_assoc, pow_two]
      exact dvd_mul_right ..
  choose c hc using h.factorial_single
  obtain ⟨u, f⟩ := (h.dvd (dvd_mul_right _ t)).solve (fun i => -t * c i)
  refine ⟨_, t, u, e, rfl, fun i => ?_⟩
  rw [f i, add_sub_cancel_right, mul_left_comm, hc, Nat.cast_add, Nat.cast_one]

lemma eval [Fact p.Prime] (K : Type*) [Field K] [CharZero K] [Algebra K A]
    (h : BoundedLog p x b) (hx : Near x) :
    (p : A) * b = nilLog x := by
  obtain ⟨t, u, e, rfl, f⟩ := h
  have pu := isUnit_natCast_of_algebra K p (Fact.out : p.Prime).ne_zero (A := A)
  have step (i : ℕ) :
      pLogTerm (x ^ p) i = (p : A) ^ 2 * (p * t) ^ i * (u i - p * t * u (i + 1)) := by
    have ui := isUnit_natCast_of_algebra K (i + 1) i.succ_ne_zero (A := A)
    apply ui.mul_left_cancel
    rw [pLogTerm, mul_neg, ← mul_assoc, Ring.mul_inverse_cancel _ ui, one_mul, mul_left_comm,
      Nat.cast_add, Nat.cast_one, f, e, pow_succ]
    ring
  have partial_sum (n : ℕ) :
      truncLog (x ^ p) n = (p : A) ^ 2 * (u 0 - (p * t) ^ n * u n) := by
    induction n with
    | zero => simp [truncLog]
    | succ n ih =>
      unfold truncLog at *
      rw [Finset.sum_range_succ, ih, step, pow_succ]
      ring
  obtain ⟨n, d⟩ := hx.pow p
  have nil : (p * t) ^ n = 0 := ((pu.pow n).mul_right_eq_zero).mp (by rw [← mul_pow, ← mul_assoc, ← sq, ← e, d])
  apply pu.mul_left_cancel
  rw [← hx.nilLog_pow K, nilLog_eq d, partial_sum, nil, zero_mul, sub_zero, ← mul_assoc, sq]

lemma guarded [Fact p.Prime] {D : Subring A} (h : Closed (p : D)) {s a}
    (ha : Guards D s a) (ua : IsUnit a) :
    ∃ b, BoundedLog p (1 + p * s) b ∧ ∀ d, Guards D s d → Guards D b d := by
  let H := hull D s
  obtain ⟨b, g⟩ := exists_of_closed (hull_closed h ha ua) ⟨s, hull_mem D s⟩
  refine ⟨H.subtype b, by simpa using g.map H.subtype, fun d hd k => ?_⟩
  rw [← map_pow]
  exact (b ^ k).property d hd

end BoundedLog
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
