module

public import OAI.NumberTheory.Beal.Mordell.Equations
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.GeomSum

/-!
# Congruence conditions

Given a witness vector `p`, bound `|det(p,t)|` from below: `det_lower`.
This uses the bracket identity and that `t` solves

    F(t) = T := |z|^m

with `z` the (normalized) discriminant and `H(t)` invertible mod `z`. In
essence, the two vectors must have the same direction modulo the gcd of `T`
and `F(p)`, with losses controlled by `H(p)` and the number 3.

We also collect a couple necessary conditions not involving the witness.
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.Beal.Mordell

open Cubic

/-- The determinant lower bound used by the checker.
`F` and `H` are the absolute values at `p`.
`k` can be 1 if agreement mod 3 is known; otherwise use 3. -/
def gap (T m F H k : ℕ) : ℕ :=
  let n := T.gcd F
  n / n.gcd (3 * (k * H) ^ m)

namespace Case

variable {f : Cubic ℤ} {m : ℕ} {t p : ℤ × ℤ}

private theorem collinear_dvd (hp : IsCoprime p.1 p.2) (hd : det p t = 0) :
    (f.F p).natAbs ∣ (f.F t).natAbs := by
  obtain ⟨a, b, h⟩ := hp
  let c := a * t.1 + b * t.2
  have ht : t = (c * p.1, c * p.2) := by
    unfold det at hd
    dsimp only [c]
    ext <;> grobner
  rw [ht, Int.natAbs_dvd_natAbs]
  refine ⟨c ^ 3, ?_⟩
  unfold F
  grobner

private theorem pow_cancel {D n a b : ℤ} (ha : n ∣ D * (a - b)) (hb : n ∣ b ^ m) :
    n ∣ D * a ^ m := by
  rw [← sub_add_cancel (a ^ m) (b ^ m), mul_add]
  exact dvd_add (ha.trans (mul_dvd_mul_left _ (sub_dvd_pow_sub_pow a b m)))
    (dvd_mul_of_dvd_right hb _)

theorem det_congruence (h : Case f m t) {n k : ℤ}
    (hnt : n ∣ f.F t) (hnp : n ∣ f.F p) (hk : 3 ∣ k * det p t) :
    n ∣ 3 * (k * f.H p) ^ m * det p t := by
  let D := det p t
  obtain ⟨u, hu⟩ := hk
  have hz : n ∣ f.disc ^ m := by
    rwa [h.value, ← abs_pow, dvd_abs] at hnt
  -- Cancel the unit H(t), then the nilpotent remainder via power m.
  have hc : IsCoprime n (f.H t ^ m) :=
    h.cop.symm.pow.of_isCoprime_of_dvd_left hz
  apply hc.dvd_of_dvd_mul_right
  rw [show 3 * _ * D * _ = 3 * D * (k * f.H p * f.H t) ^ m by
        rw [mul_pow (k * f.H p)]
        grobner]
  apply pow_cancel (b := f.disc * (-4 * D * u))
  · rw [show 3 * D * _ = k * (f.F t * f.G p - f.F p * f.G t) by
          rw [h.valid.bracket p t]
          dsimp only [D]
          grobner]
    exact dvd_mul_of_dvd_right
      (dvd_sub (dvd_mul_of_dvd_left hnt _) (dvd_mul_of_dvd_left hnp _)) _
  · rw [mul_pow]
    exact dvd_mul_of_dvd_left hz _

theorem det_lower (h : Case f m t) {k : ℕ}
    (hp : IsCoprime p.1 p.2) (hne : (f.F p).natAbs ≠ (f.F t).natAbs)
    (hk : (3:ℤ) ∣ k * det p t) :
    gap (f.F t).natAbs m (f.F p).natAbs (f.H p).natAbs k ≤ (det p t).natAbs := by
  have hd : det p t ≠ 0 := by
    intro he
    have he' : det t p = 0 := by unfold det at *; grobner
    exact hne (Nat.dvd_antisymm (collinear_dvd hp he) (collinear_dvd h.prim he'))
  have ht : 0 < (f.F t).natAbs := by
    rw [h.value, Int.natAbs_pos]
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (by decide) h.two))
  apply Nat.div_le_of_le_mul
  apply Nat.le_of_dvd
  · exact mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ht))
      (Int.natAbs_pos.mpr hd)
  rw [Nat.dvd_gcd_mul_iff_dvd_mul]
  have hdvd := h.det_congruence (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _) hk
  rw [Int.natCast_dvd] at hdvd
  simpa [Int.gcd, Int.natAbs_mul, Int.natAbs_pow] using hdvd

theorem content (h : Case f m t) :
    (f.A.natAbs.gcd f.B.natAbs).gcd f.C.natAbs = 1 := by
  rw [Nat.gcd_eq_one_iff]
  intro n hn hc
  obtain ⟨ha, hb⟩ := Nat.dvd_gcd_iff.mp hn
  rw [← Int.natCast_dvd] at ha hb hc
  have hu : IsUnit (n:ℤ) := by
    apply h.cop.isUnit_of_dvd'
    · exact dvd_add (dvd_add
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _)
        (dvd_mul_of_dvd_left hb _))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _)
    · rw [disc, sq]
      exact dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left ha _)
  rw [← Nat.dvd_one, ← Int.ofNat_dvd, Int.natCast_one]
  exact hu.dvd

end Case

/-- `r` represents `t` up to sign mod 3. -/
def Line (t r : ℤ × ℤ) : Prop :=
  (3 ∣ t.1 - r.1 ∧ 3 ∣ t.2 - r.2) ∨ (3 ∣ t.1 + r.1 ∧ 3 ∣ t.2 + r.2)

variable {f : Cubic ℤ} {m : ℕ} {t r : ℤ × ℤ}

theorem Case.lines (h : Case f m t) :
    Line t (1, 0) ∨ Line t (0, 1) ∨ Line t (1, 1) ∨ Line t (1, -1) := by
  have hn : 3 ∣ t.1 → ¬3 ∣ t.2 :=
    fun h₁ h₂ => (by decide : ¬(3:ℤ) ∣ 1) (h.prim.isUnit_of_dvd' h₁ h₂).dvd
  unfold Line
  grind

private theorem Line.repr (hl : Line t r) :
    ∃ s q, (s = 1 ∨ s = -1) ∧ t = combo r q (s, 3) := by
  rcases hl with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩|⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · exact ⟨1, (x, y), .inl rfl, by unfold combo; ext <;> grobner⟩
  · exact ⟨-1, (x, y), .inr rfl, by unfold combo; ext <;> grobner⟩

theorem Line.det_dvd (hl : Line t r) {p : ℤ × ℤ} (hd : 3 ∣ det p r) :
    3 ∣ det p t := by
  obtain ⟨s, q, -, rfl⟩ := hl.repr
  rw [show det _ _ = det p r * s + 3 * det p q by unfold det combo; grobner]
  exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_right ..)

theorem Line.mod9 (hl : Line t r) :
    (f.F r).natAbs % 9 = (f.F t).natAbs % 9 ∨
    (f.F r).natAbs % 9 + (f.F t).natAbs % 9 = 9 := by
  obtain ⟨s, q, hs, ht⟩ := hl.repr
  have hd : 9 ∣ f.F t - f.F r * s ^ 3 := by
    rw [ht, ← trans_F, ← trans_a f r q]
    let g := f.trans r q
    change 9 ∣ g.F (s, 3) - g.a * _
    refine ⟨g.b * s ^ 2 + 3 * g.c * s + 3 * g.d, ?_⟩
    unfold F
    grobner
  rcases hs with rfl|rfl
  · simp at hd
    omega
  · rw [show (-1:ℤ) ^ 3 = -1 by decide] at hd
    omega

theorem Case.mod3 (h : Case f m t) (hl : Line t r) (hz : 3 ∣ f.disc) :
    ¬3 ∣ f.H r := by
  intro hd
  obtain ⟨s, q, -, ht⟩ := hl.repr
  have h3 : 3 ∣ f.H t := by
    rw [ht, show f.H (combo _ _ _) = f.H r * s ^ 2 + 3 * (2 * f.h r q * s + 3 * f.H q)
      by unfold H Cubic.h combo; grobner]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_right ..)
  exact (by decide : ¬(3:ℤ) ∣ 1) (h.cop.isUnit_of_dvd' h3 hz).dvd

end OAI.NumberTheory.Beal.Mordell
