module
public import OAI.NumberTheory.EllipticRank.Particle.Pin
public import OAI.NumberTheory.EllipticRank.Particle.Picks

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open Finset
open scoped Classical

structure Clock where
  e : ℝ
  M : ℝ
  T : ℕ
  N : ℕ
  r : ℕ

def Clock.OK (c : Clock) : Prop :=
  Budget c.e c.M c.N c.r ∧ 3 ≤ c.r ∧ 2*c.M < (1+c.e)^c.T

def Clock.span (c : Clock) (n : ℕ) :=
  c.r ^ ((9 + 20*c.T)^n)

namespace Clock.OK
variable {c : Clock}

theorem span_mono (ok : c.OK) : Monotone c.span := by
  have := ok.2.1
  intro n m h
  unfold span
  gcongr

theorem room (ok : c.OK) (n : ℕ) : c.r ≤ c.span n := by
  simpa [span] using ok.span_mono (Nat.zero_le n)

theorem budget (ok : c.OK) {k} (h : k ≤ c.N) (n : ℕ) :
    Budget c.e c.M k (c.span n) := by
  have b := ok.1
  refine ⟨b.pos,b.small,b.one,b.two.trans (ok.room n),
    h.trans (b.many.trans (ok.room n)),?_⟩
  refine le_trans ?_ (le_trans b.detail ?_)
  · have : 0 ≤ c.M := zero_le_one.trans b.one
    gcongr
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ok.room n)) b.pos.le

theorem split (ok : c.OK) {k} (h : k ≤ c.N) (n : ℕ) :
    (k+1)*(c.span n)^(7+20*c.T) ≤ c.span (n+1) := by
  have b := ok.budget h n
  have sq : k+1 ≤ (c.span n)^2 := by nlinarith [b.many,b.two]
  refine (Nat.mul_le_mul_right _ sq).trans_eq ?_
  rw [← pow_add]
  unfold span
  rw [← pow_mul,pow_succ (9+20*c.T) n, ← add_assoc]
