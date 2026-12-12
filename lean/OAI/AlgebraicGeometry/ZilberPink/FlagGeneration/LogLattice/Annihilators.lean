module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Polynomial annihilators with permitted roots
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial

/-- All complex roots strict (zero imaginary part and real part in (0,1)). -/
def Strict (p : ℚ[X]) : Prop :=
  ∀ z : ℂ, aeval z p = 0 → z.im = 0 ∧ 0 < z.re ∧ z.re < 1

namespace Strict

lemma one : Strict 1 := by simp [Strict]

lemma linear (r : ℚ) (hr : 0 < r) (hr' : r < 1) : Strict (X - C r) := by
  intro z hz
  have e : z = (r : ℂ) := by simpa [sub_eq_zero] using hz
  simp [e, hr]
  exact_mod_cast hr'

lemma mul {p q : ℚ[X]} (hp : Strict p) (hq : Strict q) : Strict (p * q) := by
  intro z hz; rw [map_mul, mul_eq_zero] at hz
  exact hz.elim (hp z) (hq z)

lemma pow {p : ℚ[X]} (hp : Strict p) (k : ℕ) : Strict (p^k) := by
  intro z hz; rw [map_pow] at hz; exact hp _ (eq_zero_of_pow_eq_zero hz)

lemma common {ι : Type*} (s : Finset ι) (P : ι → ℚ[X] → Prop)
    (hP : ∀ i p q, p ∣ q → P i p → P i q)
    (h : ∀ i ∈ s, ∃ p, Strict p ∧ P i p) : ∃ p, Strict p ∧ ∀ i ∈ s, P i p := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1,one,by simp⟩
  | @insert i s _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨p,hp,h₁⟩ := h.1
    obtain ⟨q,hq,h₂⟩ := ih h.2
    refine ⟨_,hp.mul hq,?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨hP _ _ _ (dvd_mul_right ..) h₁,
      fun j hj => hP _ _ _ (dvd_mul_left ..) (h₂ j hj)⟩
