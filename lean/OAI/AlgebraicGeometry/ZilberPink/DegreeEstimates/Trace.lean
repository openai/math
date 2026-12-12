module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Coordinate

/-!
# Product rule along a trace
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

abbrev Delta [M : World] [Arith M] := Derivation ℚ (★ ℂ) (★ ℂ)

/-- Derivation of initial value matches internal complex derivative. -/
@[expose] def Reads [M : World] [Arith M] (D : Delta) (f : ★(ℂ → ℂ)) : Prop :=
  ∃ z : ★ ℂ, D ☆(f 0) = z ∧ ☆(HasDerivAt f z 0)

lemma Reads.unique : ∀ᵂ M, ∀ {D f}, Reads D f →
    ∀ {x z : ★ ℂ}, ☆(f 0 = x ∧ HasDerivAt f z 0) → D x = z := by
  eventually M =>
  rintro D f ⟨w,e,h⟩ x z k
  rw [show x = ☆(f 0) by transfer [k]; exact k.1.symm, e]
  transfer [h,k]
  exact h.unique k.2

lemma reads_of : ∀ᵂ M, ∀ {D : Delta} {f : ★(ℂ → ℂ)} {x z : ★ ℂ},
    D x = z → ☆(f 0 = x ∧ HasDerivAt f z 0) → Reads D f := by
  eventually M =>
  intro D f x z e h
  rw [show x = ☆(f 0) by transfer [h]; exact h.1.symm] at e
  exact ⟨z,e,by transfer [h]; exact h.2⟩

lemma reads_one : ∀ᵂ M, ∀ (D : Delta), Reads D ✧1 := by
  eventually M =>
  intro D
  apply ‡reads_of D.map_one_eq_zero
  transfer
  exact ⟨rfl, hasDerivAt_const _ (1 : ℂ)⟩

lemma reads_zero : ∀ᵂ M, ∀ (D : Delta), Reads D ✧0 := by
  eventually M =>
  intro D
  apply ‡reads_of (map_zero D)
  transfer
  exact ⟨rfl, hasDerivAt_const _ (0 : ℂ)⟩

lemma Reads.mul : ∀ᵂ M, ∀ {D f g}, Reads D f → Reads D g → Reads D ✧(f*g) := by
  eventually M =>
  rintro D f g ⟨x,e,h⟩ ⟨y,a,k⟩
  have w := D.leibniz (☆(f 0)) (☆(g 0))
  rw [e,a,smul_eq_mul,smul_eq_mul,add_comm, mul_comm _ x] at w
  apply ‡reads_of w
  transfer [h,k]
  exact ⟨rfl,h.mul k⟩

open scoped Pointwise

lemma reads_pow : ∀ᵂ M, ∀ {D} (S : ★(Set (ℂ → ℂ))),
    (∀ {f : ★(ℂ → ℂ)}, ☆(f ∈ S) → Reads D f) →
      ∀ {n : ★ ℕ}, Standard n → ∀ {f : ★(ℂ → ℂ)}, ☆(f ∈ S^n) → Reads D f := by
  eventually M =>
  rintro D S h _ ⟨n,rfl⟩
  induction n with
  | zero =>
    intro f hf
    rw [show f = ✧1 by transfer [hf]; simpa using hf]
    exact ‡reads_one _
  | succ n ih =>
    rw [Nat.cast_succ]
    intro f hf
    obtain ⟨a,b,ha,hb,rfl⟩ : ∃ a b : ★(ℂ → ℂ), ☆(a ∈ S^⬡(n : ★ ℕ)) ∧ ☆(b ∈ S) ∧
        f = ☆(a*b) := by
      transfer [hf]
      rw [pow_succ] at hf
      obtain ⟨a,ha,b,hb,rfl⟩ := hf
      exact ⟨_,_,ha,hb,rfl⟩
    exact ‡Reads.mul (ih ha) (h hb)

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
