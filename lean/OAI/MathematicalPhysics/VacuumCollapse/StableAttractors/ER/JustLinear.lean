module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyRel

/-!
# Graded relations through degree one

A helper for polynomial transfer of formulas linear in an argument.
Specify degrees zero and one; use `polyrel` as usual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

noncomputable section

@[expose] public section

/-- Degrees zero and one (base and linear). -/
structure JustLinear (X R S : Type*) [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] where
  base : (X → R) → S → Prop
  linear : (X → R) → S → Prop
  zero : base 0 0
  zero_linear : linear 0 0
  rat : ∀ q : ℚ, base (fun _ => algebraMap ℚ R q) (algebraMap ℚ S q)
  add : ∀ {f g a b}, base f a → base g b → base (f+g) (a+b)
  add_linear : ∀ {f g a b}, linear f a → linear g b → linear (f+g) (a+b)
  mul : ∀ {f g a b}, base f a → base g b → base (f*g) (a*b)
  mul_linear : ∀ {f g a b}, base f a → linear g b → linear (f*g) (a*b)

namespace JustLinear
variable {X R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (P : JustLinear X R S)

def rel (d : ℤ) (f : X → R) (a : S) : Prop :=
  if d < 0 then f = 0 ∧ a = 0
  else if d = 0 then P.base f a
  else if d = 1 then P.linear f a else True

lemma rel_zero (d) : P.rel d 0 0 := by
  unfold rel
  split_ifs
  · exact ⟨rfl, rfl⟩
  · exact P.zero
  · exact P.zero_linear

lemma rel_add {d f g a b} (h : P.rel d f a) (k : P.rel d g b) :
    P.rel d (f+g) (a+b) := by
  unfold rel at h k ⊢
  split_ifs at *
  · simp [h, k]
  · exact P.add h k
  · exact P.add_linear h k

lemma rel_mul {d e f g a b} (h : P.rel d f a) (k : P.rel e g b) :
    P.rel (d+e) (f*g) (a*b) := by
  by_cases hd : d < 0
  · rw [rel, ite_eq_left hd] at h
    rw [h.1, h.2, zero_mul, zero_mul]
    exact P.rel_zero _
  by_cases he : e < 0
  · rw [rel, ite_eq_left he] at k
    rw [k.1, k.2, mul_zero, mul_zero]
    exact P.rel_zero _
  by_cases hm : 1 < d+e
  · unfold rel; split_ifs <;> omega
  rcases show d = 0 ∧ e = 0 ∨ d = 0 ∧ e = 1 ∨ d = 1 ∧ e = 0 by omega
      with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact P.mul h k
  · exact P.mul_linear h k
  · rw [mul_comm f g, mul_comm a b]
    exact P.mul_linear k h

/-- Generated relation. Definitional at weights 0 and 1. -/
def poly : PolyRel X R S where
  rel := P.rel
  zero := P.rel_zero
  rat := P.rat
  add := P.rel_add
  mul := P.rel_mul

end JustLinear
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
