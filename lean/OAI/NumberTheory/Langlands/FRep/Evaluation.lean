module

public import OAI.NumberTheory.Langlands.FRep.K
public import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Evaluation of characters modulo primes

For finite `G` over an algebraically closed field of characteristic zero,
specialize a maximal ideal of the virtual character ring at an element and a
maximal ideal of the ring of algebraic integers in the field.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] [IsAlgClosed k]
  {G : Type*} [Group G]

private theorem comm_induction [IsMulCommutative G] (P : K k G → Prop)
    (h : ∀ χ, P (line χ).Kcl)
    (hs : ∀ x y, P x → P y → P (x - y)) (x : K k G) : P x := by
  induction x using K.induction with
  | of i =>
    rw [← i.Kcl_out, (iso_line i.simple_out.dim_of_comm).Kcl]
    exact h _
  | sub _ _ a b => exact hs _ _ a b

variable [Finite G]

omit [IsAlgClosed k] in
theorem Brauer.isIntegral_line (χ : G →* k) (g : G) : IsIntegral ℤ (χ g) :=
  IsIntegral.of_pow (orderOf_pos g) (by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
    exact isIntegral_one)

private theorem integral_comm [IsMulCommutative G] (g : G) (x : K k G) :
    IsIntegral ℤ (x.char g) := by
  refine comm_induction (fun x => IsIntegral ℤ (x.char g)) ?_ ?_ x
  · intro χ
    rw [K.char_Kcl, char_line]
    exact Brauer.isIntegral_line χ g
  · intro x y hx hy
    rw [map_sub]
    exact hx.sub hy

namespace K

theorem integral_char (x : K k G) (g : G) : IsIntegral ℤ (x.char g) := by
  let h : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers _⟩
  simpa only [K.char_comp] using! integral_comm h (x.comp (Subgroup.zpowers g).subtype)

/-- Evaluate character, as algebraic integer. -/
def intEval (g : G) : K k G →+* integralClosure ℤ k :=
  ((Pi.evalRingHom _ g).comp char).codRestrict _ fun x => x.integral_char g

@[simp] theorem coe_intEval (x : K k G) (g : G) :
    (intEval g x : k) = x.char g := rfl

private theorem frobenius_comm [IsMulCommutative G] {R : Type*} [CommRing R]
    (f : integralClosure ℤ k →+* R) (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) (g : G) (x : K k G) :
    f (intEval (g ^ p ^ n) x) = f (intEval g x) ^ p ^ n := by
  refine comm_induction (fun x => f (intEval (g ^ p ^ n) x) =
    f (intEval g x) ^ p ^ n) ?_ ?_ x
  · intro χ
    rw [← map_pow]
    congr 1
    apply Subtype.ext
    simp
  · intro x y hx hy
    rw [map_sub, map_sub, map_sub, map_sub, hx, hy, sub_pow_char_pow]

theorem intEval_comp {B : Type*} [Group B] [Finite B] (x : K k G) (f : B →* G) (b : B) :
    intEval b (x.comp f) = intEval (f b) x :=
  Subtype.ext (char_comp ..)

theorem intEval_frobenius {R : Type*} [CommRing R]
    (f : integralClosure ℤ k →+* R) (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) (g : G) (x : K k G) :
    f (intEval (g ^ p ^ n) x) = f (intEval g x) ^ p ^ n := by
  let h : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers _⟩
  simpa only [intEval_comp, map_pow] using!
    frobenius_comm f p n h (x.comp (Subgroup.zpowers g).subtype)

theorem maximal_eq_eval [CharZero k] (M : Ideal (K k G)) [M.IsMaximal] :
    ∃ g : G, ∃ m : Ideal (integralClosure ℤ k), m.IsMaximal ∧ m.comap (intEval g) = M := by
  obtain ⟨g, hg⟩ : ∃ g : G, RingHom.ker (intEval g) ≤ M := by
    by_contra! hf
    have h (g : G) : ∃ x : K k G, intEval g x = 0 ∧ x ∉ M := by
      by_contra! he
      exact hf g (fun x hx => he x hx)
    choose x hx hne using h
    let := Fintype.ofFinite G
    have hz : ∏ g, x g = 0 := by
      apply char_injective
      rw [map_zero]
      funext g
      change (intEval g (∏ g, x g) : k) = 0
      rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ g) (hx g)]
      rfl
    have : ∏ g, x g ∈ M := hz.symm ▸ M.zero_mem
    obtain ⟨g, _, hg⟩ := Ideal.IsPrime.prod_mem_iff.mp this
    exact hne g hg
  let : Algebra (K k G) (integralClosure ℤ k) := (intEval g).toAlgebra
  have : Algebra.IsIntegral (K k G) (integralClosure ℤ k) :=
    Algebra.IsIntegral.tower_top ℤ
  exact ⟨g, Ideal.exists_ideal_over_maximal_of_isIntegral M hg⟩

end K

omit [IsAlgClosed k] in
theorem Brauer.residue_char_prime (m : Ideal (integralClosure ℤ k)) [m.IsMaximal] :
    Nat.Prime (ringChar (integralClosure ℤ k ⧸ m)) := by
  apply (CharP.char_is_prime_or_zero (integralClosure ℤ k ⧸ m) _).resolve_right
  intro hz
  have := (CharP.ringChar_zero_iff_CharZero _).mp hz
  have he : m.comap (algebraMap ℤ _) = ⊥ := by
    apply bot_unique
    intro n hn
    change n = 0
    have h : Ideal.Quotient.mk m (algebraMap ℤ _ n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hn
    simpa using h
  apply Int.not_isField
  rw [Ring.isField_iff_maximal_bot, ← he]
  exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal m

end OAI.NumberTheory.Langlands.FRep
