module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Slow
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Weave

/-!
# Harvesting a polynomial family of solutions
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED Filter Module
open scoped Ac Scalar

variable {X : Type} (V : Submodule K0 (X → K0))
variable (l : Filter X)

/-- Every power is detected. -/
def Detects : Prop :=
  ∀ n : ℕ, ∀ f ∈ V ^ n, f =ᶠ[l] 0 → f = 0

variable [Module.Finite K0 V]

theorem Detects.select (det : Detects V l) (n : ℕ) (S : X → Prop) (hs : ∀ᶠ x in l, S x) :
    ∃ p : Puncture (V ^ n), ∀ x ∈ p.s, S x :=
  letI := (power_bound V n).1
  Puncture.select S fun f hf h => det n f hf (hs.mono h)

omit [Module.Finite K0 V] in
theorem card_pos {b : X → K0} (mem : b ∈ V) {x} (hx : b x ≠ 0)
    (n : ℕ) (p : Puncture (V ^ n)) : Nonempty p.s := by
  by_contra! emp
  have h := p.interpolate (V.pow_mem_pow mem n) x
  exact pow_ne_zero _ hx (by simpa using h.symm)
def Slow (n : ℕ) (δ : ℝ) : Prop :=
  (finrank K0 (V ^ (n+1) : Submodule K0 (X → K0)) : ℝ) ≤
  (1 + δ) * finrank K0 (V ^ n : Submodule K0 (X → K0))

theorem slow {δ : ℝ} (hp : 0 < δ) : ∃ n, Slow V n δ :=
  slow_power V hp

variable [l.NeBot]
variable {C : Ac} [Scalar C] [Abel C] [Measured C] {Y Z : C}

theorem harvest (det : Detects V l)
    {b : X → K0} (mem : b ∈ V) (nz : ∀ᶠ x in l, b x ≠ 0)
    {n : ℕ} {δ : ℝ} (sl : Slow V n δ)
    {f : X → Mor Y Z} (hf : Based V f)
    (S : X → Prop) (hs : ∀ᶠ x in l, S x) :
    ∃ (O : C) (P : X → Mor O Y), Based (V ^ n) P ∧
      (∀ x, P x ≫ₐ f x = 0) ∧
      ∀ {T : C} (g : Mor Y T) (a : ℝ),
        (∀ x, S x → a ≤ (len C).sb (g.push (f x).ker)) →
        ∀ l' : Filter X, Detects V l' →
        ∃ᶠ x in l', a - δ * len C Z ≤ (len C).sb (P x ≫ₐ g).range := by
  obtain ⟨p,hp⟩ := Detects.select V l det n _ (nz.and hs)

  have mul : ∀ a ∈ V ^ n, ∀ b ∈ V, a*b ∈ V ^ (n+1) := by
    rw [pow_succ]
    exact fun _ h _ j => Submodule.mul_mem_mul h j
  have := (power_bound V (n+1)).1
  obtain ⟨q,hq⟩ := Puncture.extend_plain (p.onto_mul b
    (fun i hi => (hp i hi).1) (fun a ha => mul a ha _ mem))
  obtain ⟨O,P,hP,eq,h⟩ := weave p q f (len C) mul hq hf
  refine ⟨O,P,hP,eq,?_⟩
  intro T g a ha l' det' bad
  obtain ⟨t,ht⟩ := Detects.select V l' det' n _ bad
  obtain ⟨x,hx⟩ := nz.exists
  have := card_pos V mem hx n t
  have lo := Finset.sum_le_sum (s := Finset.univ) (fun (i : p.s) _ => ha _ (hp _ i.2).2)
  have hi := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun (i : t.s) _ => lt_of_not_ge (ht _ i.2))
  have budget : (q.s.card - (p.s.card : ℝ)) * len C Z ≤ δ * p.s.card * len C Z := by
    apply mul_le_mul_of_nonneg_right _ ((len C).nonneg _)
    rw [p.card, q.card]
    rw [sub_le_iff_le_add, add_comm (δ * _), ← one_add_mul]
    exact sl
  have z := ((lo.trans (h g t)).trans_lt (add_lt_add_of_le_of_lt budget hi))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, p.card, t.card] at z
  linarith only [z]

end OAI.ArithmeticGeometry.Langlands.Script.Generic
