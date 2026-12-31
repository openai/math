module

public import Mathlib.Basic.Real.Basic

/-!
# Polynomial rates

Bookkeeping for estimates with polynomial dependence on a (nonnegative) radius. Using
bundled rates lets us add, multiply and compose bounds without having to explicitly choose
the resulting exponent.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false
@[expose] public section
noncomputable section

/-- A bounding function of at most polynomial growth. Only used on nonnegative inputs. -/
structure Rate where
  toFun : ℝ → ℝ
  nonneg ⦃x⦄ : 0 ≤ x → 0 ≤ toFun x
  mono ⦃x y⦄ : 0 ≤ x → x ≤ y → toFun x ≤ toFun y
  bound : ∃ C > (0 : ℝ), ∃ n : ℕ, ∀ x ≥ 0, toFun x ≤ C * (1 + x)^n

namespace Rate

instance : CoeFun Rate fun _ => ℝ → ℝ := ⟨Rate.toFun⟩

/-- A constant rate. -/
def const (c : ℝ) (h : 0 ≤ c) : Rate where
  toFun _ := c
  nonneg _ _ := h
  mono _ _ _ _ := le_rfl
  bound := ⟨1+c, add_pos_of_pos_of_nonneg one_pos h, 0, fun _ _ => by
    rw [pow_zero, mul_one]
    exact le_add_of_nonneg_left zero_le_one⟩

/-- The identity rate. -/
def X : Rate where
  toFun x := x
  nonneg _ := id
  mono _ _ _ := id
  bound := ⟨1, one_pos, 1, fun _ _ => by
    rw [pow_one, one_mul]
    exact le_add_of_nonneg_left zero_le_one⟩

instance : Zero Rate := ⟨const 0 le_rfl⟩
instance : One Rate := ⟨const 1 zero_le_one⟩

instance : Add Rate := ⟨fun f g => {
  toFun := fun x => f x + g x
  nonneg := fun _ hx => add_nonneg (f.nonneg hx) (g.nonneg hx)
  mono := fun _ _ hx h => add_le_add (f.mono hx h) (g.mono hx h)
  bound := by
    obtain ⟨C, hC, m, hf⟩ := f.bound
    obtain ⟨D, hD, n, hg⟩ := g.bound
    refine ⟨C+D, add_pos hC hD, max m n, fun x hx => (add_le_add (hf x hx) (hg x hx)).trans ?_⟩
    have h : 1 ≤ 1+x := le_add_of_nonneg_right hx
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_left ..)) hC.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_right ..)) hD.le)
}⟩

instance : Mul Rate := ⟨fun f g => {
  toFun := fun x => f x * g x
  nonneg := fun _ hx => mul_nonneg (f.nonneg hx) (g.nonneg hx)
  mono := fun _ _ hx h =>
    mul_le_mul (f.mono hx h) (g.mono hx h) (g.nonneg hx) (f.nonneg (hx.trans h))
  bound := by
    obtain ⟨C, hC, m, hf⟩ := f.bound
    obtain ⟨D, hD, n, hg⟩ := g.bound
    refine ⟨C*D, mul_pos hC hD, m+n, fun x hx => ?_⟩
    rw [pow_add, mul_mul_mul_comm C D]
    exact mul_le_mul (hf x hx) (hg x hx) (g.nonneg hx) ((f.nonneg hx).trans (hf x hx))
}⟩

instance : Pow Rate ℕ := ⟨fun f n => {
  toFun := fun x => (f x)^n
  nonneg := fun _ hx => pow_nonneg (f.nonneg hx) n
  mono := fun _ _ hx h => pow_le_pow_left₀ (f.nonneg hx) (f.mono hx h) n
  bound := by
    obtain ⟨C, hC, m, hf⟩ := f.bound
    refine ⟨C^n, pow_pos hC n, m*n, fun x hx => ?_⟩
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (f.nonneg hx) (hf x hx) n
}⟩

@[simp] lemma X_apply (x : ℝ) : X x = x := rfl
@[simp] lemma const_apply (c : ℝ) (h : 0 ≤ c) (x : ℝ) : const c h x = c := rfl
@[simp] lemma zero_apply (x : ℝ) : (0 : Rate) x = 0 := rfl
@[simp] lemma one_apply (x : ℝ) : (1 : Rate) x = 1 := rfl
@[simp] lemma add_apply (f g : Rate) (x : ℝ) : (f + g) x = f x + g x := rfl
@[simp] lemma mul_apply (f g : Rate) (x : ℝ) : (f * g) x = f x * g x := rfl
@[simp] lemma pow_apply (f : Rate) (n : ℕ) (x : ℝ) : (f ^ n) x = (f x)^n := rfl

/-- Composition of rates. -/
def comp (f g : Rate) : Rate where
  toFun x := f (g x)
  nonneg _ hx := f.nonneg (g.nonneg hx)
  mono _ _ hx h := f.mono (g.nonneg hx) (g.mono hx h)
  bound := by
    obtain ⟨C, hC, n, hf⟩ := f.bound
    obtain ⟨D, hD, m, hg⟩ := (const C hC.le * (1+g)^n).bound
    exact ⟨D, hD, m, fun x hx => (hf _ (g.nonneg hx)).trans (hg x hx)⟩

@[simp] lemma comp_apply (f g : Rate) (x : ℝ) : f.comp g x = f (g x) := rfl

end Rate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
