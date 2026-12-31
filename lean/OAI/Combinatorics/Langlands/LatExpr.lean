module

public import Mathlib.Order.Lattice
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Basic.Finite.Sum

/-!
# Lattice expressions

Small syntax for finite expressions using binary supremum and infimum.
No constants (they can be supplied as variables).
-/

@[expose] public section

namespace OAI.Combinatorics.Langlands

inductive LatExpr (α : Type*) where
  | leaf : α → LatExpr α
  | sup : LatExpr α → LatExpr α → LatExpr α
  | inf : LatExpr α → LatExpr α → LatExpr α

namespace LatExpr

variable {α β X Y : Type*}

instance : Max (LatExpr α) := ⟨sup⟩
instance : Min (LatExpr α) := ⟨inf⟩

/-- Evaluation. Only the two binary operations are needed.
Evaluation into `LatExpr` itself is substitution. -/
def eval [Max X] [Min X] : LatExpr α → (α → X) → X
  | .leaf x, f => f x
  | .sup a b, f => a.eval f ⊔ b.eval f
  | .inf a b, f => a.eval f ⊓ b.eval f

def map (e : LatExpr α) (f : α → β) : LatExpr β := e.eval (fun a => .leaf (f a))

section
variable [Max X] [Min X] [Max Y] [Min Y] (f : α → X)

@[simp] theorem eval_leaf (a : α) : (leaf a).eval f = f a := rfl

@[simp] theorem eval_sup (a b : LatExpr α) : (sup a b).eval f = a.eval f ⊔ b.eval f := rfl

@[simp] theorem eval_inf (a b : LatExpr α) : (inf a b).eval f = a.eval f ⊓ b.eval f := rfl

@[simp] theorem max_eq_sup (a b : LatExpr α) : a ⊔ b = sup a b := rfl
@[simp] theorem min_eq_inf (a b : LatExpr α) : a ⊓ b = inf a b := rfl

theorem eval_rel (e : LatExpr α) (r : X → Y → Prop)
    (sup : ∀ {x x' y y'}, r x y → r x' y' → r (x ⊔ x') (y ⊔ y'))
    (inf : ∀ {x x' y y'}, r x y → r x' y' → r (x ⊓ x') (y ⊓ y'))
    {f : α → X} {g : α → Y} (h : ∀ a, r (f a) (g a)) :
    r (e.eval f) (e.eval g) := by
  induction e with
  | leaf a => exact h a
  | sup a b ha hb => exact sup ha hb
  | inf a b ha hb => exact inf ha hb

theorem eval_eval (e : LatExpr α) (f : α → LatExpr β) (g : β → X) :
    (e.eval f).eval g = e.eval (fun a => (f a).eval g) := by
  induction e with
  | leaf => rfl
  | sup _ _ ha hb => simp only [eval_sup, max_eq_sup, ha, hb]
  | inf _ _ ha hb => simp only [eval_inf, min_eq_inf, ha, hb]

theorem eval_map (e : LatExpr α) (f : α → β) (g : β → X) :
    (e.map f).eval g = e.eval (fun a => g (f a)) :=
  eval_eval _ _ _

end

theorem eval_mono [Lattice X] (e : LatExpr α) {f g : α → X} (h : ∀ a, f a ≤ g a) :
    e.eval f ≤ e.eval g :=
  e.eval_rel (· ≤ ·) sup_le_sup inf_le_inf h

/-- Swap joins and meets. -/
def dual : LatExpr α → LatExpr α
  | .leaf x => .leaf x
  | .sup a b => .inf a.dual b.dual
  | .inf a b => .sup a.dual b.dual

/-- Add up costs, counting each occurrence separately. -/
def cost [Add X] : LatExpr α → (α → X) → X
  | .leaf x, f => f x
  | .sup a b, f => a.cost f + b.cost f
  | .inf a b, f => a.cost f + b.cost f

theorem le_cost {Z : Type*} [Max X] [Min X] [Max Y] [Min Y]
    [Add Z] [Preorder Z]
    (add : ∀ {x x' y y' : Z}, x ≤ x' → y ≤ y' → x + y ≤ x' + y')
    (e : LatExpr α) (d : X → Y → Z)
    (sup : ∀ x x' y y', d (x ⊔ x') (y ⊔ y') ≤ d x y + d x' y')
    (inf : ∀ x x' y y', d (x ⊓ x') (y ⊓ y') ≤ d x y + d x' y')
    {f : α → X} {g : α → Y} {c : α → Z} (h : ∀ a, d (f a) (g a) ≤ c a) :
    d (e.eval f) (e.eval g) ≤ e.cost c := by
  induction e with
  | leaf a => exact h a
  | sup _ _ ha hb => exact (sup _ _ _ _).trans (add ha hb)
  | inf _ _ ha hb => exact (inf _ _ _ _).trans (add ha hb)


@[simp] theorem map_leaf (a : α) (f : α → β) : (leaf a).map f = leaf (f a) := rfl
@[simp] theorem map_sup (a b : LatExpr α) (f : α → β) :
    (sup a b).map f = sup (a.map f) (b.map f) := rfl
@[simp] theorem map_inf (a b : LatExpr α) (f : α → β) :
    (inf a b).map f = inf (a.map f) (b.map f) := rfl

theorem map_map (e : LatExpr α) (f : α → β) (g : β → X) :
    (e.map f).map g = e.map (g ∘ f) :=
  eval_map _ _ _

/-- Every expression comes from an expression on finitely many leaves. -/
theorem exists_finite (e : LatExpr α) :
    ∃ (ι : Type) (_ : Finite ι) (d : LatExpr ι) (f : ι → α), d.map f = e := by
  induction e with
  | leaf a => exact ⟨Unit, inferInstance, .leaf (), fun _ => a, rfl⟩
  | sup _ _ ha hb =>
    obtain ⟨ι, _, a, f, rfl⟩ := ha
    obtain ⟨κ, _, b, g, rfl⟩ := hb
    refine ⟨ι ⊕ κ, inferInstance, .sup (a.map .inl) (b.map .inr), Sum.elim f g, ?_⟩
    rw [map_sup, map_map, map_map]; rfl
  | inf _ _ ha hb =>
    obtain ⟨ι, _, a, f, rfl⟩ := ha
    obtain ⟨κ, _, b, g, rfl⟩ := hb
    refine ⟨ι ⊕ κ, inferInstance, .inf (a.map .inl) (b.map .inr), Sum.elim f g, ?_⟩
    rw [map_inf, map_map, map_map]; rfl

theorem cost_zero [AddZeroClass X] (e : LatExpr α) :
    e.cost (fun _ => (0 : X)) = 0 := by
  induction e with
  | leaf => rfl
  | sup _ _ ha hb | inf _ _ ha hb => rw [cost, ha, hb, add_zero]

theorem cost_mono [AddCommMonoid X] [PartialOrder X] [IsOrderedAddMonoid X]
    (e : LatExpr α) {f g : α → X} (h : ∀ i, f i ≤ g i) :
    e.cost f ≤ e.cost g := by
  induction e with
  | leaf i => exact h i
  | sup _ _ ha hb | inf _ _ ha hb => exact add_le_add ha hb

theorem cost_hom [Add X] [Add Y] (e : LatExpr α)
    (g : X → Y) (hg : ∀ a b, g (a + b) = g a + g b) (f : α → X) :
    g (e.cost f) = e.cost (g ∘ f) := by
  induction e with
  | leaf => rfl
  | sup _ _ ha hb | inf _ _ ha hb => rw [cost, cost, hg, ha, hb]

end LatExpr

end OAI.Combinatorics.Langlands
