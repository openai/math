module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Comparing word costs

A deterministic coupling argument via Hall's theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection.Match

open Function

lemma single {A B : Type} [Finite A] [Finite B] (f : A → ℕ) (g : B → ℕ)
    (h : ∀ a, Nat.card {x // f a ≤ f x} ≤ Nat.card {y // f a ≤ g y}) :
    ∃ e : A → B, Injective e ∧ ∀ x, f x ≤ g (e x) := by
  classical
  let := Fintype.ofFinite B
  let t (a : A) := Finset.univ.filter (fun y => f a ≤ g y)
  suffices ∃ e : A → B, Injective e ∧ ∀ a, e a ∈ t a by simpa [t]
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective']
  intro s
  rcases s.eq_empty_or_nonempty with hempty | hs
  · simp [hempty]
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image f hs
  have c (s : Finset A) : Nat.card s = s.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← c]
  calc
    _ ≤ Nat.card {x // f a ≤ f x} :=
      Nat.card_le_card_of_injective (fun x => ⟨x.val, hmin _ x.property⟩)
        (fun _ _ he => by have e := congrArg Subtype.val he; exact Subtype.ext e)
    _ ≤ _ := h a
    _ ≤ Nat.card (s.biUnion t) :=
      Nat.card_le_card_of_injective
        (fun y => ⟨y.val, Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, y.property⟩⟩⟩)
        (fun _ _ he => by have e := congrArg Subtype.val he; exact Subtype.ext e)
    _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

variable {I X Y : Type}

lemma card_pad {A : Type} (p : A → Prop) :
    Nat.card {a : A × X // p a.1} = Nat.card {a // p a} * Nat.card X := by
  rw [Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd, Nat.card_prod]

lemma words [Fintype I] [Finite X] [Finite Y]
    {A B : I → Type} [∀ i, Finite (A i)] [∀ i, Finite (B i)]
    (f : ∀ i, A i → ℕ) (g : ∀ i, B i → ℕ)
    (h : ∀ i a, Nat.card {x // f i a ≤ f i x} * Nat.card X ≤
      Nat.card {y // f i a ≤ g i y} * Nat.card Y)
    (n : ℕ) :
    Nat.card {a : ∀ i, A i // n ≤ ∑ i, f i (a i)} * Nat.card X ^ Nat.card I ≤
    Nat.card {b : ∀ i, B i // n ≤ ∑ i, g i (b i)} * Nat.card Y ^ Nat.card I := by
  have hi i := single (fun a : A i × X => f i a.1) (fun b : B i × Y => g i b.1) (by
    intro a
    rw [card_pad (fun x => f i a.1 ≤ f i x), card_pad (fun y => f i a.1 ≤ g i y)]
    exact h i a.1)
  choose e he hc using hi
  rw [← Nat.card_fun, ← Nat.card_fun, ← card_pad, ← card_pad]
  let out (a : (∀ i, A i) × (I → X)) : (∀ i, B i) × (I → Y) :=
    (fun i => (e i (a.1 i, a.2 i)).1, fun i => (e i (a.1 i, a.2 i)).2)
  refine Nat.card_le_card_of_injective
    (fun a => ⟨out a.val, a.property.trans (Finset.sum_le_sum
      (fun i _ => hc i (a.val.1 i, a.val.2 i)))⟩) ?_
  intro a b hab
  have heq (i : I) : (a.val.1 i, a.val.2 i) = (b.val.1 i, b.val.2 i) := by
    have eq : out a.val = out b.val := congrArg Subtype.val hab
    apply he i
    exact Prod.ext (congrFun (congrArg Prod.fst eq) i) (congrFun (congrArg Prod.snd eq) i)
  exact Subtype.ext (Prod.ext (funext fun i => (Prod.mk.inj (heq i)).1)
    (funext fun i => (Prod.mk.inj (heq i)).2))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection.Match
