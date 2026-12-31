module

public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Near-limiting cocones in a length category

Used in Paper 04 to assemble masks (see also `Mask.Basic`). We don't
need to enlarge the category à la Lemma assembly:limits: we are already in a rich
ambient category with good sequential completeness, and only take limits with legs
converging to an isomorphism in length.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C]

/-- A sequential completeness property on specified inputs.

Suppose we have objects of length ≤ r, and maps forwards between them. Suppose all far
enough forward maps have image of length nearly r. Then there's a length-r object
receiving compatible maps of eventual image length nearly r.
-/
def Climb (ℓ : Length C ℝ) (P : C → Prop) : Prop :=
  ∀ (r : ℝ) (X : ℕ → C), (∀ n, P (X n)) → (∀ n, ℓ (X n) ≤ r) →
    ∀ (f : ∀ ⦃n m⦄, n ≤ m → Mor (X n) (X m)),
      (∀ n, f (Nat.le_refl n) = aid (X n)) →
      (∀ n m k (h : n ≤ m) (h' : m ≤ k), f h ≫ₐ f h' = f (h.trans h')) →
      (∀ ε > 0, ∃ n, ∀ m ≥ n, ∀ k (h : m ≤ k), r - ε ≤ ℓ.rk (f h)) →
      ∃ (Y : C) (g : ∀ n, Mor (X n) Y), ℓ Y = r ∧
        (∀ n m (h : n ≤ m), f h ≫ₐ g m = g n) ∧ (∀ ε > 0, ∃ n, r - ε ≤ ℓ.rk (g n))

end OAI.NumberTheory.Langlands
