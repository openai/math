module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Knapsack

/-!
# Knapsacks with an extra role in reserve

An extra eligibility criterion for wallet issuance at an actual station:
we may need to enlarge the X tester roles before engaging the Glow estimate.
By keeping this new role apart we can then use it in the seeds in a second
variant, with **no** change to either of the Y roles. We include a criterion
for obtaining this extra space in the ordinary layouts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Knapsack

open Galley Set

variable {k : Knapsack}

abbrev used (k : Knapsack) : Set ℕ :=
  (k.X.rolesSeed ∪ k.Y.rolesSeed) ∪ (k.X.rolesTest ∪ k.Y.rolesTest)

structure Reserved (k : Knapsack) : Prop extends k.Sound where
  more : ∃ v, Layout.Frequent v ∧ Disjoint v k.used ∧ Layout.Frequent (k.used ∪ v)ᶜ

lemma Reserved.next (h : k.Reserved) : k.next.Reserved :=
  ⟨h.toSound.next, h.more⟩

lemma Sound.reserved (s : k.Sound) (h : k.used ⊆ Layout.R ∪ Layout.R₀) : k.Reserved := by
  refine ⟨s, _, Layout.frequent_mod 2 (by decide), disjoint_left.mpr ?_,
    (Layout.frequent_mod 3 (by decide)).mono ?_⟩
  · intro n (e : n % 8 = 2) b
    have : n % 4 = 0 ∨ n % 4 = 1 := h b
    omega
  · intro n (e : n % 8 = 3)
    rintro (b | b)
    · have : n % 4 = 0 ∨ n % 4 = 1 := h b
      omega
    · change n % 8 = 2 at b
      omega

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Knapsack
