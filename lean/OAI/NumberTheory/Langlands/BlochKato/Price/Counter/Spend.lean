module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Deck

/-!
# Unifying wallet problem and targets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {p : Finset I}
variable (C : Room k (p : Set I)) (W : Wallet C.toPre) (t : Test k I)

abbrev value := C.charge.ofBill

def spend (n : ℕ) : Set ℝ :=
  {r | ∃ x y, W.has x ∧ W.has y ∧ Match C.toPre t n x y ∧
    0 < value C y ∧ r = value C x / value C y}

def Floor (d : ℝ) :=
  ∀ n x y, W.has x → W.has y → Match C.toPre t n x y →
    d^n * value C y ≤ value C x

/-- An extension on the wallet. -/
def Loyal (D : Room k (p : Set I)) :=
  ∃ f : C.toPre.Hom D.toPre, ∀ x, W.has (C.toPre.bill x) → D.h (f.map x) = C.h x

def LowerAPI : Prop :=
  ∀ {k I : Type} [NormedField k] [IsUltrametricDist k] {p : Finset I},
    p.Nonempty → ∀ (C : Room k (p : Set I)) (W : Wallet C.toPre) (t : Test k I),
      t.On p → ∀ {d : ℝ}, 0 ≤ d → Floor C W t d →
      ∃ (D : Room k (p : Set I)) (z : ℕ → D.V),
        Loyal C W D ∧ d ≤ D.h (D.toPre.eval t.P z) ∧ D.h (D.toPre.eval t.Q z) ≤ 1

/-- The absolute problem is a special wallet problem, mapping into
the all-wallet problem in every room of the same width on this patch. -/
structure ScalarAPI : Prop where
  absolute {k I : Type} [NormedField k] [IsUltrametricDist k] {p : Finset I}
    (hp : p.Nonempty) (w : ℝ) (hw : 0 ≤ w) (hw' : p.card = 1 → w = 0) :
    ∃ (C : Room k (p : Set I)) (W : Wallet C.toPre),
      C.width p = w ∧
      (∀ t, diagonal p w t = spend C W t) ∧
      ∀ D : Room k (p : Set I), D.width p = w →
        ∀ t n, spend C W t n ⊆ spend D (Wallet.all _) t n
  zero (k : Type) [NormedField k] [IsUltrametricDist k] {I : Type} (s : Set I) :
    ∃ C : Room k s, (∀ p, Active s p → C.width p = 0) ∧
      (∀ x, ∃ a : k, C.h x = ‖a‖) ∧
      ∀ x, x ∈ Submodule.span k (C.toPre.mark '' {m | m.On s})

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
