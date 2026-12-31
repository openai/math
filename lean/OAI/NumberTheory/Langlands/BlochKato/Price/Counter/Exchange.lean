module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Semiring

/-!
# Exchange contract
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {R : Type} [CommSemiring R] [Preorder R]

structure Market (w : ℝ) (C K : R → ℝ → Prop) : Prop where
  width : 0 ≤ w
  cm (x : R) : Monotone (x * ·)
  nn {x a} : C x a → 0 ≤ a
  times {x y a b} : C x a → C y b → C (x*y) (a*b)
  plus {x y a b} : C x a → C y b → C (x+y) (soft w a b)
  drop {x y a} : x ≤ y → C y a → C x a
  zero : C 0 0
  cover (x) : ∃ a, C x a
  one : K 1 1
  join {x y a b} : K x a → K y b → ∃ z, K z (a*b) ∧ z ≤ x*y
  upper {x a} : K x a → C x a
  lower {x a b} : K x a → C x b → a ≤ b


/-- The semantic preorder. `Can Sell x y` if in every multiplicative context
`x` sells wherever `y` does. -/
def Can {S : Type} [Mul S] (Sell : S → ℝ → Prop) (x y : S) : Prop :=
  ∀ z a, Sell (y * z) a → Sell (x * z) a

def ExchangeAPI : Prop :=
  ∀ {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I} [Finite s]
    (C : Pre O K s) {w} {Sell Keep : C.Doc Unit → ℝ → Prop},
    Market w Sell Keep →
    ∀ (z) {d : ℝ}, 0 ≤ d →
    (∀ n : ℕ, 0 < n → ∀ x a, Keep x a → ∀ b, Sell (z^n * x) b → d^n*a ≤ b) →
    ∃ h : Charge C, (∀ x a, Sell x a → h.ofBill x ≤ a) ∧
      (∀ x a, Keep x a → h.ofBill x = a) ∧ d ≤ h.ofBill z ∧
      ∀ x y, Can Sell x y → h.ofBill x ≤ h.ofBill y

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
