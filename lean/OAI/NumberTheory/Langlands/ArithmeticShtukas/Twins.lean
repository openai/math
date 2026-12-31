module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.HorizAPI

/-!
# Horizontal relations

Paired analogue of `Horizontal`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open EN ArithmeticIntersections

variable {K : LabelKit} {G : Geo K}

abbrev Duple (G : Geo K) := ∀ A : Lab K, State G A → State G A → Prop

structure Duple.Stable (r : Duple G) (height : ∀ {A}, State G A → EReal) : Prop where
  closed (A) : IsClosed {z : State G A × State G A | r A z.1 z.2}
  clear {A x} : height x = 0 → r A x x
  dilate {A x x'} : r A x x' → ∀ t : ℝ, 0 ≤ t → r A (dilate t x) (dilate t x')
  tens {A B x x' y y'} : r A x x' → r B y y' → r _ (x ⊗ₑ y) (x' ⊗ₑ y')
  push {A B x x'} (e : Lab.Gate A B) : r A x x' → r _ (push e x) (push e x')
  interp {A x x' y y'} :
    r A x x' → r A y y' →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, r A (interp x y t) (interp x' y' t)
  erase {A} {x x' : State G A} :
    (∀ ε > (0 : ℝ), ∃ C, ∃ y y', r (A.prod C) y y' ∧
      dist y (x ⊗ₑ 0) ≤ ε ∧ dist y' (x' ⊗ₑ 0) ≤ ε) → r A x x'

structure Twins (B : Base) (N : Sky K B.R) (E : GField)
    (twin : Gal(E/ℚ) → Duple N.gen) : Prop where
  stable (σ) : (twin σ).Stable N.height
  wave {A} {x : TimeGroup Gal(E/ℚ) → State N.gen A} :
    Horizontal.Wave B N E x → ∀ σ, twin σ A (x 1) (x (1, σ))

end OAI.NumberTheory.Langlands.ArithmeticShtukas
