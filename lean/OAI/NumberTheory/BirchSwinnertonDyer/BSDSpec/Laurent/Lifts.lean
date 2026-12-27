module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Spell


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent

open CategoryTheory

variable {P : Plaza} {S : Finset Nat.Primes} {W : World S} {I : Finset ℝ} {T : Ab ⥤ P.Δ}

/-- All windows are color-independent. -/
def Shape.Plain (a : Shape I) : Prop := ∀ (i : ℝ) g h, a.wind i g = a.wind i h

namespace Impact

namespace Lifts

abbrev Test (W : World S) (I : Finset ℝ) (ℓ : ℝ) :=
  {a : Shape I // (Mode.glob (W := W)).Ok a ∧ a.Plain ∧ a.Short ℓ}

variable (D : Spell P W I T) (B : FiniteAb) {ℓ : ℝ}

abbrev place (v : W.V) (a : Test W I ℓ) : Windmill (.laur v) I :=
  ⟨a.val, trivial⟩

abbrev mer (a : Test W I ℓ) :=
  P.out.obj (D.V .glob ⟨a.val, a.prop.1⟩ B)

abbrev localVal (a : Test W I ℓ) (v : W.V) :=
  P.out.obj (D.V (.laur v) (place v a) B)

abbrev expand (a : Test W I ℓ) (v : W.V) :
    mer D B a ⟶ localVal D B a v :=
  P.out.map (D.move (Mode.toLaur v) le_rfl B)

abbrev go {a b : Test W I ℓ} (h : a ≤ b) (v : W.V) :
    localVal D B a v ⟶ localVal D B b v :=
  P.out.map (D.move le_rfl h B)

def On (q : Test W I ℓ → Prop) : Prop :=
  ∀ {Z : P.PIP} (x : ∀ a, q a → ∀ v, Z ⟶ localVal D B a v),
    (∀ a b (h : a ≤ b) ha hb,
      ∃ d, ∀ v, x a ha v ≫ go D B h v - x b hb v = d ≫ expand D B b v) →
    ∃ Z', ∃ e : Z' ⟶ Z, Epi e ∧
      ∃ y : ∀ a, q a → ∀ v, Z' ⟶ localVal D B a v,
        (∀ a ha, ∃ d, ∀ v, y a ha v - e ≫ x a ha v = d ≫ expand D B a v) ∧
        ∀ a b (h : a ≤ b) ha hb v, y a ha v ≫ go D B h v = y b hb v

end Lifts

/-- Lifting modulo expansions, after an epi base change. -/
def ExactFaces (D : Spell P W I T) : Prop :=
  ∀ B, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ reach S → ∀ s : Finset ℝ, s.Nonempty →
    Lifts.On D B (fun a : Lifts.Test W I ℓ => a.val.face = s) ∧
    Lifts.On D B (fun a : Lifts.Test W I ℓ => s ⊆ a.val.face)

end Impact
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent
