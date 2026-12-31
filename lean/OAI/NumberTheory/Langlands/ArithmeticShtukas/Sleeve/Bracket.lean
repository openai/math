module

public import OAI.NumberTheory.Langlands.PriceCuts

/-! The last-cell record bracket, in sleeve sweep units. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open CategoryTheory

variable {C : TriCat.{0}}

def Bracket (P : Price C) (y : C → ℝ) (τ : ℝ) (v : C) : Prop :=
  (∃ b : ℝ, 67 / 100 ≤ b ∧ b ≤ 99 / 100 ∧ y (P.lower b v) ≤ τ) ∧
  (∃ b : ℝ, 67 / 100 ≤ b ∧ b ≤ 99 / 100 ∧ -τ ≤ y (P.lower b v))

def Safe (P : Price C) (y : C → ℝ) (τ : ℝ) {u v : C} (f : u ⟶ v) : Prop :=
  ∀ ⦃w : C⦄ ⦃g : v ⟶ w⦄, C.tri f g → Bracket P y τ w

variable {P : Price C} {y : C → ℝ} {τ : ℝ} {u v w u' v' : C}

lemma Bracket.change {D : TriCat.{0}} {Q : Price D} {z : D → ℝ} {d : D}
    (s : Bracket P y τ w) (eq : ∀ b, y (P.lower b w) = z (Q.lower b d)) :
    Bracket Q z τ d := by
  simpa only [Bracket, eq] using s

lemma Bracket.of_iso (s : Bracket P y τ v) (h : IsCharge y) (i : v ≅ w) :
    Bracket P y τ w := s.change fun b => h.iso (P.lower_iso b i).some

lemma Safe.of_cone {f : u ⟶ v} {g : v ⟶ w} (s : C.tri f g) (h : IsCharge y)
    (b : Bracket P y τ w) : Safe P y τ f := by
  intro w' g' s'
  obtain ⟨i, _⟩ := s.cone_iso s'
  exact b.of_iso h i

lemma Safe.pull {f : u ⟶ v} {f' : u' ⟶ v'} (s : Safe P y τ f')
    (i : u ≅ u') (j : v ≅ v') (e : f ≫ j.hom = i.hom ≫ f') :
    Safe P y τ f := by
  intro w g b
  exact s (g := j.inv ≫ g) (b.of_iso i j (Iso.refl _) e)
