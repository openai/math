module

public import OAI.NumberTheory.Langlands.AG.Equiv

/-! # Pointwise reduction to perfect tests -/

public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.PerfectLocal
open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {X Y : Space k} [ZariskiSep Y] {A : CommAlgCat.{0} k} {y y' : Y A}

/-- For proving a pointwise equality, lift the source point locally to
a perfect test ring. -/
lemma equal [PerfectLocal p X] (x : X A)
    (h : ∀ (B C : CommAlgCat.{0} k) [PerfectRing C p] (φ : A ⟶ B) (ψ : C ⟶ B)
      (c : X C), X.map φ x = X.map ψ c → Y.map φ y = Y.map φ y') :
    y = y' :=
  ZariskiSep.eq_of_locEq (((zarEquiv (p := p)).surj x).mono
    (fun φ hc => h _ _ φ _ hc.choose hc.choose_spec.symm))


/-- Prove a pointwise equation by giving its two sides on variables
and proving they are natural and coincide over perfect rings. -/
lemma check [PerfectLocal p X] (x : X A)
    (f g : ∀ {B : CommAlgCat.{0} k}, X B → Y B)
    (nf : ∀ {B C} (φ : B ⟶ C) z, Y.map φ (f z) = f (X.map φ z))
    (ng : ∀ {B C} (φ : B ⟶ C) z, Y.map φ (g z) = g (X.map φ z))
    (h : ∀ (C : CommAlgCat.{0} k) [PerfectRing C p] (c : X C), f c = g c) :
    f x = g x := by
  apply equal p x
  intro _ C _ φ ψ c e
  rw [nf,ng,e,← nf,← ng,h C c]

end OAI.NumberTheory.Langlands.AG.PerfectLocal
