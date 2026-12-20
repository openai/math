module
public import OAI.NumberTheory.RankCircuits.PriceGeometry.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Capacity
open ExtendedRiemannHypothesis Transcendence.Tensor

abbrev Bits (a : ℕ) := Fin a → Bool

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev table {F I C D : Type} [Field F] [Fintype I] (v : I → C → D → F) :
    C × (I → D) → F :=
  fun x => ∏ i, v i x.1 (x.2 i)

abbrev layout {S I : Type} [Fintype I] (o : S) (x : I → S) (C D : Type) :
    Layout S (C × (I → D)) :=
  (Layout.atom o C).prod (Layout.pi fun i => Layout.atom (x i) D)

/-- Saturation at a set of directions, with tag at `o`, overhead and loss ≤ ε. -/
def Pointwise {F S I : Type} [Field F] [Fintype I] {W : Finset S → ℝ}
    (p : Price W (trivAV F)) (o : S) (x : I → S) (ε : ℝ) : Prop :=
  ∀ L : ℕ, ∃ a b : ℕ, (a : ℝ) ≤ ε * Fintype.card I * b ∧ L ≤ b ∧
    ∃ v : I → Bits a → Bits b → F,
      (↑((1-ε) * Fintype.card I * b * Real.log 2) : WithBot ℝ) ≤
        p.val (layout o x (Bits a) (Bits b)) (table v)


open Filter

class Saturates : Prop where
  saturation {ε : ℝ} : 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ u : Bits n → Space n, (∀ i, ‖u i‖ = 1) ∧
      ∀ {F S : Type} [Field F] [CharZero F] {W : Finset S → ℝ}
        (p : Price W (trivAV F)) (f : Space n → S),
        (∀ x y, p.d (f x) (f y) = dist x y) →
        Pointwise p (f 0) (f ∘ u) ε
