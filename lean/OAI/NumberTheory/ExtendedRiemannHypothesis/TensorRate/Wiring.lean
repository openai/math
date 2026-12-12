module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Placement

/-!
# Explicit wiring

Spell out the restrictions via equating labels, not just existence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S I J X : Type} [Field K]

/-- Restriction with specified tensor of matrix entries. -/
def Wiring.Couples (x y : Raw K S) (k : x.X × y.X → K) : Prop :=
  (x.lay.prod y.lay).Pure k ∧ ∀ o, y.val o = ∑ᶠ i, x.val i * k (i,o)

/-- In a component meeting f. -/
def Wiring.Linked (f : I → S) (a b : J → S) (s : S) : Prop :=
  ∀ c : Set S, (∀ i, f i ∈ c) → (∀ j, a j ∈ c ↔ b j ∈ c) → s ∈ c

/-- Equate incident labels. For disconnected graphs set unused
components to a fixed symbol. -/
def Wiring.Vertex (f : I → S) (a b : J → S) (d : X)
    (p : (J → X × X) × (I → X)) (s : S) : Prop :=
  ∃ x : X, (¬ Wiring.Linked f a b s → x = d) ∧
    (∀ i, f i = s → p.2 i = x) ∧
    (∀ j, a j = s → (p.1 j).1 = x) ∧
    (∀ j, b j = s → (p.1 j).2 = x)

class ExplicitWiring : Prop where
  tree {K S I J X : Type} [Field K] [Finite I] [Fintype J] [Finite X]
    (f : I → S) (a b : J → S) (h : Spans f a b) (d : X) :
    Wiring.Couples (Raw.pi (fun j => Raw.edge K (a j) (b j) X))
      (Raw.label K f X)
      (fun p => if ∀ s, Wiring.Vertex f a b d p s then 1 else 0)
  contract {K S X Y : Type} [Field K] [Finite X] [Finite Y]
    (L : Layout S X) (t : X × Y → K) (a b : S) :
    let x s := Raw.of (L.prod (Layout.atom s Y)) t
    Wiring.Couples ((x a).prod (Raw.edge K a b Y)) (x b)
      (fun p =>
        let i : X × Y := p.1.1
        let w : Y × Y := p.1.2
        let o : X × Y := p.2
        if (i.1, i.2, w.2) = (o.1, w.1, o.2) then 1 else 0)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
