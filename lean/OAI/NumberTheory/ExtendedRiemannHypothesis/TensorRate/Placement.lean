module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Basic

/-!
# Sites and distances

Ordinary spectral functionals; prose of §3 and transport / width estimates.
Compare TensorPrice.Labels and also Tensor.Flat.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical
variable {K S T I J : Type} [Field K]

def Rates.ρ (p : Rates K S) (x : Obj K S) : ℝ :=
  if x = 0 then 0 else 2 ^ p x

/-- Tensor with a list of leg positions, in coordinates. -/
abbrev deployed [Finite I]
    (A : I → Type) [∀ i, Finite (A i)] (t : (∀ i, A i) → K)
    (f : I → S) : Obj K S :=
  (Raw.of (Layout.pi (fun i => Layout.atom (f i) (A i))) t).obj

/-- Edges (a j,b j) meet every cut separating two vertices of f. -/
def Spans (f : I → S) (a b : J → S) : Prop :=
  ∀ c : Set S, (∀ j, a j ∈ c ↔ b j ∈ c) → ∀ i i', (f i ∈ c ↔ f i' ∈ c)

/-- Restriction content; besides the cost estimates. -/
structure Wiring (K S : Type) [Field K] : Prop where
  tree {I J : Type} [Finite I] [Fintype J]
    (f : I → S) (a b : J → S) (h : Spans f a b)
    (X : Type) [Finite X] [Nonempty X] :
    (∏ j, (Raw.edge K (a j) (b j) X).obj).Res (Raw.label K f X).obj

  pair {I : Type} [Finite I] (f : I → S) (i j : I)
    (X : Type) [Finite X] [Nonempty X] :
    (Raw.label K f X).obj.Res (Raw.edge K (f i) (f j) X).obj

  join (a b c : S) (X : Type) [Finite X] [Nonempty X] :
    ((Raw.edge K a b X).obj * (Raw.edge K b c X).obj).Res
      (Raw.edge K a c X).obj

  moveIndex {X Y : Type} [Finite X] [Finite Y]
    (L : Layout S X) (t : X × Y → K) (a b : S) :
    let x s := (Raw.of (L.prod (Layout.atom s Y)) t).obj
    (x a * (Raw.edge K a b Y).obj).Res (x b)

/-- Cost laws. -/
structure PlacementRules (p : Rates K S) : Prop where
  d_self (a) : p.d a a = 0
  d_comm (a b) : p.d a b = p.d b a
  d_nonneg (a b) : 0 ≤ p.d a b
  triangle (a b c) : p.d a c ≤ p.d a b + p.d b c
  width_mono {I J : Type} [Finite I] [Finite J] (f : I → S) (g : J → S)
    (h : Set.range f ⊆ Set.range g) : p.width f ≤ p.width g
  label {I : Type} [Finite I] (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    p (Raw.label K f X).obj = p.width f * bits X
  wire (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p (Raw.edge K a b X).obj = p.d a b * bits X

  width_pair (a b : S) : p.width (cond · a b) = p.d a b
  width_ge {I : Type} [Finite I] (f : I → S) (i j : I) :
    p.d (f i) (f j) ≤ p.width f
  width_le {I J : Type} [Finite I] [Fintype J]
    (f : I → S) (a b : J → S) (h : Spans f a b) :
    p.width f ≤ ∑ j, p.d (a j) (b j)

  move {I : Type} [Fintype I] (A : I → Type) [∀ i, Finite (A i)]
    (t : (∀ i, A i) → K) (f g : I → S) :
    |p (deployed A t f) - p (deployed A t g)| ≤
      ∑ i, p.d (f i) (g i) * bits (A i)

  sum {I J X : Type} [Finite I] [Nonempty I] [Fintype J] [Finite X]
    (f : I → S) (L : Layout S X) (supp : L.supp ⊆ Set.range f) (t : J → X → K)
    (h : ∑ j, t j ≠ 0) :
    ∃ j, t j ≠ 0 ∧
      p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width f * bits J

  direct {I J X : Type} [Finite I] [Nonempty I] [Fintype J] [Finite X]
    (f : I → S) (L : Layout S X) (supp : L.supp ⊆ Set.range f)
    (t : J → X → K) (read : ∀ i, Reads L t (f i)) :
    SoftEq (p.width f) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj)

class Placements : Prop where
  finite {K S : Type} [Field K] [Finite S] (p : Obj K S → ℝ) :
    Scaled p ↔ IsRates p
  wiring (K S : Type) [Field K] : Wiring K S
  collapsed {K S : Type} [Field K] [Subsingleton S] (p : Obj K S → ℝ) :
    Scaled p ↔ ∀ x, p x = 0
  rules {K S : Type} [Field K] (p : Rates K S) : PlacementRules p
  separate {K S : Type} [Field K] (p : Rates K S) :
    ∃ (T : Type) (_ : MetricSpace T) (f : S → T) (q : Rates K T),
      q.d = dist ∧ Function.Surjective f ∧
      (∀ a b, p.d a b = dist (f a) (f b)) ∧
      (∀ x, q (Obj.map f x) = p x)

/-- Gluing the object descriptions of prices. Compatible values
on all finite subsets are one well-defined price on placed tensors.
Auxiliary, before any cost axioms. -/
def GlueValues : Prop :=
  ∀ {K S : Type} [Field K] (p : (s : Finset S) → Obj K s → ℝ),
    (∀ (s t : Finset S) (h : s ⊆ t) x, p t (Obj.map (Set.inclusion h) x) = p s x) ↔
      (∃! q : Obj K S → ℝ, ∀ (s : Finset S) x, q (Obj.map (Subtype.val : s → S) x) = p s x)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
