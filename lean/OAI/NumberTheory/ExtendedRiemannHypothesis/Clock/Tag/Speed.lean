module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params

/-!
# Speed estimates needed in the tag verification

Geometric input, abstracted away from details of the angular partition. The displacement
bounds are the local version of the estimates on contributing paths in ERH manuscript
§"Speed and multiplicity". `forward n` bounds the momenta after up to `n` letter steps
starting at an anchor; `target n` bounds those that could still reach the desired endpoint
after up to `2k - n` further steps.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

/-- Regions associated to the fan of one job. -/
structure Scene (C : Type) where
  time : C → ℝ
  ends : Finset C
  /-- Closed cell used as spectral bound on linear cuts. -/
  cone : C → Set Momentum
  /-- Spectral bound on outputs of integral splits, from their walls. -/
  safe : C → Set Momentum
  /-- Spectral bound on the anchor. -/
  anchor : Set Momentum
  /-- Spectral bound on letters. -/
  letter : Set Momentum
  /-- Endpoints: where the seed packet may contribute. -/
  endpoint : Set Momentum
  /-- Remaining momenta in the horizontal strip. -/
  rest : Set Momentum

/-- Forward and target bounds for one job. -/
structure Speed (p : Params) {C : Type} (s : Scene C) where
  forward : ℕ → Set Momentum
  target : ℕ → Set Momentum
  forward_mono : Monotone forward
  target_anti : Antitone target
  anchor_forward : s.anchor ⊆ forward 0
  endpoint_target : s.endpoint ⊆ target (2 * p.k)
  /-- Letter is the left summand, matching `D_i (u * x)`. -/
  step {n : ℕ} {P Q R : Momentum}
      (hn : n < 2 * p.k) (ha : Q.SumsTo P R) (hq : Q ∈ s.letter) :
    (P ∈ forward n → R ∈ forward (n + 1)) ∧
    (R ∈ target (n + 1) → P ∈ target n)
  speed {n : ℕ} {i j : C} {P Q R : Momentum}
      (hn : n < 2 * p.k) (ha : Q.SumsTo P R) (hq : Q ∈ s.letter)
      (hp : P ∈ forward n) (hr : R ∈ target (n + 1))
      (hj : P ∈ s.cone j) (hi : R ∈ s.cone i) :
    (Q.s ≤ (↑(p.a / 4) : EReal) → s.time i - s.time j < p.a) ∧
    ((↑(4 * p.b) : EReal) ≤ Q.s → p.b ≤ s.time i - s.time j)
  gap {i j : C} {P R : Momentum}
      (hp : P ∈ s.anchor) (ht : P ∈ target 0) (hr : R ∈ s.endpoint)
      (hj : P ∈ s.cone j) (hi : R ∈ s.cone i) :
    2 * p.k * p.a ≤ s.time i - s.time j
  unique {i j : C} {P : Momentum}
      (ht : P ∈ target 0) (hi : P ∈ s.safe i) (hj : P ∈ s.cone j) : i = j
  mem_ends {i : C} {P : Momentum}
      (he : P ∈ s.endpoint) (hi : P ∈ s.cone i) : i ∈ s.ends
  not_safe {i : C} {P : Momentum}
      (hr : P ∈ s.rest) (hi : i ∈ s.ends) : P ∉ s.safe i

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
