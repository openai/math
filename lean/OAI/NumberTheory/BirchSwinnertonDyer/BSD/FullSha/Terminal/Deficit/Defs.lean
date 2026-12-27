module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Events
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral

/-!
# Terminal deficit

Fix a rational level `y` of the spectator signal. The payoff of a cut
includes a penalty for its distance from the gated target at each event.
For eligible cuts `a ≤ b` in a neutral bundle, take the supremum
of this payoff over rational cuts between their cylinders. The deficit
measures how far this supremum falls below the bound set by the sizes
of `y`, `a` and `b`.

`Deficit.Laws` collects the nonnegativity and submodularity properties
proved in `API.lean`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Deficit

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory SharedCat P2 P2.H

variable {A : Arith} {ι : Type} {X M : A.C}

section

/-- Eligible endpoint. -/
def Eligible (U : ι → Gate X M) (x : Cut X) : Prop :=
  Clear x ∧ ∀ i, (U i).Preserves x

abbrev Slab (U : ι → Gate X M) (x y : Cut X) : Prop :=
  Eligible U x ∧ Eligible U y ∧ x ≤ y

variable [Neutral X] {U : ι → Gate X M} {x y : Cut X}

theorem eligible_bot : Eligible U ⊥ :=
  ⟨clear_bot _, fun _ => Gate.preserves_bot _⟩

theorem eligible_top : Eligible U ⊤ :=
  ⟨clear_top _, fun _ => Gate.preserves_top _⟩

theorem Eligible.inf (hx : Eligible U x) (hy : Eligible U y) : Eligible U (x ⊓ y) :=
  ⟨hx.1.inf hy.1, fun i => (hx.2 i).inf (hy.2 i)⟩

theorem Eligible.sup (hx : Eligible U x) (hy : Eligible U y) : Eligible U (x ⊔ y) :=
  ⟨hx.1.sup hy.1, fun i => (hx.2 i).sup (hy.2 i)⟩

theorem Eligible.push (hx : Eligible U x) {X' : A.C} [Neutral X'] {f : X ⟶ X'}
    {U' : ι → Gate X' M} (hf : ∀ i, Gate.Hom f (U i) (U' i)) :
    Eligible U' (pushCut f x) :=
  ⟨hx.1.push f, fun i => (hx.2 i).push (hf i)⟩

end

variable [Fintype ι] (e : Events A ι)

section
variable (U : ι → Gate X M) (y : Cut M)

/-- Payoff on rational z. Symmetric distance form. -/
def payoff (z : Cut (X ⊗ M)) : ℝ :=
  cutDeg z + e.θ * size y * mass X -
    (∑ i, dist ((e.depth i).spec z) ((e.depth i).spec ((U i).target y))) / 2

/-- Difference payoff relative to a mask. -/
def against (J : Cut (X ⊗ M)) (x : Cut X) : ℝ :=
  payoff e U y (x ⊗ₖ ⊤) - payoff e U y (x ⊗ₖ ⊤ ⊓ J)

/-- Deficit of one witness on interval [a,b]. -/
def charge (a b : Cut X) (z : Cut (X ⊗ M)) : ℝ :=
  e.θ * (size y * size b - (1 - size y) * size a) - payoff e U y z

/-- Optimal deficit. -/
def δ (a b : Cut X) : ℝ :=
  sInf {c | ∃ z, Rational z ∧ a ⊗ₖ ⊤ ≤ z ∧ z ≤ b ⊗ₖ ⊤ ∧ charge e U y a b z = c}

end

/-- Properties of the deficit, for a fixed rational test y in a
rank-one neutral spectator M. -/
structure Laws (y : Cut M) : Prop where
  payoff_top {X : A.C} [Bundle X] (U : ι → Gate X M) :
    payoff e U y ⊤ = deg X + e.θ * (2 * size y - 1) * mass X
  payoff_bot {X : A.C} [Bundle X] (U : ι → Gate X M) :
    payoff e U y ⊥ = 0

  nonneg {X : A.C} [Neutral X] {U : ι → Gate X M} {a b} :
    Slab U a b → 0 ≤ δ e U y a b
  self {X : A.C} [Neutral X] {U : ι → Gate X M} {a} :
    Eligible U a → δ e U y a a = 0
  submod {X : A.C} [Neutral X] {U : ι → Gate X M} {a b a' b'} :
    Slab U a b → Slab U a' b' →
    δ e U y (a ⊓ a') (b ⊓ b') + δ e U y (a ⊔ a') (b ⊔ b') ≤
      δ e U y a b + δ e U y a' b'
  lip {X : A.C} [Neutral X] {U : ι → Gate X M} {a b a' b'} :
    Slab U a b → Slab U a' b' →
    δ e U y a b - δ e U y a' b' ≤ e.θ * (dist a a' + dist b b')
  lower {X : A.C} [Neutral X] {U : ι → Gate X M} {π} {σ} :
    e.Comm U π σ y →
    ∀ {a b}, Slab U a b → π.Preserves a → π.Preserves b →
      (e.θ/4 * dist y (pushCut σ.hom y) + cutDeg y) * (size b - size a) ≤ δ e U y a b

  push {X X' : A.C} [Neutral X] [Neutral X'] {U : ι → Gate X M} {U' : ι → Gate X' M}
      (f : X ⟶ X') [Mono f] (hf : ∀ i, Gate.Hom f (U i) (U' i)) {a b} (h : Slab U a b) :
    δ e U' y (pushCut f a) (pushCut f b) = δ e U y a b

  transfer {X X' X₀ : A.C} [Neutral X] [Bundle X']
      {U : ι → Gate X M} {U' : ι → Gate X' M} (U₀ : ι → Gate X₀ M)
      (f : X ⟶ X₀) (j : X' ⟶ X₀) [Mono j] (d : Depth A)
      (hf : ∀ i, Gate.Hom f (U i) (U₀ i)) (hj : ∀ i, Gate.Hom j (U' i) (U₀ i))
      {a b} (h : Slab U a b)
      {a' b' : Cut X'} (ha' : Rational a') (hb' : Rational b') (h' : a' ≤ b')
      (onto : pushCut f b = pushCut j b')
      (into : pushCut f a ≤ pushCut j a')
      (land : (sat b).push f ≤ (d.down X').push j)
      {J : Cut (X' ⊗ M)} (hJ : Rational J) {p : ℝ}
      (ia : size (a' ⊗ₖ ⊤ ⊓ J) = p * size a')
      (ib : size (b' ⊗ₖ ⊤ ⊓ J) = p * size b') :
    δ e U y a b ≤ e.θ * (1-size y) * (size b-size a) +
      against e U' y J b' - against e U' y J a' - d.cost * (1-p) * (size b'-size a')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Deficit
