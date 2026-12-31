module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Principal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Damp

/-!
# High-frequency multiplier and tests

For the positive-commutator variant of [V] C2.
At the symbol level a coat dresses the linearized equation with
a multiplier on the right and an energy test on the left. We want
the resulting form to be coercive at high frequency, via:

* skew principal part,
* Weyl subprincipal positive definite (Hermitian part).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix.Norms.Elementwise

def phase : Set Loc := {z | z.1 ≠ 0 ∧ z.2 ≠ 0}

lemma isOpen_phase : IsOpen phase :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)

structure Conic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (css : Bool) (k : ℕ) (m : ℝ) (p : Loc → E) : Prop where
  smooth : COn ⊤ p phase
  per (ξ) : DSS.Per k (fun x => p (x, ξ))
  stat : css = true → ∀ t : ℝ, 0 < t → ∀ x ξ, p (t • x, ξ) = p (x, ξ)
  homo (z) : z ∈ phase → ∀ t : ℝ, 0 < t → p (z.1, t • z.2) = t ^ m • p z

def ParamLip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type} [MetricSpace Y] (p : Y → Loc → E) : Prop :=
  ∀ y z, z ∈ phase → ∀ w : List (Fin 4 ⊕ Fin 4), ∃ δ C : ℝ,
    0 < δ ∧ ∀ s t x, dist s y < δ → dist t y < δ → dist x z < δ →
      ‖pds w (p s) x - pds w (p t) x‖ ≤ C * dist s t

/-- Homogeneous symbols. Multiplier of order `-1` (left symbol `i a + lift`, with
`a = x₀/r • b` vanishing at launch); test at each level `s` (scalar symbol `S s`,
order `2s`). -/
abbrev Coat := (Loc → ℝ) × (Loc → Staff) × (ℝ → Loc → ℝ)

namespace Coat

abbrev b (p : Coat) := p.1
abbrev lift (p : Coat) := p.2.1
abbrev S (p : Coat) := p.2.2

def a (p : Coat) (z : Loc) : ℝ := z.1 0 / len z.1 * p.b z

def msheet (p : Coat) (z : Loc) : Sheet :=
  scalar (fun y => Complex.I * p.a y) z + Sheet.sub (p.lift z)

/-- Subprincipal coefficient of the high test form. -/
def target (p : Coat) (bg g : Met) (s : ℝ) (z : Loc) : Staff :=
  let m := Sheet.hash (linSheet bg g z) (p.msheet z)
  (Sheet.test z.1 (scalar (fun y => p.S s y) z) m).q

/-- Linear and affine requirements. -/
structure Style (css : Bool) (k : ℕ) (I : Set ℝ) (p : Coat) : Prop where
  b_reg : Conic css k (-1) p.b
  lift_reg : Conic css k (-2) p.lift
  S_reg (s) : s ∈ I → Conic css k (2 * s) (p.S s)
  S_zero : ∀ z ∈ phase, p.S 0 z = 1
  b_odd : ∀ z ∈ phase, p.b (z.1, -z.2) = -p.b z
  S_even (s) : s ∈ I → ∀ z ∈ phase, p.S s (z.1, -z.2) = p.S s z
  flip : ∀ z ∈ phase, ∀ i j, p.lift (z.1, -z.2) i j = star (p.lift z i j)
  sym : ∀ z ∈ phase, Commutes (p.lift z)

/-- Successful coat for given metric `g`, background `bg`, solver levels `I`.
`css` if requiring continuous self-similarity. -/
structure Good (css : Bool) (k : ℕ) (I : Set ℝ) (bg g : Met) (p : Coat) : Prop
    extends Style css k I p where
  pos (s) : s ∈ I → ∀ z ∈ phase, 0 < p.S s z
  nonzero : ∀ z ∈ phase, (g z.1).inv.bil z.2 z.2 = 0 → p.b z ≠ 0
  positive (s) : s ∈ I → ∀ z ∈ phase, ∀ v : IX → ℂ, v ≠ 0 →
    0 < (dotProduct (star v) ((p.target bg g s z).mulVec v)).re

/-- Locally Lipschitz dependence on parameters. -/
structure Continuous {Y : Type} [MetricSpace Y] (I : Set ℝ) (p : Y → Coat) : Prop where
  b : ParamLip fun y => (p y).b
  lift : ParamLip fun y => (p y).lift
  S (s) : s ∈ I → ParamLip fun y => (p y).S s

end Coat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
