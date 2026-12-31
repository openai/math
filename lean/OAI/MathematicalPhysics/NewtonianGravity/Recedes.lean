module

public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs

/-!
# Shape of the escaping orbits
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Filter
open scoped Topology RealInnerProductSpace

abbrev ShrinkingPair (ι : Type) := { ij : ι × ι // ij.1 ≠ ij.2 }

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- Component transverse to the unit vector `e`. -/
noncomputable def offLine (e x : V d) : V d := x - ⟪x, e⟫ • e

/-- Alignment with the line of a particular unit vector. `HasLine` amounts to
`∃ e, m.LineAt s x e`. -/
def _root_.OAI.MathematicalPhysics.NewtonianGravity.Mass.LineAt (m : Mass ι) (s : Side) (x :
    Phase ι d) (e : V d) : Prop :=
  ‖e‖ = 1 ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ t in (m.vf d).endFilter s x, ∀ i,
      let q := ((m.vf d).flow (s.time t) x).1
      ‖offLine e (q i - m.cm q)‖ ≤ δ * diameter q

/-- All centered positions are within o(diameter) of a fixed line. -/
abbrev _root_.OAI.MathematicalPhysics.NewtonianGravity.Mass.HasLine (m : Mass ι) (s : Side) (x :
    Phase ι d) : Prop :=
  ∃ e, m.LineAt s x e

/-- Station indices if the shrinking pair consists of i,j. -/
abbrev Stations (i j : ι) := {k : ι // k ≠ i ∧ k ≠ j}

/-- The first of the pair approaches a station while the stations are widely separated. -/
def CallsAt (i j k : ι) (r R : ℝ) (q : Config ι d) : Prop :=
  ‖q i - q k‖ < r ∧ ∀ l l' : Stations i j, l ≠ l' → R < ‖q l - q l'‖

omit [Fintype ι] in
lemma CallsAt.mono {i j k : ι} {r r' R R' : ℝ} {z : Config ι d}
    (h : CallsAt i j k r R z) (hr : r ≤ r') (hR : R' ≤ R) :
    CallsAt i j k r' R' z :=
  ⟨h.1.trans_le hr, fun l l' ne => hR.trans_lt (h.2 l l' ne)⟩

/-- All bodies recede (relative to center of mass) nearly as fast as the diameter;
two come together, visiting each remaining body. Also, centered positions are within
o(diameter) of a fixed line.
These are features of escape in the construction, not claims about all orbits! -/
structure Recedes (m : Mass ι) (s : Side) (ε : ℝ) (ij : ShrinkingPair ι) (x : Phase ι d) :
    Prop where
  far : ∀ᶠ t in (m.vf d).endFilter s x, ∀ i,
    let q := ((m.vf d).flow (s.time t) x).1
    diameter q ^ (1 - ε) ≤ ‖q i - m.cm q‖
  pair : Tendsto (fun t =>
    let q := ((m.vf d).flow (s.time t) x).1
    ‖q ij.1.1 - q ij.1.2‖) ((m.vf d).endFilter s x) (𝓝 0)
  line : m.HasLine s x
  visits : ∀ k : Stations ij.1.1 ij.1.2, ∀ r : ℝ, 0 < r → ∀ R,
    ∃ᶠ t in (m.vf d).endFilter s x,
      CallsAt ij.1.1 ij.1.2 k r R ((m.vf d).flow (s.time t) x).1

end OAI.MathematicalPhysics.NewtonianGravity.One
