module

public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.KeplerDefs

/-!
# States on the way out — statement

A sufficient condition for normal motion, with one isolated elliptic binary and all other
sites receding. This is the bootstrap at the end of Paper I §2.6, also used in the "miss"
argument later in the paper. Use after scaling, rotation and time reversal as needed.

Constants depend on fixed masses and a nondegeneracy threshold `c>0` for the binary.
The free site separations must be at least `h(L+t)` for future time `t`, with
`L h³` sufficiently large. Thus we allow near misses costing a factor `h ≪ 1`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {ι : Type} {d : ℕ}

/-- Sites for the binary (i,j): its center and each single outside the binary. -/
def BinarySite [DecidableEq ι] (i j : ι) (a : Finset ι) : Prop :=
  a = {i, j} ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ a = {k}

def pairSpin (i j : ι) (z : Phase ι d) : Biv d :=
  wedge (z.1 j - z.1 i) (z.2 j - z.2 i)

namespace Mass

variable (m : Mass ι) (i j : ι)

/-- Energy per reduced mass. -/
def pairEnergy (z : Phase ι d) : ℝ :=
  Kepler.energy (m i + m j) (z.1 j - z.1 i) (z.2 j - z.2 i)

def pairEcc (z : Phase ι d) : V d :=
  Kepler.ecc (m i + m j) (z.1 j - z.1 i) (z.2 j - z.2 i)

def free (a : Finset ι) (z : Phase ι d) (t : ℝ) : V d :=
  m.center a z.1 + t • m.center a z.2

variable [DecidableEq ι]

structure Outgoing (c h L : ℝ) (z : Phase ι d) : Prop where
  mem : z ∈ ordinary
  energy : m.pairEnergy i j z ≤ -c
  spin : c ≤ ‖pairSpin i j z‖
  sep : ∀ t, 0 ≤ t → ∀ a b, BinarySite i j a → BinarySite i j b → a ≠ b →
    h * (L + t) ≤ ‖m.free a z t - m.free b z t‖

structure OutgoingBounds (h L C : ℝ) (z : Phase ι d) (t : ℝ) (x : Phase ι d) : Prop where
  sep : ∀ a b, BinarySite i j a → BinarySite i j b → a ≠ b →
    h / 2 * (L + t) ≤ ‖m.center a x.1 - m.center b x.1‖
  vel : ∀ a, BinarySite i j a → ‖m.center a x.2 - m.center a z.2‖ ≤ C / (L * h ^ 2)
  pos : ∀ a, BinarySite i j a → ‖m.center a x.1 - m.free a z t‖ ≤ t * (C / (L * h ^ 2))
  pairVel : ‖x.2 j - x.2 i‖ ≤ C
  pairPos : ‖x.1 j - x.1 i‖ ≤ C
  pairPos_lower : C⁻¹ ≤ ‖x.1 j - x.1 i‖
  energy : |m.pairEnergy i j x - m.pairEnergy i j z| ≤ C / (L * h ^ 2)
  spin : ‖pairSpin i j x - pairSpin i j z‖ ≤ C / (L * h ^ 2)
  ecc : ‖m.pairEcc i j x - m.pairEcc i j z‖ ≤ C / (L * h ^ 2)

end Mass

def OutgoingCriterion : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) {m : Mass ι} {i j : ι} {c : ℝ},
    m.Pos → i ≠ j → 0 < c → ∃ C : ℝ, 0 < C ∧
      ∀ {h L : ℝ} {z : Phase ι d}, 0 < h → h ≤ 1 → C ≤ L * h ^ 3 →
        m.Outgoing i j c h L z →
          m.Normal .future z ∧
            ∀ t, 0 ≤ t → m.OutgoingBounds i j h L C z t ((m.vf d).flow t z)

end OAI.MathematicalPhysics.NewtonianGravity
