module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest

/-!
# The region preceding the late Kerr evolution

Here `T` is an upper cylinder time cut (near zero, e.g. +0.02), and `A` is
a sufficiently large number. The shift of origin used at spatial infinity is
`D = 4 A`. The natural zoom scale in the future wing is `D−t`, in the past
wing `v−D` (`v` = advanced time).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open Set Filter AP Kerr
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
sb_fix_matrix

def advanced (z : V 4) : ℝ := z 0 + vShift (x z)
def cTime (z : V 4) : ℝ := z 0 - vShift (x z)

/-- Overall region in cylinder chart from just after the pulses to time cut. -/
def zone (T : ℝ) : Set (V 4) :=
  {z | z 0 < T ∧ x z ∈ Ioo 0 0.62 ∧ 0.02 < advanced z}

/-- A past wing region, expressed in advanced chart. -/
def pastZone (A T : ℝ) : Set (V 4) :=
  {z | 5.2 * A < z 0 ∧ 0 < x z ∧ (z 0 - 4 * A) * x z < 1.005 ∧ cTime z < T}

def back (a : V 3) (g : V 4 → Mat 4 4) :=
  Coord.pullback (radInv a) g

/-- Estimates on both far regions (which overlap). -/
structure Far (k : ℕ) (A T : ℝ) (a : V 3) (g : V 4 → Mat 4 4) : Prop where
  vacuum : VacuumOn (k + 2) (zone T) g
  future : SkyClose k (4 * A) T g
  affine (z) : z ∈ pastZone A T → ∀ U, bil (back a g z) (depthVec z) U = -U 0
  past (z) : z ∈ pastZone A T → ∀ c : ℝ, z 0 - 4 * A ∈ Ioo (0.99 * c) (1.01 * c) →
    skyErr k (-1) c (back a g) z ≤ c ^ (-0.125 : ℝ)

/-- Agreement with incoming AP solution. We retain a *smooth AP germ*
all along past scri in the past wing (`v > 5.2 A`). -/
structure Matches (A T : ℝ) (a : V 3) (g : V 4 → Mat 4 4) (c : Chest) : Prop where
  compact (z) : z 0 ∈ Ioo 0.02 (5.5 * A) → x z ∈ Ioo 0 0.62 → cTime z < T →
    back a g z = cg 1 c.u z
  germ : ∃ u : Pt → State,
    IsEquiv u ∧
    (∀ v q, 5.2 * A < v → q ≠ 0 → ∃ b, u ((v, 0), q) = Scri.emit 1 Scri.level c.S (v, q) b) ∧
    ∀ z : V 4, 5.2 * A < z 0 → x z = 0 → ∀ᶠ z' in 𝓝 z,
      (0 ≤ x z' → ∀ q, q ≠ 0 →
        ContDiffAt ℝ ∞ u ((z' 0, x z'), q) ∧
        FullAt 1 1 u ((z' 0, x z'), q)) ∧
      (0 < x z' → back a g z' = cg 1 u z')

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
