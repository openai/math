module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Upgrade.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialAPI

/-!
# Buffer granting, given compatible Cartan slice data
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Upgrade

set_option autoImplicit false

noncomputable section

open SmoothBranching.Cartan SmoothBranching.Quiet Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.Quiet.Buffer SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

@[expose] public section
open SmoothBranching

def base (K : Set (V 4)) : Set (V 3) := {x | tx 0 x ∈ K}

/-- Robust inward direction `-v`. -/
def Opens {n : ℕ} (K : Set (V n)) (p v : V n) : Prop :=
  ∀ᶠ z in 𝓝 ((0 : ℝ), (p, v)), 0 < z.1 → z.2.1 ∈ K →
    z.2.1 - z.1 • z.2.2 ∈ interior K

def Thick {n : ℕ} (K : Set (V n)) : Prop := ∀ p ∈ K, ∃ v, Opens K p v

structure Room (g : V 4 → Mat 4 4) (K : Set (V 4)) : Prop extends Safe g K where
  thick : Thick K
  foot : Thick (base K)

/-- Trace fields on the closed base. -/
def seed (c : Cap) := cutSp (makeVac c) 0

def Ready (k : ℕ∞ω) (c : Cap) (K : Set (V 4)) : Prop :=
  ∀ x ∈ base K, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ (k+11) (seed c) y) ∧
    (seed c x).Spacelike ∧ ExactSp (seed c) 0 x 0

/-- A constraint-satisfying germ extending the seed. -/
def Plant (k : ℕ∞ω) (c : Cap) (K : Set (V 4)) (D : V 3 → RawSp) : Prop :=
  EqOn D (seed c) (base K) ∧
  ∀ x ∈ base K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (k+11) D y ∧ ExactSp D 0 y 0

structure Harvest (k : ℕ∞ω) (c c' : Cap) (K : Set (V 4)) (D : V 3 → RawSp) : Prop
    extends Through k c c' K where
  bottom {x} : x ∈ base K → ∀ᶠ y in 𝓝 x,
    c'.Ω (tx 0 y) = (D y).I.Ω ∧
    (c'.Ω (tx 0 y) ≠ 0 → Coord.sliceData c'.physical 0 y = selector D y)
  local_eq {x} : x ∈ base K → c.Vacuum 6 (tx 0 x) → D =ᶠ[𝓝 x] seed c → Agree c c' (tx 0 x)

class RawAPI : Prop where
  extend {k : ℕ∞ω} (hk : 6 ≤ k) (hl : k ≤ ∞)
    {c : Cap} {K} (h : Fields (k+14) c K) (room : Room c.g K) :
    Ready k c K ∧ ∀ D, Plant k c K D → ∃ c', Harvest k c c' K D

end

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Upgrade
