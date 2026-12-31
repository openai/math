module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled

-- internal

/-!
# Test prism and emission ray parameters

As at the start of Sense.2. Used in QLine, Screen, Sense, PLine.
Centered at zero both in time (relative to printing epoch) and in
space (aligned, relative to focus).
Weights are complementary: spatial radius exponent `x`, transverse
covector exponent `j - x` on the same component. See `PrismAPI`
for ranges and test parameterization results.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

/-- Aligned angular weights from the installation. -/
def prismAlpha [Epoch] : X 2 := /-impl-/
  Wedge.αs rates

@[expose] section

variable [Epoch]

/-- Spatial prism weights; radius exponent taken positive here. -/
def prismX : X 3 := X.cons j (j • prismAlpha)

/-- Transverse covector weights. -/
def prismP : X 2 := fun i => j - prismX i.succ

def prismR : X 4 := X.cons l prismX

/-- Prism including subpower dilates. -/
def Prism (x : ℋ (X 4)) : Prop := ∀ i, K.Bd (-prismR i) (x i)

def PrismPos (x : ℋ (X 3)) : Prop := ∀ i, K.Bd (-prismX i) (x i)

/-- Test directions, allowing subpower frequency variation. -/
structure TestDir (ξ : ℋ (X 3)) : Prop where
  neg : Ev (ξ 0 < 0)
  mag : K.Mag 0 (ξ 0)
  angle : ∀ i, K.Bd (-prismP i) (ξ i.succ)

structure TestBox (z : ℋ (Ray.Phase 3)) : Prop where
  pos : PrismPos z.1
  dir : TestDir z.2

/-- Lag (probe detection epoch minus main emission epoch). -/
def probeLag : ℋ ℤ := ⌊j * Real.log K.val / (κ * Δ)⌋

variable [Cur]

/-- From test parameters to phase, fixing `ξ_v` = −1. -/
def test (a : X 5) : Ray.Phase 3 :=
  (fun i => K.val ^ (-prismX i) * a (i.castAdd 2),
   X.cons (-1) fun i => K.val ^ (-prismP i) * a (i.natAdd 3))

/-- Reading test parameters (invariant under positive frequency scaling). -/
def testInv (p : Ray.Phase 3) : X 5 :=
  Fin.append
    (fun i => K.val ^ prismX i * p.1 i)
    (fun i => K.val ^ prismP i * p.2 i.succ / (-p.2 0))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
