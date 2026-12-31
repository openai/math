module

public import Mathlib.Basic.Real.Sign
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineWaveDefs

/-!
# Incidence tests (EPath, EHits.2)

Entry and peel encode possible geometry on the way *to* or *from*
a bend. We only include the short-duration events (here o(log K)).
For the interaction test, both are needed only at clear interior points.

These definitions are solely for the interior cylinder.
The threshold parameter `d` refers to the **remaining duration**,
in units b·log K: lower bound for Entry, upper for Peel. In particular
we use different thresholds for the entry and peel tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Scan
open Fourth.WTest

variable [Epoch]

/-- Within distance r of a bend with remaining duration ≤ d·b·log K. -/
def NearBend (d : ℝ) (r : ℋ ℝ) (x : ℋ (X 4)) : Prop :=
  Ev (∃ w ∈ bends, w.remaining ≤ d * b * Real.log K.val ∧ dist x w.pt ≤ r)

def NearAny (r : ℋ ℝ) (x : ℋ (X 4)) : Prop :=
  Ev (∃ w ∈ bends, dist x w.pt ≤ r)

/-- PFree from x to a pose at a bend (fan included). -/
def EntryRay (d : ℝ) (x : ℋ Node) : Prop :=
  ∃ (w : ℋ Bend) (y : ℋ Node),
    Ev (d * b * Real.log K.val ≤ w.remaining) ∧
    PTurn (Region.scene .interior) w y y ∧
    PFree (Region.scene .interior) x y ∧
    K.Mag 0 (Real.exp (y.t - x.t))

/-- PFree to x from a pose at a bend (fan included). -/
def PeelRay (d : ℝ) (x : ℋ Node) : Prop :=
  ∃ (w : ℋ Bend) (y : ℋ Node),
    Ev (w.remaining ≤ d * b * Real.log K.val) ∧
    PTurn (Region.scene .interior) w y y ∧
    PFree (Region.scene .interior) y x ∧
    K.Mag 0 (Real.exp (x.t - y.t))

def testPose [Cur] (x : X 4) (φ : X 4 → ℝ) : Node :=
  let k := grad φ x
  let g : Mat 4 := ER.unpack (gStar x)
  Node.mk x (Real.sign (g.inv.mv k 0) • X.tail k)

def EntryWave (d : ℝ) (x : ℋ (X 4)) (φ : ℋ (X 4 → ℝ)) : Prop :=
  WKB x (fun y => ER.unpack (gStar y)) φ ∧ EntryRay d (testPose x φ)

def PeelWave (d : ℝ) (x : ℋ (X 4)) (φ : ℋ (X 4 → ℝ)) : Prop :=
  WKB x (fun y => ER.unpack (gStar y)) φ ∧ PeelRay d (testPose x φ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
