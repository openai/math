module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKSpace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX

/-!
# Cones and locality for CK extension
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set
open scoped Topology

/-- Local C^k up to boundary (relative to the closure of the interior).
No condition at points outside that closure. -/
def CKAt {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : E → F) (s : Set E) (x : E) : Prop :=
  ∃ u ∈ 𝓝 x, CKOn k f (s ∩ u)

variable {d : ℕ}

/-- Inward cone hypothesis for CK extension: locally near each x, there
is a strict inward cone with directions in `dirs`. The safety radius and cone
length are `r`; aperture `a`. -/
structure CKCones (s dirs : Set (X d)) (r a : ℝ) : Prop where
  rpos : 0 < r
  apos : 0 < a
  rle : r ≤ 1
  ale : a ≤ 1
  cone (x : X d) : ∃ v, ‖v‖ ≤ 1 ∧ ∀ w, dist w v ≤ a →
    w ∈ dirs ∧ ∀ y ∈ closure s, dist y x ≤ r →
      ∀ t ∈ Ioc (0 : ℝ) r, y + t • w ∈ interior s

/-- Region read by CK extension at an exterior point. -/
def ckReads (s dirs : Set (X d)) (r : ℝ) (x : X d) : Set (X d) :=
  {y | y ∈ interior s ∧ dist y x ≤ r ∧
    ∃ t ∈ Ioc (0 : ℝ) r, ∃ v ∈ dirs, y = x + t • v}

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
