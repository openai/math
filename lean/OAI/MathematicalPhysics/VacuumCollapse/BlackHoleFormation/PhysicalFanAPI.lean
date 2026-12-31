module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic

/-!
# Fan conclusions (contract)

For positive gap in the terminology of the paper (before contact),
`Full` holds: the cap can signal every generator of auxiliary scri,
giving a finite last cut.

* If minimizing rays are unique everywhere (`Single`) then there is no
  rim.
* If at some angle the active slopes have a scalar projection gap
  (`Gap`), we produce a fan in the rim. Its sections on late Cauchy
  slices have area growing without bound, in any physical realization with
  the indicated properties.

See Fan.provider for the proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

section
namespace Optics.Cyl

/-!
## Cylinder analogue of the event horizon

Definitions used to interface with the physical solution. They concern
only a stage cylinder (times `[0,∞)`); `S` below will be its cap.
-/

open Set Filter
open scoped Topology

open Kerr

variable (c : Cyl)

/-- Retained open region at strictly positive times. -/
def ok (S : Set (V 4)) : Set (V 4) :=
  {z | 0 < z 0 ∧ x z ∈ Ioo 0 c.w} \ c.future S

/-- Can signal the retained part of the null boundary. -/
def vis (S : Set (V 4)) : Set (V 4) :=
  {z | ∃ Q, x Q = 0 ∧ Q ∉ c.future S ∧ c.Causal z Q}

/-- Visibility boundary, at strictly positive times. -/
def rim (S : Set (V 4)) : Set (V 4) :=
  (c.ok S ∩ closure (c.vis S)) \ c.vis S

end Optics.Cyl
end

namespace Physical.Fan

open Set Filter
open scoped Topology

open Kerr Optics Area

structure Base (c : Cyl) (f : V 3 → ℝ) : Prop where
  good : ∃ M, c.Good 6 M
  times : c.times = Ici 0
  edge : c.Edge 6 f
  full : c.Full (c.cap f)

/-- Rim points approaching scri escape compact sets in the development. -/
def Escape (c : Cyl) (S : Set (V 4)) {N : Mfd 4} (e : V 4 → N) : Prop :=
  ∀ Q ∈ c.dom, x Q = 0 → ∀ K : Set N, IsCompact K →
    ∀ᶠ z in 𝓝 Q, z ∈ c.rim S → e z ∉ K

class API : Prop where
  empty {c f} : Base c f → c.Single (c.cap f) → c.rim (c.cap f) = ∅
  made {c f} : Base c f → c.Gap (c.cap f) → (c.rim (c.cap f)).Nonempty
  large {c f} {N : Mfd 4} {g : Lor N} {EH e} {R : ℝ} :
    Base c f → c.Gap (c.cap f) → 0 < R →
    ((unitPhysical c.g).scale (R ^ 2)).IsoEmb g 40 (c.ok (c.cap f)) univ e →
    MapsTo e (c.rim (c.cap f)) EH →
    Escape c (c.cap f) e → g.GoodOn univ → MiddleLower g univ EH

end Physical.Fan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
