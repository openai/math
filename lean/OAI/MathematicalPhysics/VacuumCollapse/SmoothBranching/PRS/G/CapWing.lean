module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Defs

/-!
# The conformal completion of a wing of the diamond

A one-chart presentation using bent coordinates extending all the way out
in the static end; here and throughout either wing, coordinate time
increases *outward* from the horizontal slice. Cf. the quiet boxes and
bend in the proof of PRS VI.A.2.

Our construction has the quiet box built in and the exact static extension
"unbends" it, as in the incoming news geometry in this library. In
particular the fields are given *through* the whole null boundary. Rather
than compactify at spatial infinity, this chart is compact modulo its
explicit double-null end; it's separate from any open-diamond
parametrization of the physical region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

/-- Cap retaining the bent compactum. -/
structure CapWing where
  c : Cartan.Cap
  K : Set (V 4)
  v : V 4

namespace CapWing

variable (w : CapWing) (R : ℝ)

/-- Height of horizontal slice. -/
def height (x : V 3) : ℝ := if R ≤ rad x then Static.B 1 R x - Static.F 1 x else 0

def base (x : V 3) : V 4 := tx (height R x) x

def depth (p : V 4) : ℝ := p 0 - height R (sp p)

/-- Static part to add on, including the edge. Cut off at conformal infinity. -/
def wedge : Set (V 4) :=
  {p | R ≤ rad (sp p) ∧ p 0 ≤ 0 ∧ 0 ≤ depth R p ∧ 0 ≤ Static.bend 1 R p 0}

/-- Completed wing. -/
def area : Set (V 4) := w.K ∪ wedge R

/-- Physical part (filled in at the singularity). -/
def bulk : Set (V 4) := {p ∈ w.area R | 0 < w.c.Ω p}

/-- Face at infinity (including vertex). -/
def face : Set (V 4) := {p ∈ w.area R | w.c.Ω p = 0}

/-- Conformal completion with static wedge. Sole possible exception to
smooth vacuum geometry is the singularity itself. -/
structure Sound : Prop where
  radius : 20000 < R
  shape : Quiet.PastShape w.c w.K w.v
  bottom {x} : tx 0 x ∈ w.K ↔ rad x ≤ 10 * R
  last {p} : p ∈ w.area R → p ≠ w.v → p 0 < w.v 0
  bent {p} : p ∈ w.K ↔ p ∈ w.area R ∧ 0 ≤ p 0
  edge {p} : p ∈ wedge R → ∀ᶠ q in 𝓝 p,
    w.c.g q = (Quiet.edge 1 R).g q ∧ w.c.Ω q = (Quiet.edge 1 R).Ω q
  aligned : Quiet.Aligned 1 R w.c
  /-- The early part of the face is explicit all the way out. -/
  early {p} : p ∈ w.face R ∧ p 0 ≤ 0 ↔
    10 * R ≤ rad (sp p) ∧ p 0 = Static.B 1 R (sp p)
  vacuum {p} : p ∈ w.area R → p ≠ 0 → ∀ᶠ q in 𝓝 p, w.c.Vacuum ∞ q
  near : ∀ᶠ p in 𝓝 0, w.c.Ω p = 1
  closed : IsClosed (w.area R)
  depth_nonneg {p} : p ∈ w.area R → 0 ≤ depth R p
  Ω_nonneg {p} : p ∈ w.area R → 0 ≤ w.c.Ω p
  local_iff {p} : p ∈ w.area R → p ≠ w.v →
    ∀ᶠ q in 𝓝 p, q ∈ w.area R ↔ 0 ≤ depth R q ∧ 0 ≤ w.c.Ω q
  outflow {p} : p ∈ w.face R → p ≠ w.v → Quiet.Outflow w.c w.c.Ω p
  base_mem (x) : base R x ∈ w.bulk R

end CapWing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
