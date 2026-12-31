module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box.SectionBox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Short

/-!
# Quantitative resections

Hypotheses on an optical box, and the transfer from a seam to a section
in that box (optical coordinate 0 held fixed).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam

set_option autoImplicit false

open Fourth

/-- A host box over the short slab. The limited second derivative assumption
reflects that one might lose on a second normal derivative: along with
bounds on the Jacobian and its inverse matrix, we assume only a tangential
derivative bound on the Jacobian. -/
structure Section (R : Scale) (b : ℋ Slab) (B : ℋ Box) : Prop extends Short R b where
  valid : Ev (B.Valid)
  convex : Ev (Convex ℝ B.dom)
  depth : Ev (∀ x ∈ B.dom, B.depth x = 1)
  generator : Ev (∀ x ∈ B.dom, B.D x = axis (X 4) 1)
  time : Ev (∃ t, ∀ x ∈ B.dom, B.y x 0 = t + x 1)
  cover : Ev (b.zone ⊆ B.patch)
  metric : Ev (∀ p ∈ b.zone, ER.tensor B.g p = b.g p)
  jac {x : ℋ (X 4)} : Ev (x ∈ B.dom) → R.Bd 0 (B.J x)
  inv {x : ℋ (X 4)} : Ev (x ∈ B.dom) → R.Bd 0 (B.J x).inv
  djac {x : ℋ (X 4)} : Ev (x ∈ B.dom) →
    ∀ i : Fin 3, R.Bd 0 (pd i.succ B.J x)

/-- Phase point on a short slab slice, normalized. -/
structure Input (K : Scale) (b : ℋ Slab) (z : ℋ (Ray.Phase 3)) : Prop where
  near : Near b z.1
  mag : K.Mag 0 z.2

/-- Optical coordinate point over the core of the slab. -/
structure Optical (b : ℋ Slab) (B : ℋ Box) (x : ℋ (X 4)) : Prop where
  dom : Ev (x ∈ B.dom)
  core : Core b (B.y x)

/-- Tangential phase point at a section, on future branch away from glancing. -/
structure Output (K : Scale) (b : ℋ Slab) (B : ℋ Box)
    (x : ℋ (X 4)) (ξ : ℋ (X 3)) : Prop extends Optical b B x where
  bd : K.Bd 0 ξ
  neg : Ev (ξ 0 < 0)
  lo : K.Lo 0 (ξ 0)

/-- A transverse canonical transfer (ray from seam phase point through section phase point). -/
structure Landing (K : Scale) (b : ℋ Slab) (B : ℋ Box) (s : ℋ ℝ)
    (z : ℋ (Ray.Phase 3)) (x : ℋ (X 4)) (ξ : ℋ (X 3)) : Prop where
  time : Ev (s ∈ b.I)
  input : Input K b z
  output : Output K b B x ξ
  lands : Ev (B.Lands b.g s z x ξ)

/-- Time away from both ends. -/
def Room (K : Scale) (b : ℋ Slab) (t : ℋ ℝ) : Prop :=
  ∃ r : ℋ ℝ, K.Lo 0 r ∧ Ev (0 < r ∧ Set.Icc (t-r) (t+r) ⊆ b.I)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam
