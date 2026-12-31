module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Box.SolveBox

/-!
# Goursat data in AP

The inputs extend off the incoming faces as ordinary functions,
to avoid special conventions for derivatives and convergence there.
The axis and scri equations below depend only on the restrictions:
at w=0 the Y and Z appearing in B have no w component, and at
v=constant the Z appearing in A has no v component.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Intrinsic constraints in AP on w=0. We require also that the
null generator is a positive multiple of the v coordinate vector. -/
structure ScriAt (e : ℝ) (l : Pt → ℝ) (s : Pt → State) (p : Pt) : Prop where
  good : (s p).Good p.w (l p)
  curv : ∀ i j, i ≠ 3 → j ≠ 3 → F e l s p i j = 0
  b : ∀ j, j < 4 → B e l s p j = 0
  gauge : (s p).z p.w 0 = 0

/-- Intrinsic transport system in AP on an incoming v-face.
(For curv index y this includes the w-independence of the lapse.) -/
structure AxisAt (e : ℝ) (l : Pt → ℝ) (s : Pt → State) (p : Pt) : Prop where
  good : (s p).Good p.w (l p)
  curv : ∀ j, F e l s p 3 j = 0
  a : ∀ j, j < 4 → A e s p j = 0

structure Problem where
  e : ℝ
  l : Pt → ℝ
  /-- ψ₄ on the axis v=lo -/
  left : Pt → ℂ
  bot : Pt → State

namespace Problem

/-- Field equations and data agreements at a point in B.set. -/
structure SolvesAt (P : Problem) (B : Box) (s : Pt → State) (p : Pt) : Prop where
  full : FullAt P.e P.l s p
  left : p.v = B.lo → (s p).ψ 4 = P.left p
  bot : p.w = B.bot p.v → s p = P.bot p

/-- Field equations and data agreements on B.set. Also regularity
in spacetime (joint parameter regularity stated separately). -/
structure Solves (P : Problem) (k : ℕ∞ω) (B : Box) (s : Pt → State) : Prop where
  equiv : IsEquiv s
  cd : ∀ p ∈ B.set, ContDiffAt ℝ k s p
  onSet : ∀ p ∈ B.set, P.SolvesAt B s p

/-- Incoming corner compatibility by the existence of a *germ*
of solution matching both data. Its size is immaterial. -/
def Corner (P : Problem) (k : ℕ∞ω) (B : Box) : Prop :=
  ∃ s : Pt → State, ∀ x ∈ B.corner, ∀ᶠ p in 𝓝 x, ContDiffAt ℝ k s p ∧
    (p ∈ B.quadrant → P.SolvesAt B s p)

/-- Admissibility. Combine with separate regularity hypotheses.

Mode 1: B.bot=0, the lower boundary is past scri. Then prescribe
its intrinsic data satisfying ScriAt, plus corner compatibility.

Mode 2: B.bot≠0 and its graph is spacelike. For this case we
require a full solution germ of some fixed width δ at that
boundary, matching even P.left in the overlap with the axis.
-/
structure Works (P : Problem) (k : ℕ∞ω) (B : Box) (δ : ℝ) : Prop where
  inv : IsInv P.l
  lapse : ∀ p ∈ B.set, fderiv ℝ P.l p dw = 0
  spin : ∀ v w, Spin 2 (fun u => P.left ((v,w),u))
  equiv : IsEquiv P.bot
  scri : B.bot = 0 → ∀ p ∈ B.base, ScriAt P.e P.l P.bot p
  corner : B.bot = 0 → P.Corner k B
  thick : B.bot ≠ 0 → ∀ p ∈ B.set, p.w - B.bot p.v ≤ δ →
    P.SolvesAt B P.bot p

end Problem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
