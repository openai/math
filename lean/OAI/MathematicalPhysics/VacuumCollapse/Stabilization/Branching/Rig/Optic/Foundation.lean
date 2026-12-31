module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.OpticShell
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Kit
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic

/-!
# Backgrounds for optical estimates

This is a subset of placement hypotheses; in addition, `Sharp` gives bounds for
a smoother correction to the medium in the strong case.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Ultra SmoothBranching.Rig.Zoom
open scoped Matrix Matrix.Norms.Elementwise

def RicFlat (cap : ℝ) (g : Fabric) : Prop :=
  ∀ z ∈ X, lat z < cap → Coord.ricci (met g) z = 0

structure Background (p : Hy ℕ) (g : Hy Fabric) : Prop where
  echo : Ev (Echo p g)
  good : Ev (Good g)
  det (z : Hy (V 4)) : Ev (z ∈ X) → (met g z).det ≐[mac] 1
  lapse (z : Hy (V 4)) : Ev (z ∈ X) → ((met g z)⁻¹) 0 0 ≐[mac] 1
  jet (z : Hy (V 4)) : Ev (z ∈ X) → RawJet mac 1 1 g z

structure Foundation (d : Hy Kit) : Prop where
  positive : Ev (0 < d.period)
  period : (2:ℝ)^d.period ≐[mac] 1
  g : Background d.period d.g
  vacuum : Ev (RicFlat d.cap d.g)
  vertex : Ev (∀ i, d.has i → Vertex.Good (met d.g) (d.vertex i))
  frame (i : Hy Lift) : Ev (d.has i) → ‖(d.vertex i).E‖ ≲[mac] 1
  length (i : Hy Lift) : Ev (d.has i) → (d.vertex i).L ≐[mac] rad (d.vertex i).x

structure StrongBase [Zoom] (d : Hy Kit) : Prop extends Foundation d where
  count : Nat.cast d.slots.card ≲[subp] b⁻¹
  spaced : Ev (d.Spaced (Kit.clearance b))

structure WeakBase [Zoom] (d : Hy Kit) : Prop extends Foundation d where
  count : Nat.cast d.slots.card ≲[mac] 1
  amp (i : Hy Lift) : Ev (d.big i) → d.amp i.1 ≲[poly] 1
  f : Background d.period d.f
  echo : Ev (Echo d.period d.mask)
  mask (z : Hy (V 4)) : Ev (z ∈ X) → RawJet mac 1 1 d.mask z
  valid : ∃ B : Hy ℝ, B ≲[mac] 1 ∧ Ev (1 ≤ B ∧ d.MaskGood B)

structure Sharp [Zoom] [Depth] (d : Hy Kit) (g' : Hy Fabric) : Prop where
  echo : Ev (Echo d.period g')
  jet (z : Hy (V 4)) : Ev (z ∈ X) → RawJet poly r 1 (g' - d.g) z
  dose : Dose subp .one (r / b ^ (1.1:ℝ)) (fun j z => ‖(g' - d.g) (dy j z)‖)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic
