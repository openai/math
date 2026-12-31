module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Wedge.Wedge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Exterior collar adjustment: interface

For a far exterior solution coming from
`FarAPI`, we need a suitable map from Cartesian coordinates to
the raw solution chart. It needs to identify a given seam
(the cone boundary) with the level set of the raw optical label,
and it should give decay estimates compatible with interior LR.
We specify such a map here (`Adjusted`); it will be constructed
using an incoming flow in a collar around the seam.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology Ultra Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

def A (T : ℝ) : ℝ := 2 - T

/-- Seam at zero. -/
def offset (q : V 4) : ℝ := q 0 - rad (sp q) - 2

/-- The exterior region. -/
def Exterior (T : ℝ) (q : V 4) : Prop :=
  T ≤ q 0 ∧ offset q ≤ 1

def last (m T : ℝ) : ℝ := Wedge.tA m (A T + 4)

/-- Metric estimates giving LR collar control; note in particular
the gains for one longitudinal slot and for the time derivative
of Minkowski trace. -/
structure Weak (g : Hy (V 4 → Mat 4 4)) (q : Hy (V 4)) : Prop where
  field : LR.J 64 ((q 0) ^ (-0.5 : ℝ)) (LR.dev g) q
  der : LR.J 63 (q 0)⁻¹ (pd 0 g) q
  long : LR.J 64 ((q 0) ^ (-1.25 : ℝ)) (fun x => LR.dev g x *ᵥ LR.L x) q
  trace : LR.J 63 ((q 0) ^ (-1.25 : ℝ)) (fun x => (eta 4 * pd 0 g x).trace) q

/-- Good properties of the Cartesian-to-raw map, at an exterior point. -/
structure Ok (m T : ℝ) (g : V 4 → Mat 4 4) (pm : V 4 → V 4) (q : V 4) : Prop where
  sp_ne : sp (pm q) ≠ 0
  height : (pm q) 0 ∈ Ioc 0 1
  label : Far.t (pm q) < last m T
  y : Far.y (pm q) = Far.y (Wedge.inv m T q)
  outer : Far.t (pm q) ≤ Wedge.tA m (A T) ↔ offset q ≤ 0
  seam : Far.t (pm q) = Wedge.tA m (A T) ↔ offset q = 0
  cd : ContDiffAt ℝ 110 pm q
  det : (jacmat pm q).det ≠ 0
  temporal : ((Far.cone (g (pm q)) (pm q)).pull (jacmat pm q)).temporal (Pi.single 0 1)
  bottom : q 0 = T → pm =ᶠ[𝓝 q] Wedge.inv m T

/-- A family of far exterior solutions approaching the stationary one. -/
structure Input (m T : ℝ) (g : Hy (V 4 → Mat 4 4)) : Prop where
  mass : 0 ≤ m
  time : 20 ≤ T
  room : A T + 4 < Wedge.cut m
  far : ∃ (C : ℝ) (ε : Hy ℝ), Near (𝓝 0) ε ∧
    Ev (∃ g₀, Far.FarOutput 180 false (Wedge.h m) g₀ g 1 (last m T) ε C)

/-- A suitable Cartesian-to-raw map. -/
structure Adjusted (m T : ℝ) (g : Hy (V 4 → Mat 4 4)) (pm : Hy (V 4 → V 4)) : Prop where
  ok : Ev (∀ q, Exterior T q → Ok m T g pm q)
  tends : ∀ q, Exterior T q → TendsCAt 110 ultra @pm (Wedge.inv m T) q
  weak {q : Hy (V 4)} : Near atTop (q 0) → Ev (|offset q| ≤ 1) →
    Weak (Coord.pullback pm (Far.phys g)) q

class CollarAPI : Prop where
  adjust {m T : ℝ} {g : Hy (V 4 → Mat 4 4)} :
    Input m T g → ∃ pm : Hy (V 4 → V 4), Adjusted m T g pm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar
