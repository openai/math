module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.PhysicalFinale
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Far
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs

/-!
# The far-end splice

Work in F coordinates and use also the P chart (advanced coordinates)
related by the explicit transformation `radial`. At positive depth
this is just one chart with two coordinate systems. Compare to the
pulse metric throughout the pre-deck region `zone` (this file retains
a slight margin of positive F times).

Input the two-wing conformal-vacuum estimates and elementary gauge
properties on the finite P part; also agreement with a chosen
backdrop on their overlap near the seam.

Output the late region and FF scri, as one oriented metric with a C¹
extension through FF scri, one orientation through the chart changes,
and the wing clocks needed to control causal infinity of the early piece.
Extension up to PP scri itself uses another input (smooth AP germs)
and is not addressed here. The metrics and all overlap statements are
conformal; corresponding physical statements use scale 1, or an
arbitrary scale `R` for the boundary marking.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Splice

set_option autoImplicit false

noncomputable section
open SmoothBranching
open Set Filter Topology Kerr Pulse Pulse.Handoff

/-- P wing functions in P coordinates. -/
def split (A : ℝ) (z : V 4) : ℝ := (z 0 - 4*A) * x z

/-- Clock going to zero in the P tail. -/
def phiP (A : ℝ) (z : V 4) : ℝ := x z ^ 4 * (z 0 - 4*A) ^ 3

/-- Similarly in the F tail (a *reverse* clock). -/
def phiF (A : ℝ) (z : V 4) : ℝ := x z ^ 4 * (4*A - z 0) ^ 3

/-- Clock including the face in the F tail (future-increasing). -/
def tauF (A : ℝ) (z : V 4) : ℝ := z 0 - (4*A - z 0) ^ 2 * x z

/-- Input on compact P part; in P coordinates. -/
def Anchor (A : ℝ) (a : V 3) (g : V 4 → Mat 4 4) : Prop :=
  ∀ z, z 0 ∈ Ioo 0.02 (5.5*A) → x z ∈ Ioo 0 0.62 → cTime z < 0.0001 →
    Lorentz (back a g z) ∧ ∀ U, bil (back a g z) (AP.depthVec z) U = -U 0

/-- P chart oriented pullback. -/
abbrev incoming (a : V 3) (h : Lor (flat 4)) : Lor (flat 4) :=
  h.pullback (flat 4) (radInv a)

/-- P wing clocks. -/
structure Pclocks (A : ℝ) (p : Lor (flat 4)) (z : V 4) : Prop where
  affine (U) : bil (p.mat z) (AP.depthVec z) U = -U 0
  inward : p.causal z (AP.depthVec z)
  tail : 5.2*A < z 0 → p.TemporalAt (phiP A) z
  seam : split A z = 1 → p.TemporalAt (split A) z

structure Output (K A : ℝ) (a : V 3) (g : V 4 → Mat 4 4) (d : Backdrop)
    (h : Lor (flat 4)) : Prop where
  match_ : EqOn h.mat g (zone 0.0001)
  regular : ∃ U,
    {z | x z = 0} ∪ zone 0.0001 ∪ d.cyl.dom ⊆ U ∧
    h.Regular 1 U ∧ VacuumOn 40 {z ∈ U | 0 < x z} h.mat
  finale (R) : 0 < R → ∀ h' : Lor (flat 4),
    (∀ z, x z = 0 ∨ z ∈ d.cyl.dom → h'.cone =ᶠ[𝓝 z] h.cone) →
    Finale R d.cyl.g h'
  bound (z) : z ∈ zone 0.0001 → 5.2*A < advanced z →
    |Coord.K (Kerr.physical h.mat) z| ≤ K
  past (z) : 0.02 < z 0 → x z ∈ Ioo 0 0.62 → cTime z < 0.0001 →
    split A z ≤ 1 → Pclocks A (incoming a h) z
  future (z) : z ∈ zone 0.0001 → 1 ≤ split A (radial a z) →
    h.TemporalAt (tauF A) z ∧ h.reverse.TemporalAt (phiF A) z
  face (z : V 4) : z 0 < 0.0001 → x z = 0 → h.TemporalAt (tauF A) z

class API : Prop where
  splice :
    ∃ K A₀, ∀ᶠ d in Backdrop.general, ∀ (A : ℝ), A₀ ≤ A →
    ∀ k a g, 40 ≤ k → Far k A 0.02 a g → Anchor A a g →
      (∀ z ∈ Cylinder, z 0 < 0.001 → d.g z = g z) →
      ∃ h, Output K A a g d h

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Splice
