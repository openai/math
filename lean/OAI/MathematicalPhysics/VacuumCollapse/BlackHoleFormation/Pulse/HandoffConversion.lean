module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Model
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.HandoffNear
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.TwinDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Bnorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# From AP estimates to metric estimates

The chart transition `Y` preserves the radial coordinate, with bounded jets.
A pair of AP states at `Y z` are compared to a common linear Kerr model,
with the curvature allowed to grow as `x → 0`. We request estimates
on the pair of pulled-back metrics, in the `bnorm2` topology of the Kerr analysis.

Estimates in this file are in normalized charts (physical change of units
as needed). They are pointwise and in the ultrapower.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false
noncomputable section

section
namespace AP.KP

open SmoothBranching.Ultra
open Spatial (Twin)

/-- Measure jets conormally to `w = 0`. -/
abbrev LensTwin {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : Hy ℝ) (k : ℕ) (α : Hy ℝ)
    (f : Hy (Bool → Pt → F)) (p : Hy Pt) : Prop :=
  Twin d k α (fun i => f i ∘ p.lens) p

end AP.KP
end

namespace Handoff
open SmoothBranching
open scoped Extensions.Matrix

open AP AP.KP Set Filter Kerr SmoothBranching.Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

structure BTwin (d : Hy ℝ) (k : ℕ) (α : Hy ℝ) (g : Hy (Bool → V 4 → Mat 4 4))
    (z : Hy (V 4)) : Prop where
  cd : Ev (∀ i, ContDiffAt ℝ ↑(k + 2) (g i) z)
  size (i : Bool) : bnorm2 k 0.5 (g i) z ≲ α
  diff : bnorm2 k 0.5 (g false - g true) z ≲ α * d

structure APClose (d : Hy ℝ) (k : ℕ) (α : Hy ℝ) (m : Hy ℝ) (a : Hy (V 3))
    (s : Hy (Bool → Pt → State)) (p : Hy Pt) : Prop where
  regular : Ev (∀ i, IsEquiv (s i) ∧
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (s i) q ∧ FullAt 1 1 (s i) q)
  conn : LensTwin d (k + 2) α (fun i q => (s i q).conn - (model m a q).conn) p
  weyl : LensTwin d k (α * p.w ^ (-(5 / 4) : ℝ))
    (fun i q => (s i q).psi - (model m a q).psi) p

class Conversion : Prop where
  transfer {d : Hy ℝ} {k : ℕ} {α m : Hy ℝ} {a : Hy (V 3)}
      {s : Hy (Bool → Pt → State)} {Y : Hy (V 4 → V 4)} {z : Hy (V 4)}
      (hd : Ev (d ∈ Ioc (0 : ℝ) 1)) (hα : α ≺ 1) (hm : m ≲ 1) (ha : ‖a‖ ≲ 1)
      (hz : ‖z‖ ≲ 1) (hx : Ev (x z ∈ Ioo (0 : ℝ) 1.5))
      (hj : JetAt .base (k + 3) 1 Y z) (he : Ev (x ∘ Y =ᶠ[𝓝 z] x))
      (ap : ∀ p : Hy Pt, Ev (p.v = Y z 0) → Ev (p.w = x (Y z)) →
        Ev (‖p.u‖ ∈ Icc (1 / 2 : ℝ) 2) → APClose d k α m a s p) :
    BTwin d k α (fun i =>
      Coord.pullback Y (cg 1 (s i)) - Coord.pullback Y (cg 1 (model m a))) z

  /-- Components of the metric of the linear Kerr model (in AP coordinates),
  through the quadratic term, with physical spin `a`. -/
  bil_model (m : ℝ) (a : V 3) {z : V 4} (hz : x z < 2) (ξ η : V 4) :
    let w := x z
    let J := a ⨯₃ ang z
    let dw := fderiv ℝ x z
    let dn := fderiv ℝ ang z
    let e (ξ : V 4) := (w ^ 3 * ξ 0) • J
    let dn' (ξ : V 4) := dn ξ - (2 : ℝ) • e ξ
    bil (cg 1 (model m ((-3 : ℝ) • a)) z) ξ η =
      -(w ^ 2 * (1 - 2 * m * w)) * ξ 0 * η 0 - (ξ 0 * dw η + η 0 * dw ξ) +
        (dn' ξ ⬝ᵥ dn' η) - 15 / 4 * (e ξ ⬝ᵥ e η)

end Handoff

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
