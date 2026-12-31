module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Good

/-!
# Finishing the exact lane geometry

Part of the path construction, PRS III.
Here is a cut on the way to `Way.Good` and `Way.API`.

* `Tock`: vertex data repeat; some echo lemmas useful already before `Repeat`.
* `Contact`: through-ray coordinates make the proper-time stamp solve
  the eikonal equation (stated in Lagrangian variables).
* `LanesAPI`: completion steps on such a family of rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Stab.Port Stab.Laser.Ray Filter
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable (W : Way)

/-! ## Echo at the vertices -/

/-- Repetition of the data at a shift by `d` ticks. -/
structure Tock (d : ℤ) : Prop where
  has (i) : W.has (i.shift d) ↔ W.has i
  node {i} : W.has i → W.node (i.shift d) = (W.node i).shift (shift d)
  w {i} : W.has i → W.w (i.shift d) = W.w i
  met (b x) : W.met b (x + tx (shift d) 0) = W.met b x
  echo (i) : (W.node i).Echo (W.met i.origin) (shift d)

theorem Clockwork.tock [Node.Theory] {W : Way} (ck : W.Clockwork) (z : ℤ)
    (h : ∀ b x, W.met b (x + tx (shift (z * W.ticks)) 0) = W.met b x) :
    W.Tock (z * W.ticks) where
  has i := ck.has_echo i z
  node hi := ck.node_echo hi z
  w hi := ck.w_echo hi z
  met := h
  echo i := Node.Theory.echo (h _) (W.node i)

namespace Tock

variable {W} {d : ℤ} (h : W.Tock d) {i : UnitID} (hi : W.has i)
include h hi

theorem event : W.event (i.shift d) = W.event i + tx (shift d) 0 := by
  rw [Way.event, h.node hi]; rfl

theorem time : W.time (i.shift d) = W.time i + shift d := by
  rw [Way.time, h.node hi]; rfl

theorem ζ : W.ζ (i.shift d) = W.ζ i := by rw [Way.ζ, h.w hi]; rfl

theorem size : W.size (i.shift d) = W.size i := by
  funext l; rw [Way.size, h.ζ hi, h.w hi]; rfl

theorem labels : W.labels (i.shift d) = W.labels i := by
  rw [Way.labels, h.size hi]; rfl

theorem zoomLabel : W.zoomLabel (i.shift d) = W.zoomLabel i := by
  funext l; rw [Way.zoomLabel, h.ζ hi]; rfl

theorem relabel : W.relabel (i.shift d) = W.relabel i := by
  funext l; rw [Way.relabel, h.ζ hi]; rfl

theorem center (t) : W.center (i.shift d) t = W.center i t + tx (shift d) 0 := by
  rw [Way.center, h.node hi]
  exact (h.echo i).center_eq t

theorem clock (t) : W.clock (i.shift d) t = W.clock i t + shift d := by
  rw [Way.clock, h.node hi]
  exact (h.echo i).stamp_eq t

theorem stamp (t) : W.stamp (i.shift d) t = W.stamp i t + shift d := by
  rw [Way.stamp, h.ζ hi, h.clock hi]; rfl

theorem spot (l) : W.spot (i.shift d) l = (W.spot i l).shift (shift d) := by
  rw [Way.spot, h.node hi]
  exact (h.echo i).spot_eq l

theorem basis : W.basis (i.shift d) = W.basis i := by
  rw [Way.basis, h.event hi, h.met]; rfl

theorem span : W.span (i.shift d) = W.span i := by
  rw [Way.span, h.ζ hi, h.basis hi]; rfl

theorem blowTime (t) : W.blowTime (i.shift d) t = W.blowTime i t + shift d := by
  rw [Way.blowTime, h.time hi, h.span hi, add_right_comm]; rfl

theorem zoomTime (t) : W.zoomTime (i.shift d) (t + shift d) = W.zoomTime i t := by
  rw [Way.zoomTime, h.time hi, h.span hi, add_sub_add_right_eq_sub]; rfl

theorem blow (X) : W.blow (i.shift d) X = W.blow i X + tx (shift d) 0 := by
  rw [Way.blow, h.event hi, h.ζ hi, h.basis hi, add_right_comm]; rfl

theorem zoom (x) : W.zoom (i.shift d) (x + tx (shift d) 0) = W.zoom i x := by
  rw [Way.zoom, h.event hi, h.ζ hi, h.basis hi, add_sub_add_right_eq_sub]; rfl

theorem tile (x) : x + tx (shift d) 0 ∈ W.tile (i.shift d) ↔ x ∈ W.tile i := by
  simp only [Way.tile, Set.mem_ofPred_eq, h.zoom hi]

theorem chart (z) : W.chart (i.shift d) z = W.chart i z + tx (shift d) 0 := by
  rw [Way.chart, h.node hi, h.ζ hi]
  exact (h.echo i).place_eq _

theorem loc (x) : W.loc (i.shift d) (x + tx (shift d) 0) = W.loc i x := by
  rw [Way.loc, h.ζ hi, h.node hi, UnitID.shift_origin, (h.echo i).locate_eq]; rfl

theorem turn : W.turn (i.shift d) = W.turn i := by
  have e : W.zoom (i.shift d) ∘ W.chart (i.shift d) = W.zoom i ∘ W.chart i := by
    funext; simp only [Function.comp_apply, h.chart hi, h.zoom hi]
  rw [Way.turn, e]; rfl

theorem diamond (T x) : x + tx (shift d) 0 ∈ W.diamond (i.shift d) T ↔ x ∈ W.diamond i T := by
  simp only [Way.diamond, Set.mem_image, h.chart hi, add_left_inj]

theorem hole (x) : x + tx (shift d) 0 ∈ W.hole (i.shift d) ↔ x ∈ W.hole i := by
  simp only [Way.hole, Set.mem_image, h.chart hi, add_left_inj]

theorem seam (s) : W.seam (i.shift d) s = W.seam i s + shift d := h.stamp hi _

theorem out {b l t} : W.Out b (i.shift d) l (t + shift d) ↔ W.Out b i l t := by
  simp [Out, h.clock hi]

theorem zoomG : W.zoomG (i.shift d) = W.zoomG i := by
  funext X; rw [Way.zoomG, h.blow hi, h.met, h.basis hi]; rfl

theorem zoomBase : W.zoomBase (i.shift d) = W.zoomBase i := by
  funext X; rw [Way.zoomBase, h.zoomG hi]; rfl

theorem zoomNode : W.zoomNode (i.shift d) = W.zoomNode i := by
  rw [Way.zoomNode, h.event hi, h.met, h.node hi]; rfl

theorem zoomModel : W.zoomModel (i.shift d) = W.zoomModel i := by
  rw [Way.zoomModel, h.zoomG hi, h.zoomNode hi]; rfl

end Tock

/-! ## Lane geometry steps -/

/-- Differential of proper time, on the cone via ray coordinates.
This holds also at the vertex; off the vertex it gives the gradient
of the Eulerian phase. -/
def Contact : Prop :=
  ∀ (b : Bool) (i : UnitID) (l : Label) (t : ℝ),
    W.has i → l ∈ W.labels i → W.start b i l ≤ t →
    ∀ v, (orientation b i • Sky.cov (W.met b) (W.sky b i l t)) ⬝ᵥ
      fderiv ℝ (W.map b i) (l.pack t) v = (Label.unpack v).1

class LanesAPI : Prop where
  optics {W : Way} : W.Rays → W.Contact → W.Optics
  finish {W : Way} : W.Patches → W.Good

  patches {A B : Way} {i H} :
    A.Stitch B i H → A.Good → B.Good → A.Covers i H →
    A.Patch B i H ∧ B.Patch A i H

  /-- A mask protecting finite ray extents of this geometry,
  staying off all foreign rays of any sufficiently close extension. -/
  protect {A : Way} :
    A.Good → ∀ H, ∃ m : V 4 → ℝ, ∃ ε > 0,
      Cyl.Echo A.ticks m ∧ Cyl.IsCd ∞ m ∧
      (∀ i, A.has i → ∀ x ∈ A.range i H, m =ᶠ[𝓝 x] 1) ∧
      ∀ B : Way, B.Good → B.ticks = A.ticks →
        (∀ i, A.has i → B.has i ∧ B.node i = A.node i ∧ B.w i = A.w i) →
        Cyl.cdGauge 5 (B.g - A.g) ε →
        ∀ i, B.has i → ¬ A.has i → ∀ h, ∀ x ∈ B.range i h, m =ᶠ[𝓝 x] 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way
