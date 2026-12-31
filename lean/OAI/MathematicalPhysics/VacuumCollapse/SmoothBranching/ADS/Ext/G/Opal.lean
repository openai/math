module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchTheory

/-!
# Pencil windows

Stability of pitch windows on any working pencil. These windows
agree across all the small tilts of the pencil. They also agree
across the two legs in the collar: so here the support condition
is compatible with leg data meeting at the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open ZoomCalc
open scoped FastInstances Matrix
sb_fix_matrix

variable [Zoom]

variable [Bell.WindowTheory]

namespace Ground
open scoped RealArith

variable {b : Booth K} {g : KV 4 → Sq 4 K} {f : Fleet K} {e : K} (h : Ground b g f e)
  {x y : KV 4} {r : ℝ}

include h

theorem windows : b.Windows := Bell.WindowTheory.rules h.ticks

theorem opal_stable (j d : K) {q q' : K} (a : High 0 (q' - q)) :
    b.Opal j d q' ↔ b.Opal j d q := by
  apply h.windows.opal_stable
  simpa only [div_eq_mul_inv, add_zero] using a.mul_price h.frugal.pitch

theorem opal_tilt (j d : K) (t : Tilt) (s : Bool) (x : KV 4) :
    b.Opal j d ((f.pen t).q s x) ↔ b.Opal j d (f.base.q s x) :=
  h.opal_stable _ _ (((h.fleet.near t).Q s x 0).high (by norm_num))

variable [PorchTheory]

theorem opal_disc (j d : K) (t : Tilt) (s : Bool)
    (hr : σG/2 ≤ r) (hy : y ∈ disc r x) :
    b.Opal j d ((f.pen t).q s y) ↔ b.Opal j d ((f.pen t).q s x) := by
  have a := (h.report.chart t s).discQ x hr hy
  apply h.opal_stable
  exact (high_pi_iff.mp a 0).mono (by rarith [hr])

theorem opal_sat_wall (hr : σG/2 ≤ r) (U : Set (KV 4)) (j d : K) (t : Tilt) (s : Bool) :
    (Mesh.wall r U).Sat {x | b.Opal j d ((f.pen t).q s x)} :=
  fun _ _ _ a => h.opal_disc j d t s hr a.1

variable [SpoolTheory]

theorem opal_setZ (j d : K) (t : Tilt) (s : Bool)
    (hx : x ∈ Yard) {a : K} (ha : Price wallFee a) :
    b.Opal j d ((f.pen t).q s (setZ a x)) ↔ b.Opal j d ((f.pen t).q s x) := by
  apply h.opal_disc _ _ _ _ le_rfl
  rw [mem_disc, setZ, add_sub_cancel_left]
  have belt := belt_yard wallFee_pos ⟨wallFee_pos.le, le_rfl⟩
  exact (((price_z_yard hx).sub ha).smul (belt.fringe_dr.price hx)).high
    (by norm_num [wallFee])

theorem opal_atWall (j d : K) (t : Tilt) (s : Bool) (hx : x ∈ Yard) :
    b.Opal j d ((f.pen t).q s (atWall x)) ↔ b.Opal j d ((f.pen t).q s x) :=
  h.opal_setZ j d t s hx .zero

theorem opal_wall (j d : K) (t : Tilt) (s v : Bool) (hx : x ∈ Yard) :
    b.Opal j d ((f.pen t).q s x) ↔ b.Opal j d ((f.pen t).q v x) := by
  have belt := belt_yard wallFee_pos ⟨wallFee_pos.le, le_rfl⟩
  have w := (sub_eq_zero.mp (belt.z_set hx (anchor_zero wallFee_pos))).symm
  have q u : (f.pen t).q u (atWall x) = (b.leaning t).qWall (atWall x) :=
    congrFun (sub_eq_zero.mp ((h.fleet.score t).wall u _ w)) 0
  rw [← h.opal_atWall j d t s hx, ← h.opal_atWall j d t v hx, q, q]

end Ground

open Mono

/-- A single window, in the sense needed for the exterior solves. -/
theorem Mono.Exterior.Ready.opal_curtain {E : Exterior} (h : E.Ready)
    {I : Type} {D : Desk I (KV 4)} {j d v : K}
    (t : Tilt) (s : Bool) (hj : IntK j) (hd : d ≤ 0.89) (hv : v ∈ Set.Icc (0.2 : K) 2)
    (w : ∀ i ∈ D.P.s, ∀ x ∈ D.M.s,
      (i,x) ∈ D.W ↔ E.b.Opal j d (E.f.base.q s x) ∧ x ∉ Foam v) :
    Curtain D E t s := by
  refine ⟨v, hv, fun i hi => ⟨{q | E.b.Opal j d q}, ?_, ?_⟩⟩
  · intro q hq
    have w := h.ground.windows
    obtain ⟨k, hk, hq⟩ := w.opal_near (d := d) (d' := 0.9) (by linarith) hq
    refine ⟨j + k * E.b.beats, hj.add (hk.mul w.beats_int), ?_⟩
    rwa [w.center_period, ← sub_sub]
  · intro x hx
    rw [w _ hi _ hx]
    exact and_congr_left' (h.ground.opal_tilt ..).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
