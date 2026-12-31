module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketTipDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Scope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketTip -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym

-- internal

/-!
# Early print glass: using the axis geometry

For the nominal early print glass we can simply translate from the axis.
Here are the film symbol estimates on the emission `World` and
the `TipGlass` property for aligned-trajectory estimates at this vertex.

A `Wash` is a change good on all of `World`. Then it meets both tip-scale
and patch-scale field conditions wherever needed. And both actions on it,
full and low, make sense modulo negligible.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PrintTip

set_option autoImplicit false

open scoped Accelerate

open scoped VDom

open Packet Fifth ER PS Gauge Scale Fifth.Canon

local notation "G" => (printGlass false 0 0)

variable [Epoch]

theorem world_tail {x : ℋ (X 4)} (hx : World x) :
    K.Bd (-0.8*l) (X.tail x) := /-impl-/ by
  unfold World at hx
  exact Bd.of_dom (hx.dom.clm (X.tailL 3))

theorem print_valid [FlightFilm] {w : ℋ Z4} (hx : World w.1) (hd : AxisDirected w.2) :
    Glass.Valid G w := /-impl-/
  FlightFilm.print_valid _ (world_tail hx) hd

omit [Epoch] in
theorem axis_dir : AxisDirected axisCov := /-impl-/ by
  unfold AxisDirected
  simp only [show ‖axisCov‖ = 1 by simp [axisCov, X.norm_cons], inv_one, one_smul]
  exact cv_const

theorem print_sym [FlightFilm] {x : ℋ (X 4)} (hx : World x) :
    K.Sym z 0 (G).film x := /-impl-/ by
  let t : ℋ ℝ := printTime false + mark 0
  have hb : AxisBox t (x + vertexAt false 0) := by
    change K.Bd _ (x + axisEvent t - axisEvent t)
    simp only [add_sub_cancel_right]
    exact hx
  have hc := FlightFilm.axis_content
    (show AxisLow t 1 0 from fun _ _ => .zero) (by norm_num)
  exact Sym.translate (hc.field _ hb)

section
open scoped Price
variable [Ladder]

theorem world_tip {x : ℋ (X 4)} (hx : tipNear 0 x) : World x := /-impl-/ by
  unfold World; unfold tipNear at hx
  vdom [hx]

theorem print_tip [FlightFilm] : TipGlass z 0 G := /-impl-/ {
  lower := by price only
  upper := by unfold tipSlack; price only
  valid := by
    simp only [← X.cons_neg, neg_zero]
    exact print_valid Bd.zero axis_dir
  time := fun _ _ => FilmKit.data.mono (fun h => h.row ..)
  field := fun _ hx => print_sym (world_tip hx) }

end

open scoped Matrix.Norms.Elementwise

/-- Change with symbol estimates throughout `World`. -/
@[expose] def Wash (m : ℝ) (u : ℋ Change) : Prop :=
  ∀ x : ℋ (X 4), World x → K.Sym z m u x

/-- Same change modulo negligible on `World`. -/
@[expose] def Same (u v : ℋ Change) : Prop :=
  ∀ x : ℋ (X 4), World x → K.Negl (u x - v x)

variable {m r : ℝ} {u v : ℋ Change}
variable {P : Patch ⟨K, r⟩}

theorem world_near [Ladder] (hr : r = p ∨ r = q) (hw : World P.z.1)
    {x : ℋ (X 4)} (hx : P.near x) : World x := /-impl-/ by
  change K.Bd (-0.02*r) (x - P.z.1) at hx
  unfold World at hw ⊢
  rcases hr with rfl | rfl <;> vdom [hw, hx]

namespace Wash

theorem add (hu : Wash m u) (hv : Wash m v) : Wash m (u+v) := /-impl-/
  fun x hx => (hu x hx).add (hv x hx)

theorem sub (hu : Wash m u) (hv : Wash m v) : Wash m (u-v) := /-impl-/
  fun x hx => (hu x hx).sub (hv x hx)

theorem smul (hu : Wash m u) {c : ℋ ℝ} (hc : K.Bd 0 c) : Wash m (c • u) := /-impl-/
  fun x hx => (Gauge.Sym.kconst hc).ksmul₀ (hu x hx)

theorem tip [Ladder] (hu : Wash m u) : tipField z 0 m u := /-impl-/
  fun x hx => hu x (world_tip hx)

theorem low_congr [Ladder] (hu : Wash m u) (hv : Wash m v) (he : Same u v)
    (hg : TipGlass z 0 G) :
    K.Negl (FVec.back G u 0 - FVec.back G v 0) := /-impl-/ by
  refine (hg.reset_negl (hu.sub hv).tip (fun x hx => he x (world_tip hx))).congr ?_
  evt [hg.reset_add (hu.sub hv).tip hv.tip] with e
  rw [sub_add_cancel] at e
  exact eq_sub_of_add_eq e.symm

theorem field (hu : Wash m u) (slope : z ≤ P.d) (world : ∀ {x}, P.near x → World x) :
    P.Field m u := /-impl-/
  fun x hx => (hu x (world hx)).kcost slope

theorem back_congr {h : ℋ ℝ} (hu : Wash m u) (hv : Wash m v) (he : Same u v)
    (slope : z ≤ P.d) (world : ∀ {x}, P.near x → World x)
    (fit : P.Fits G) (hm : m < (Scope.mk K r).maxChange) (hh : (Scope.mk K r).Small h) :
    K.Negl ((Scope.mk K r).back G u h P.z - (Scope.mk K r).back G v h P.z) := /-impl-/ by
  have e : P.shift 0 = P := by simp [Patch.shift]
  have h' := ((Scope.mk K r).regular_back hm).shift fit (v := 0) (G' := G) (e.symm ▸ fit)
    (hu.field slope world) (W' := v) (e.symm ▸ hv.field slope world) hh
    (fun _ _ => by simp only [add_zero, sub_self]; exact Negl.zero)
    (fun x hx => by simpa only [add_zero] using! he x (world hx))
  rwa [e] at h'

end Wash

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PrintTip
