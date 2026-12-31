module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhoto
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneChartRoom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneLastLeg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceChartJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessAction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayAdmOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds

/-!
# Regularity in print coordinates

Around the axis and along the clearance tubes. We keep many ordinary
derivatives and also a high-order cap with sixteen free derivatives.
Here we give identities in the print chart, `ClearPixel` on and
near the axis, and gauge bounds on a neighborhood `World` via
the station witness. See `Press.world`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance

set_option autoImplicit false

noncomputable section
open scoped Dominance EvRW Tactic.Generic VDom

open Gauge ER Filter Topology
open scoped Accelerate

variable [Epoch]

section
variable {x : ℋ (X 4)} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℋ (X 4 → F)}

theorem Plate.jets (h : Plate u x) (w : List (Fin 4)) (hw : w.length ≤ 16) :
    K.Sym z 0 (pds w u) x := by
  have b : (spot x).Band 0 z 0 (pds w u) :=
    (h.band.lower (show 0 + w.length ≤ 16 by omega)).pds_free w
  simpa [Scale.Sym, spot] using b.sym (Epoch.tiny_pos _).le x rfl

end

namespace Desk
variable [Ladder] (d : Desk)
include d

variable (l : ℋ Bool) (i : ℋ ℤ)

theorem outward (x : ℋ (X 4)) : Machine (fromPrint l i) x :=
  (Machine.add (vertexAt l i)).trans (d.forward.machine _)

theorem inward (x : ℋ (X 4)) : Machine (toPrint l i) x := by
  unfold toPrint
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (d.reverse.machine x).trans (Machine.add (-vertexAt l i))

theorem identities : Ev PrintExact := by
  have tick : Ev (∀ l i x, fromPrint l i x = chart (x + vertex l) + step i) :=
    Ev.forall_iff.mpr fun _ => Ev.forall_iff.mpr fun _ => d.print_tick ..
  have machines : Ev (∀ l i x, DifferentiableAt ℝ (fromPrint l i) x ∧
      DifferentiableAt ℝ (toPrint l i) x) :=
    Ev.forall_iff.mpr fun _ => Ev.forall_iff.mpr fun _ => Ev.forall_iff.mpr fun _ =>
      (d.outward ..).diff.and (d.inward ..).diff
  evt [d.host.raw.maps.left, d.host.raw.maps.right, d.low.periodic, tick, machines]
    with lft rht per tick h
  change Function.LeftInverse chartInv chart at lft
  change Function.LeftInverse chart chartInv at rht
  have lft' (l i) : Function.LeftInverse (toPrint l i) (fromPrint l i) :=
    fun x => by rw [toPrint, fromPrint, lft, add_sub_cancel_right]
  have rht' (l i) : Function.LeftInverse (fromPrint l i) (toPrint l i) :=
    fun x => by rw [fromPrint, toPrint, sub_add_cancel, rht]
  have jac' (l i x) : jac (fromPrint l i) x = printJacobian l x := by
    rw [funext (tick l i), printJacobian, jac_eq, jac_eq, fderiv_add_const, fderiv_comp_add_right]
  have pull (l i) : pullMetric (fromPrint l i) g0I = print0 l := by
    funext x
    have stamp : g0I (fromPrint l i x) = g0I (chart (x + vertex l)) := by
      rw [tick]
      exact congrArg unpack (per.int_mul i _)
    rw [pullMetric, stamp, jac', print0, aligned0, tensor_pullTen]
    rfl
  have shift (l i j x) : fromPrint l (i+j) x = fromPrint l i x + step j := by
    rw [tick, tick, add_assoc]
    simp [step, ← X.cons_add]
  refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ => rfl, shift, ?_, rht', lft', jac', ?_, pull⟩
  · intro l
    have next : (fun x => fromPrint l 0 (x + step 1)) = fromPrint l 1 := by
      funext x
      rw [fromPrint, fromPrint, vertex_tick l 0, vertex_tick l 1]
      rw [add_assoc, show step 0 = 0 by simp [step], add_zero, add_comm (step 1)]
    intro x
    change print0 l (x + X.cons Δ 0) = _
    rw [show X.cons Δ _ = step 1 by simp [step, mark]]
    nth_rw 1 [← pull l 0]
    rw [← pull l 1, ← next, pullMetric, pullMetric, jac_eq, jac_eq, fderiv_comp_add_right]
  · intro l i j x
    apply (lft' l (i+j)).injective
    rw [rht', shift, rht']
    rfl
  · intro l i x
    rw [← jac' l i]
    symm
    apply Mat.inv_eq_left_inv
    rw [← jac_comp (h l i _).2 (h l i x).1, (lft' l i).id, jac_id]

theorem jac_cap (x : ℋ (X 4)) :
    K.Sym z 0 (printJacobian l) x ∧
    ordinary.Dom (printJacobian l x) 1 ∧
    ordinary.Dom (printJacobian l x).inv 1 := by
  have eq : Ev (jac (fromPrint l 0) = printJacobian l) :=
    d.identities.mono fun p => funext (p.jac_from l 0)
  have back : Ev (jac (toPrint l 0) (fromPrint l 0 x) = (printJacobian l x).inv) :=
    d.identities.mono fun p => p.jac_to ..
  evrw [← back, ← eq]
  have plate := (d.outward l 0 x).jacobian
  exact ⟨plate.jets [] (by simp), (plate .low).val, ((d.inward ..).jacobian .low).val⟩

end Desk

/-! ## Temporal bounds and regularity -/

section
variable [Ladder] {G : ℋ (X 4 → Mat 4)} {x : ℋ (X 4)}

theorem Plate.pixel (h : Plate G x) (adm : ordinary.Adm (G x))
    (temp : Ev (∀ y, Temporal (G y))) :
    ClearPixel G x where
  temporal := ((h .top).uc 16 le_top |>.and temp).mono fun e => ⟨e.1, .of_forall e.2⟩
  size := adm.size
  low := .pi fun w => (h .low).bound_one w.val
    (le_trans (by exact_mod_cast w.property) (room_for 16))
  cap := h.jets [] (by simp)
  jets := h.jets

namespace Desk
open scoped EO
variable (d : Desk)
include d

theorem chart_adm (x : ℋ (X 4)) {A : ℋ (Mat 4)}
    (h : ordinary.Adm A) : ordinary.Adm (A.pull (jac chart x)) := by
  have s : 1 ≤ (cut : ℕ∞) + 1 := by enat_omega
  exact h.pull_jac ((d.forward.primary x).lower s) ((d.reverse.primary _).lower s)
    d.host.raw.maps.left (.all (fun _ => rfl))

theorem align_adm (x : ℋ (X 4)) : ordinary.Adm (aligned0 x) := by
  simp only [aligned0, tensor_pullTen]
  exact d.chart_adm _ (d.base_adm _)

variable {l : ℋ Bool}

theorem print_adm (x : ℋ (X 4)) : ordinary.Adm (print0 l x) :=
  d.align_adm (x + vertex l)

theorem print_temporal : Ev (∀ y, Temporal (print0 l y)) :=
  Ev.forall_iff.mpr fun y => (d.print_adm y).temporal

theorem print_plate (i : ℋ ℤ) (r : Regular (fromPrint l i x)) :
    Plate (print0 l) x := by
  have p := (d.outward l i x).pull (r.plate d)
  intro g n c L
  exact (p L).congr (d.identities.mono fun e => .of_eq (e.pull l i).symm)

theorem pixel (i : ℋ ℤ) (r : Regular (fromPrint l i x)) : ClearPixel (print0 l) x :=
  (d.print_plate i r).pixel (d.print_adm x) d.print_temporal

theorem axis (hx : H.Bd (-0.2) (X.tail x)) (l : ℋ Bool) (i : ℋ ℤ) :
    Ev (fromPrint l i x ∈ work 1) ∧ Regular (fromPrint l i x) := by
  apply axis_regular d
  apply axis_aligned d
  simp only [rel, vertexAt, X.tail_add, X.tail_cons, add_sub_cancel_right]
  dominance only [hx]

theorem axisPlate (hx : H.Bd (-0.2) (X.tail x)) (l : ℋ Bool) : Plate (print0 l) x :=
  d.print_plate 0 (d.axis hx l 0).2

theorem axisPixel (l : ℋ Bool) (x : ℋ (X 4)) (hx : H.Bd (-0.2) (X.tail x)) :
    ClearPixel (print0 l) x ∧ Ev (∀ i, fromPrint l i x ∈ work 1) :=
  ⟨d.pixel 0 (d.axis hx l 0).2, Ev.forall_iff.mpr fun _ => (d.axis hx l _).1⟩

theorem physical_temporal : Ev (∀ y, Temporal (phys0 l y)) :=
  (d.print_temporal (l := l)).mono fun h y => (h y).smul (Real.exp_pos _)

end Desk
end

/-- Neighborhood of the print center. -/
abbrev World (x : ℋ (X 4)) : Prop := K.Bd (-0.8 * l) x

def damper (x : X 4) := Real.exp (-2 * x 0)

omit [Epoch] in
theorem smooth_damper (k : ℕ∞) (x : X 4) : CAt k damper x := by
  unfold CAt damper
  fun_prop

variable [Ladder] {x : ℋ (X 4)}

omit [Ladder] in
theorem World.cv (hx : World x) : Cv x 0 :=
  Scale.Bd.cv_of_neg hx (mul_neg_of_neg_of_pos (by norm_num) (Epoch.tiny_pos _))

theorem World.axis (hx : World x) : H.Bd (-0.2) (X.tail x) := by
  have := dist_cons x 0 0
  simp only [X.cons_zero_zero] at this
  vdom! [this, hx]

theorem Desk.physical_plate (d : Desk) (hx : World x) (late : ℋ Bool) :
    Plate (phys0 late) x := by
  intro g n c L
  have weight : g.Sym n damper x (fun _ => c) 1 :=
    ((CvJet.fixed (smooth_damper n 0) hx.cv).sym.of_ordinary).cost fun _ => L.cost
  exact (weight.smul (d.axisPlate hx.axis late L)).mono (by dominance)

theorem Desk.physical_adm (d : Desk) (hx : World x) (late : ℋ Bool) :
    ordinary.Adm (phys0 late x) := by
  have w : Cv (damper x) 1 := by simpa [damper] using hx.cv.post (smooth_damper 0 0).continuousAt
  exact (d.print_adm x).smul (c := damper x) (.all (Real.exp_pos _))
    w.dom (w.lower_dom one_ne_zero)

theorem Desk.physical_pixel (d : Desk) (hx : World x) (late : ℋ Bool) :
    ClearPixel (phys0 late) x :=
  (d.physical_plate hx late).pixel (d.physical_adm hx late) d.physical_temporal

/-! ## Gauge nondegeneracy

At either print vertex, after centering and restoring physical scale,
the metric converges in jets to the corresponding pullback of the
flat-station physical metric, up to constant scale. Use the witness
there; invariance and openness give the safe gauge bounds.
-/

structure Press : Prop extends Guide where
  ink : ∃ C : ℝ, 0 < C ∧ Ev (InkGood C)
  slots : Ev (station.slots = flatStation.slots)
  cvg : Station.Cvg station flatStation
  count : 11 ≤ Station.nearLevel cfg

omit [Epoch] [Ladder] in
theorem press : Usually Press := by
  generic[7] e =>
    refine ⟨demand% guide, demand% ink_good, demand% station_slots, demand% station_cvg, ?_⟩
    cases demand% ready
    unfold Station.nearLevel
    omega

namespace Press

open Cyl
local notation "φ" => flatStation.orbit.phi
local notation "station0" => flatStation.G Side.inner

variable (d : Press)
include d

omit [Ladder] in
theorem time_cv (late : ℋ Bool) :
    ∃ t, |t - design.time| ≤ design.τ ∧ Cv (printTime late) t := by
  obtain ⟨C, pos, ink⟩ := d.ink
  obtain ⟨t, mem, cv⟩ := exists_cv_mem
    (isCompact_Icc (a := C⁻¹) (b := design.τ / 4)) (ink.mono fun a => a.short late)
  refine ⟨t + gateTime, ?_, by simpa using cv.add (cv_const (a := gateTime))⟩
  rw [gateTime_eq, add_sub_cancel_right, abs_of_nonneg ((inv_pos.mpr pos).le.trans mem.1)]
  exact mem.2.trans (by linarith only [d.τpos])

omit [Ladder] in
theorem phi_eq : Ev (station.orbit.phi = φ) :=
  d.slots.mono fun e => congrArg
    (fun slots : ℝ → Source.Slots cfg => Source.chart (fun t => (slots t).pose)) e

theorem chart_cv {y : X 4} (hx : Cv x y) : CvJet 12 chart x φ y := by
  have room : 12 ≤ (cut+1 : ℕ∞) := (room_for 12).trans (le_self_add ..)
  have reg : CAt 12 φ y := by
    apply Ev.const_iff.mp
    evrw [← d.phi_eq]
    exact (d.forward.secondary y).uc 12 room
  refine (CvJet.fixed reg hx).perturb_scale ?_ sep_small
  evrw [← d.phi_eq]
  exact ((d.forward.soft x).lower room).of_ordinary

theorem base_cv {y : X 4} (hx : Cv x y) (work1 : Ev (x ∈ work 1)) (r : Regular x) :
    CvJet 11 g0I x station0 y := by
  have small : Ev (x ∈ tube 1) := work1.mono fun h => h.1
  have flatCv := (d.cvg.inner x y hx small).lower (show (11 : ℕ∞) ≤ _ by exact_mod_cast d.count)
  have cv := flatCv.perturb_scale (r.gap.lower (room_for 11)) (by dominance only)
  exact cv.clm unpackCLM

def stationPrint (t : ℝ) (y : X 4) := φ (y + X.cons t Cyl.focus)

variable {t : ℝ} {late : ℋ Bool}

theorem print_map_cv (hx : Cv x 0) (ht : Cv (printTime late) t) :
    CvJet 12 (fromPrint late 0) x (stationPrint t) 0 := by
  have v : Cv (vertexAt late 0) (X.cons t Cyl.focus) := by
    simp only [vertexAt, mark_zero, add_zero]
    exact X.continuous_cons.continuousAt.tendsto.comp (ht.prodMk_nhds cv_const)
  change CvJet 12 (chart ∘ _) _ (φ ∘ _) 0
  exact CvJet.comp (hf := (CvJet.id hx).add (.const v)) (d.chart_cv (hx.add v))

def physicalHere (t : ℝ) : X 4 → Mat 4 :=
  Real.exp (2*t) • phys ell flatStation.G .inner

theorem physical_cv (hx : World x)
    (map : CvJet 12 (fromPrint late 0) x (stationPrint t) 0)
    (base : CvJet 11 g0I (fromPrint late 0 x) station0 (stationPrint t 0)) :
    CvJet 11 (phys0 late) x (pullMetric (stationPrint t) (physicalHere t)) 0 := by
  have pulled := CvJet.pull_metric (k := 11) map base
  have weight := CvJet.fixed (smooth_damper 11 0) hx.cv
  refine (weight.smul pulled).congr (d.identities.mono fun e => ?_) ?_
  · rw [e.pull]
    exact .rfl
  · apply Eventually.of_forall
    intro y
    have time : stationPrint t y 0 = y 0 + t := rfl
    simp only [pullMetric, physicalHere, phys, ell, Pi.smul_apply, time, Mat.smul_pull, damper,
      smul_smul, ← Real.exp_add]
    rw [show 2*t + 2 * -(y 0 + t) = -2 * y 0 by ring]

omit d [Ladder] in
theorem of_limit {g : ℋ (X 4 → Mat 4)} {G : X 4 → Mat 4} {F : X 4 → X 4}
    (jets : ∀ w : List (Fin 4), w.length ≤ 16 → K.Sym z 0 (pds w g) x)
    (cv : CvJet 11 g x (pullMetric F G) 0) (a : ordinary.Adm (g x))
    (metric : MetricAt 11 G (F 0)) (witness : HasWitness G (F 0)) (reg : CAt 12 F 0) :
    Fifth.GaugeGood K z g x := by
  refine ⟨.pi fun w => jets w.val (w.property.trans (by decide)), ?_⟩
  have det := (cv.val.temporal a).lorentz.det
  have jacNE : (jac F 0).det ≠ 0 := by
    intro vanish
    exact det (by rw [pullMetric, Mat.det_pull, vanish]; ring)
  have wit := witness.pull metric reg jacNE
  have mem := (tape_mem_witOpen cv.reg det).mpr wit.2
  obtain ⟨B, compact, neigh, sub⟩ := exists_compact_subset isOpen_witOpen mem
  have tapeCv : Cv (tape 11 g x) (tape 11 (pullMetric F G) 0) :=
    tendsto_pi_nhds.mpr fun w => cv.cv w.val (by exact_mod_cast w.property)
  exact (Safe.of_compact compact (tapeCv (mem_interior_iff_mem_nhds.mp neigh))).mono sub

theorem gauge (late : ℋ Bool) (hx : World x) : Fifth.GaugeGood K z (phys0 late) x := by
  obtain ⟨t, time, cv⟩ := d.time_cv late
  let y := stationPrint t 0
  have point : y = flatStation.orbit.ray t := by
    simp only [y, stationPrint, zero_add]
    rfl
  have map := d.print_map_cv hx.cv cv
  obtain ⟨work, reg⟩ := d.axis hx.axis late 0
  have base := d.base_cv map.val work reg
  have here : MetricAt 11 station0 y :=
    ⟨base.reg, Eventually.of_forall (fun _ => ER.unpack_symm _),
      (base.val.temporal (d.base_adm _)).lorentz.det⟩
  have physical : MetricAt 11 (phys ell flatStation.G .inner) y :=
    here.conformal (f := fun x => Real.exp (2 * -x 0)) (by unfold CAt; fun_prop) (Real.exp_ne_zero _)
  have scaled : MetricAt 11 (physicalHere t) y :=
    physical.conformal (f := fun _ => Real.exp (2*t)) contDiffAt_const (Real.exp_ne_zero _)
  have witness : HasWitness (physicalHere t) y := by
    have flat : HasWitness (phys ell flatStation.G .inner) y := by
      rw [point]
      exact d.flat_room.witness t time
    exact flat.smul physical (Real.exp_ne_zero _)
  exact of_limit (d.physical_pixel hx late).jets (d.physical_cv hx map base)
    (d.physical_adm hx late) scaled witness map.reg

theorem world (late : ℋ Bool) (hx : World x) :
    ClearPixel (print0 late) x ∧ ClearPixel (phys0 late) x ∧
    Ev (∀ i, fromPrint late i x ∈ work 1) ∧
    Fifth.GaugeGood K z (phys0 late) x :=
  have axis := d.axisPixel late x hx.axis
  ⟨axis.1, d.physical_pixel hx late, axis.2, d.gauge late hx⟩

end Press
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance
