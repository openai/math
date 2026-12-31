module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Gentle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.RaySizes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Phase-space lift of the punctured chart

Part of the transfer of ray estimates for V C. On either cylinder we
identify the two null phase spaces over the tube; null characteristics
only change their speed (`pace`). No evolution yet.

`Stage` fixes all data; `shift` is the map to punctured-space phase.
Main results: `d_shift` (transformation of the vector field) and `prices`
(uniform pointwise equivalence of frequencies, tangent norms, etc.).

Part of `ChartRay`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartRay

set_option autoImplicit false

@[expose] public section
noncomputable section

open Red Cyl Ray
open Real Set Filter Topology
open scoped Accelerate FastAdditive

theorem tangent_left {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E} {x : E}
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g (f x))
    (e : g ∘ f =ᶠ[𝓝 x] id) :
    Function.LeftInverse (fderiv ℝ g (f x)) (fderiv ℝ f x) := by
  have d := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ dg df, fderiv_id] at d
  exact fun v => DFunLike.congr_fun d v

/-! ### Phase coordinates -/

/-- Cylinder phase in time/position/spatial-momentum order. -/
abbrev Port := ℝ × Phase 3

private theorem near_momentum {z : Port} (hz : z.2.2 ≠ 0) :
    ∀ᶠ w in 𝓝 z, w.2.2 ≠ 0 :=
  continuousAt_id.snd.snd.eventually_ne hz

def base (z : Port) := event z.1 z.2

/-- Cylinder phase domain: within the closed tube. -/
def band := {z : Port | base z ∈ tube 1 ∧ z.2.2 ≠ 0}

def slotL : Port ≃ₗ[ℝ] RayPt where
  toFun z := (base z, z.2.2)
  invFun y := (y.1 0, X.tail y.1, y.2)
  left_inv _ := rfl
  right_inv y := Prod.ext (X.cons_tail y.1) rfl
  map_add' _ _ := Prod.ext (X.cons_add ..) rfl
  map_smul' _ _ := Prod.ext (X.cons_smul ..) rfl

/-- Just regroup to match `RayPt` (base, spatial momentum). -/
def slot := slotL.toContinuousLinearEquiv

private theorem base_ext (G : GField) (F : X 4 → X 4) (z : Port) :
    base (extMap G F z) = F (base z) := X.cons_tail _

/-! ### Pointwise change of coordinates -/

/-- Two-way data for a coordinate change and its inverse. We need both
directions (e.g., invertibility even at the level of phase tangents). -/
private structure PassageAt (G H : GField) (F T : X 4 → X 4) (x : X 4) : Prop where
  from_temp : TemporalAt 2 G x
  to_temp : TemporalAt 2 H (F x)
  pull : G x = pullMetric F H x
  det : (jac F x).det ≠ 0
  time : IsTime (G x) dtCov ((jac F x).tp.mv dtCov)
  recover : T (F x) = x
  inverse : jac T (F x) = (jac F x).inv
  forth : CAt 3 F x
  back : CAt 3 T (F x)

namespace PassageAt

variable {G H : GField} {F T : X 4 → X 4} {x : X 4} {z : Port}

private theorem reverse (h : PassageAt G H F T x) :
    PassageAt H G T F (F x) where
  from_temp := h.to_temp
  to_temp := h.recover.symm ▸ h.from_temp
  pull := by
    rw [pullMetric, h.recover, h.inverse, h.pull, pullMetric, Mat.pull_inv_cancel _ h.det]
  det := by rw [h.inverse, Mat.det_inv]; exact inv_ne_zero h.det
  time := by
    apply (isTime_pull h.det).mp
    rw [h.inverse, ← Mat.mm_mv, ← Mat.tp_mm, Mat.inv_mm_self h.det, Mat.tp_one, Mat.one_mv]
    change IsTime (pullMetric F H x) _ _
    rw [← h.pull]
    exact h.from_temp.temporal.isTime_symm h.time
  recover := congrArg F h.recover
  inverse := by rw [h.recover, h.inverse, Mat.inv_inv h.det]
  forth := h.back
  back := h.recover.symm ▸ h.forth

private theorem lift_reg (h : PassageAt G H F T (base z)) (hz : z.2.2 ≠ 0) :
    CAt 1 (extMap G F) z :=
  (extMap_reg h.from_temp hz h.forth h.det).lower (by decide)

private theorem row (A : Mat 4) : A.tp.mv dtCov = A 0 := funext (A.tp.mv_axis_apply 0)

private theorem speed (h : PassageAt G H F T (base z)) (hz : z.2.2 ≠ 0) :
    0 < (jac F (base z)).mv (velocity G 0 z.1 z.2) 0 := by
  have d := h.time
  rw [row] at d
  have ht := h.from_temp.temporal
  have p : 0 < velocity G 0 z.1 z.2 0 := vel_pos ht ((radicand_zero_pos ht).mpr hz)
  exact ht.isTime_iff.mp d _ (future_vel ht le_rfl _)
    (fun e => p.ne' (congrFun e 0))

private theorem both (h : PassageAt G H F T (base z)) (hz : z.2.2 ≠ 0) :
    (extMap G F z).2.2 ≠ 0 ∧ extMap H T (extMap G F z) = z := by
  obtain ⟨hn, hm, _⟩ := extMap_kin h.from_temp.temporal hz h.to_temp.temporal h.pull (h.speed hz)
  refine ⟨hn, slot.injective (Prod.ext ?_ ?_)⟩
  · change base _ = base z
    rw [base_ext, base_ext, h.recover]
  · let y := extMap G F z
    change X.tail ((jac T (base y)).inv.tp.mv (Ray.momentum H 0 y.1 y.2)) = _
    have by' : base y = F (base z) := base_ext ..
    rw [by', h.inverse, Mat.inv_inv h.det]
    exact congrArg X.tail hm

end PassageAt

/-! ### Fix the stage -/

/-- Metric and choice of cylinder. Goodness and periodicity on both sides. -/
structure Stage where
  g : GField
  s : Side
  L : ℝ
  pos : 0 < L
  good : Cyl.Good 2 (toPair g)
  per : ∀ s', Periodic (toPair g s') L

namespace Stage

variable (A : Stage) {x : X 4} {z : Port}

/-- Rescaled metric in the cylinder, periodic. -/
abbrev G := toPair A.g A.s

/-- Physical metric there, related to `g` purely by coordinate change. -/
abbrev P := phys ell (toPair A.g) A.s

/-- Cylinder vector field. -/
def field (z : Port) : Port := (1, rhs A.G 0 z.1 z.2)

/-- Chart map on phase. -/
def shift (z : Port) : RayPt := slot (extMap A.P (pun A.s) z)

theorem shift_base (z : Port) : (A.shift z).1 = pun A.s (base z) := base_ext ..

/-- Open extension past the rim of the tube where the same
coordinate and time properties hold. -/
def region := {x | x ∈ chart ∧ TemporalAt 2 A.P x ∧
  IsTime (A.P x) dtCov ((jac (pun A.s) x).tp.mv dtCov)}

/-- Rate of change of Red's clock along a cylinder trajectory. -/
def pace (z : Port) :=
  (jac (pun A.s) (base z)).mv (base (A.field z)) 0 / len (pun A.s (base z))

theorem tube_in : tube 1 ⊆ A.region := by
  intro x hx
  refine ⟨tube_subset_chart hx,
    (A.good.phys (ell_good 2 1)).good A.s x hx, ?_⟩
  rw [PassageAt.row]
  exact (isTime_smul (exp_pos _)).mpr (pun_isTime A.good A.s hx)

theorem open_region : IsOpen A.region := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, ht, h⟩
  have c : ContinuousAt
      (fun y => (A.P y, (dtCov : X 4), (jac (pun A.s) y).tp.mv dtCov)) x :=
    ht.smooth.continuousAt.prodMk (continuousAt_const.prodMk
      (((jac_reg (k := 1) (pun_cAt A.s _ x)).tp.mv contDiffAt_const).continuousAt))
  filter_upwards [isOpen_chart.mem_nhds hx, ht.eventually (by decide),
    c.eventually h.eventually] with y hy ht h
  exact ⟨hy, ht, h⟩

private theorem pass (hx : x ∈ A.region) :
    PassageAt A.P A.g (pun A.s) (unpun A.s) x := by
  refine ⟨hx.2.1, temporal_of_good A.good (pun_ne_zero _ _),
    congrFun (phys_toPair ..) x, pun_det A.s hx.1, hx.2.2, unpun_pun A.s hx.1,
    (Mat.inv_eq_left_inv ?_).symm, pun_cAt A.s _ _, unpun_cAt A.s _ hx.1⟩
  rw [← jac_comp (unpun_cAt A.s 1 hx.1).diff1 (pun_cAt A.s 1 x).diff1, ← jac_id x]
  apply jac_congr
  filter_upwards [isOpen_chart.mem_nhds hx.1] with z hz; exact unpun_pun A.s hz

abbrev valid (z : Port) := base z ∈ A.region ∧ z.2.2 ≠ 0

theorem ok (h : z ∈ band) : A.valid z := ⟨A.tube_in h.1, h.2⟩

theorem shift_reg (hz : A.valid z) : CAt 1 A.shift z :=
  slot.contDiff.contDiffAt.comp _ ((A.pass hz.1).lift_reg hz.2)

theorem shift_rays (hz : A.valid z) : A.shift z ∈ rays :=
  ⟨by rw [A.shift_base]; exact pun_ne_zero _ _, ((A.pass hz.1).both hz.2).1⟩

theorem onto {y : RayPt} (hy : y ∈ rays)
    (e : y.1 ∈ pun A.s '' tube 1) : ∃ z ∈ band, A.shift z = y := by
  obtain ⟨x, hx, e⟩ := e
  let w := slot.symm y
  have bw : base w = pun A.s x := (X.cons_tail _).trans e.symm
  have h := (A.pass (A.tube_in hx)).reverse
  rw [← bw] at h
  obtain ⟨hn, he⟩ := h.both (z := w) hy.2
  refine ⟨_, ⟨?_, hn⟩, (congrArg slot he).trans (slot.apply_symm_apply y)⟩
  rw [base_ext, bw, unpun_pun A.s (tube_subset_chart hx)]
  exact hx

theorem base_reg (z : Port) (k : ℕ∞) : CAt k base z :=
  (event_reg z.1 z.2).lower le_top

theorem shift_bij (hz : A.valid z) : Function.Bijective (fderiv ℝ A.shift z) := by
  let f := extMap A.P (pun A.s)
  let g := extMap A.g (unpun A.s)
  have p := A.pass hz.1
  have cf : DifferentiableAt ℝ f z := (p.lift_reg hz.2).diff1
  have ebase : base (f z) = pun A.s (base z) := base_ext ..
  have r := p.reverse
  rw [← ebase] at r
  have cg : DifferentiableAt ℝ g (f z) := (r.lift_reg (p.both hz.2).1).diff1
  have e : g ∘ f =ᶠ[𝓝 z] id := by
    filter_upwards [(base_reg z 1).continuousAt.eventually (A.open_region.mem_nhds hz.1),
      near_momentum hz.2] with w hw hn
    exact ((A.pass hw).both hn).2
  have hi := tangent_left cf cg e
  have hs : Function.Surjective (fderiv ℝ f z) :=
    LinearMap.surjective_of_injective (f := (fderiv ℝ f z).toLinearMap) hi.injective
  change Function.Bijective (fderiv ℝ (slot ∘ f) z)
  rw [fderiv_comp _ slot.differentiableAt cf, slot.fderiv]
  exact slot.bijective.comp ⟨hi.injective, hs⟩

private theorem field_eq : A.field = fun z => (1, rhs A.P 0 z.1 z.2) := by
  funext z
  refine Prod.ext rfl ?_
  let a := fun x => exp (2 * ell A.s x)
  have e := rhs_conf (G := A.G) (μ := 0) (t := z.1) (z := z.2) (a := a)
    (Eventually.of_forall fun _ => exp_pos _)
  rw [mul_zero] at e
  exact e.symm

private theorem goodP (hz : A.valid z) : Ray.Good A.P 0 z.1 z.2 :=
  ⟨hz.1.2.1, contDiffAt_const, (radicand_zero_pos hz.1.2.1.temporal).mpr hz.2⟩

theorem field_reg (hz : A.valid z) : CAt 1 A.field z := by
  rw [A.field_eq]
  exact contDiffAt_const.prodMk (A.goodP hz).reg_rhs

theorem pace_pos (hz : A.valid z) : 0 < A.pace z := by
  have g := A.goodP hz
  refine div_pos ?_ (len_pos.mpr (pun_ne_zero _ _))
  have e : base (A.field z) = tick A.P 0 z.1 z.2 • velocity A.P 0 z.1 z.2 := by
    rw [A.field_eq]; exact g.base
  rw [e, Mat.mv_smul]
  exact mul_pos g.tick_pos ((A.pass hz.1).speed hz.2)

theorem pace_reg (hz : A.valid z) : CAt 1 A.pace z := by
  have d := base_reg z 1
  have ne := pun_ne_zero A.s (base z)
  have jac := (jac_reg (pun_cAt A.s _ _)).chain d
  have v := jac.mv ((base_reg _ 1).chain (A.field_reg hz))
  have den := (contDiffAt_len ne).comp z ((pun_cAt A.s 1 _).chain d)
  exact ((contDiffAt_apply ℝ ℝ 0 _).comp _ v).div den (len_pos.mpr ne).ne'

private theorem slot_field (w : Port) (c : ℝ) :
    slot (c, c • rhs A.g 0 w.1 w.2) =
      c • wind A.g (slot w).1 (slot w).2 := by
  have e : (c, c • rhs A.g 0 w.1 w.2) = c • ((1 : ℝ), rhs A.g 0 w.1 w.2) :=
    Prod.ext (mul_one c).symm rfl
  rw [e, map_smul]; rfl

/-- The conjugacy of the vector fields modulo `pace`. -/
theorem d_shift (hz : A.valid z) :
    fderiv ℝ A.shift z (A.field z) = A.pace z • rayField A.g (A.shift z) := by
  have p := A.pass hz.1
  have d := extMap_rhs (A.goodP hz) (pun_cAt A.s _ _) p.to_temp p.pull
    (congrArg (fun f => fderiv ℝ f (base z)) (phys_toPair ..)) (p.speed hz.2)
  rw [rayField, smul_smul, A.shift_base, pace,
    div_mul_cancel₀ _ (len_pos.mpr (pun_ne_zero _ _)).ne', A.field_eq]
  change fderiv ℝ (slot ∘ extMap A.P (pun A.s)) z _ = _
  rw [fderiv_comp _ slot.differentiableAt (p.lift_reg hz.2).diff1, slot.fderiv,
    ContinuousLinearMap.comp_apply, d]
  exact A.slot_field (extMap A.P (pun A.s) z) _

end Stage

/-! ### Cylinder width

Use the norm of the variation in normalized variables, including log
frequency. This will make transfer of direction differential bounds
to full phase tangent bounds especially simple (`ChartRay`).
-/

def picture (z : Port) : ℝ × Port := (log (freq z.2), z.1, dir z.2)

/-- Our cylinder counterpart of `Red.width`. -/
def breadth (z v : Port) := ‖fderiv ℝ picture z v‖

theorem picture_reg {z : Port} (hz : z.2.2 ≠ 0) : CAt 1 picture z := by
  have f : CAt 1 (fun z : Port => freq z.2) z :=
    ((freq_reg hz).lower le_top).chain contDiffAt_id.snd
  exact (f.log (freq_pos.mpr hz).ne').prodMk (contDiffAt_id.fst.prodMk
    (((dir_reg hz).lower le_top).chain contDiffAt_id.snd))

theorem breadth_pos {z v : Port} (hz : z.2.2 ≠ 0) (hv : v ≠ 0) : 0 < breadth z v := by
  let g (y : ℝ × Port) : Port := (y.2.1, dil (exp y.1) y.2.2)
  have c : CAt 1 g (picture z) :=
    contDiffAt_id.snd.fst.prodMk (((dil_reg _ _).lower le_top).chain
      (f := fun y : ℝ × Port => (exp y.1, y.2.2))
      (contDiffAt_id.fst.exp.prodMk contDiffAt_id.snd.snd))
  have e : g ∘ picture =ᶠ[𝓝 z] id := by
    filter_upwards [near_momentum hz] with w hw
    simp only [Function.comp_apply, picture, g, exp_log (freq_pos.mpr hw), dil_dir, id_eq]
  have inj := (tangent_left (picture_reg hz).diff1 c.diff1 e).injective
  exact norm_pos_iff.mpr ((inj.ne_iff' (map_zero _)).mpr hv)

/-! ### Echo and frequency rescaling -/

open Red.RaySizes

private def drop (c : ℝ) : Port →L[ℝ] Port :=
  (ContinuousLinearMap.id ℝ _).prodMap
    ((ContinuousLinearMap.id ℝ _).prodMap (c • ContinuousLinearMap.id ℝ _))

variable {z : Port} {c d : ℝ}

private def tune (d c : ℝ) (z : Port) : Port := (z.1 + d, dil c z.2)

private theorem tune_der (d c : ℝ) (z : Port) : HasFDerivAt (tune d c) (drop c) z := by
  have e : tune d c = fun w => drop c w + (d, 0) :=
    funext fun w => Prod.ext rfl (add_zero (dil c w.2)).symm
  rw [e]
  exact (drop c).hasFDerivAt.add_const _

private theorem tune_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Port → E}
    (h : CAt 1 f (tune d c z)) (e : f ∘ tune d c =ᶠ[𝓝 z] g) (v : Port) :
    fderiv ℝ f (tune d c z) (drop c v) = fderiv ℝ g z v := by
  rw [← e.fderiv_eq, fderiv_comp _ h.diff1 (tune_der ..).differentiableAt,
    (tune_der ..).fderiv, ContinuousLinearMap.comp_apply]

private theorem breadth_tune (hc : 0 < c) (hz : z.2.2 ≠ 0)
    (hw : (tune d c z).2.2 ≠ 0) (v : Port) :
    breadth (tune d c z) (drop c v) = breadth z v := by
  have e : picture ∘ tune d c =ᶠ[𝓝 z] (fun y => picture y + (log c, d, 0)) := by
    filter_upwards [near_momentum hz] with w n
    simp only [Function.comp_apply, picture, tune, freq_dil hc.le, dir_dil hc,
      log_mul hc.ne' (freq_pos.mpr n).ne', add_comm (log c), Prod.mk_add_mk, add_zero]
  rw [breadth, tune_comp (picture_reg hw) e, fderiv_add_const, breadth]

private theorem base_tune (s : Side) (d c : ℝ) (z : Port) :
    base (tune d c z) = echo s (-(s.sign * d)) (base z) := by
  refine X.ext_tail ?_ ?_
  · rw [echo_time, mul_neg, s.sign_cancel, sub_neg_eq_add]; rfl
  · rw [echo_tail]; rfl

namespace Stage

variable (A : Stage)

private theorem field_tune (hp : Periodic A.G d) (hc : 0 < c) (z : Port) :
    A.field (tune d c z) = drop c (A.field z) := by
  refine Prod.ext rfl ?_
  change rhs A.G 0 (z.1 + d) (dil c z.2) = dil c (rhs A.G 0 z.1 z.2)
  rw [hp.rhs, rhs_dil _ hc]

private theorem pace_tune (hp : Periodic A.G d) (hc : 0 < c) (z : Port) :
    A.pace (tune d c z) = A.pace z := by
  rw [pace, A.field_tune hp hc, base_tune A.s,
    jac_pun_echo, pun_echo, Mat.smul_mv, Pi.smul_apply, smul_eq_mul,
    len_smul, abs_of_pos (exp_pos _), mul_div_mul_left _ _ (exp_pos _).ne']
  rfl

private theorem shift_two (z : Port) :
    (A.shift z).2 = X.tail ((jac (pun A.s) (base z)).inv.tp.mv
      (cov (A.G (base z)) 0 z.2.2)) := by
  change X.tail ((jac (pun A.s) (base z)).inv.tp.mv (cov (A.P (base z)) 0 z.2.2)) = _
  rw [P, phys, cov_conf _ _ (exp_pos _), mul_zero]

private theorem shift_tune (hp : Periodic A.G d) (hc : 0 < c) (z : Port) :
    A.shift (tune d c z) = resize (exp (A.s.sign * d)) (c / exp (A.s.sign * d)) (A.shift z) := by
  refine Prod.ext ?_ ?_
  · change (A.shift _).1 = exp (A.s.sign * d) • (A.shift z).1
    rw [shift_base, shift_base, base_tune A.s, pun_echo, neg_neg]
  · change (A.shift _).2 = (c / exp (A.s.sign * d)) • (A.shift z).2
    have ep : A.G (base (tune d c z)) = A.G (base z) := hp.cons z.1 _
    have ec : cov (A.G (base z)) 0 (tune d c z).2.2 = c • cov (A.G (base z)) 0 z.2.2 := by
      simpa only [tune, dil, mul_zero] using cov_dil (A.G (base z)) 0 hc.le z.2.2
    rw [A.shift_two, A.shift_two, ep, ec, base_tune A.s, jac_pun_echo, neg_neg,
      Mat.inv_smul, Mat.tp_smul, Mat.smul_mv, Mat.mv_smul,
      smul_smul, X.tail_smul, div_eq_inv_mul]

/-! ### Comparison constants

We need bounds for the chart change on the entire band, including
comparison of tangent norms. All estimates respect tuning: echo by a
time translation and dilate momentum, acting on the tangent as `drop`
(the picture just undergoes a translation). Hence compactness suffices:
restrict to one strip and unit frequencies.
-/

def unitScale (z : Port) := exp (A.s.sign * z.1)

/-- Global-coordinate width pulled back to the cylinder. -/
def shiftWidth (z v : Port) := width (A.shift z) (fderiv ℝ A.shift z v)

/-- Uniform equivalence constants at a point. They will not depend on
the trajectory or how long it runs. -/
structure Prices (K : ℝ) (z : Port) : Prop where
  pace : 1 ≤ K * A.pace z
  size₁ : len (A.shift z).1 ≤ K * A.unitScale z
  size₂ : A.unitScale z ≤ K * len (A.shift z).1
  freq₁ : rayFreq (A.shift z) ≤ K * freq z.2
  freq₂ : freq z.2 ≤ K * rayFreq (A.shift z)
  /-- Bounds the punctured-space vector field, via `d_shift`. -/
  field : A.shiftWidth z (A.field z) ≤ K * A.pace z
  paceDer (v : Port) : |fderiv ℝ A.pace z v| ≤ K * breadth z v
  width₁ (v : Port) : A.shiftWidth z v ≤ K * breadth z v
  width₂ (v : Port) : breadth z v ≤ K * A.shiftWidth z v

private theorem untune_aux {x y K c : ℝ} (hc : 0 < c) (h : c * x ≤ K * (c * y)) :
    x ≤ K * y := by rwa [mul_left_comm K, mul_le_mul_iff_right₀ hc] at h

/-- Reduce to a compact slice by echo and frequency rescaling. -/
private theorem untune (hp : Periodic A.G d) (hc : 0 < c)
    (hz : A.valid z) (hw : A.valid (tune d c z))
    {K : ℝ} (h : A.Prices K (tune d c z)) : A.Prices K z := by
  let w := tune d c z
  let a := exp (A.s.sign * d)
  have ha : 0 < a := exp_pos _
  have hb := div_pos hc ha
  have e : A.shift w = resize a (c / a) (A.shift z) := A.shift_tune hp hc z
  -- Tangent costs invariant under tuning.
  have shiftWidth' (v : Port) : A.shiftWidth w (drop c v) = A.shiftWidth z v := by
    have e' : A.shift ∘ tune d c = resize a (c / a) ∘ A.shift := funext (A.shift_tune hp hc)
    rw [shiftWidth, e]
    unfold w
    rw [tune_comp (A.shift_reg hw) (EventuallyEq.of_eq e'),
      fderiv_comp _ (resize ..).differentiableAt (A.shift_reg hz).diff1,
      (resize ..).fderiv, ContinuousLinearMap.comp_apply, width_resize ha hb, shiftWidth]
  have breadth' := breadth_tune hc hz.2 hw.2
  have pd (v : Port) : fderiv ℝ A.pace w (drop c v) = fderiv ℝ A.pace z v :=
    tune_comp (A.pace_reg hw) (.of_forall (A.pace_tune hp hc)) v
  -- Matching factors for pointwise comparisons.
  have f : freq w.2 = c * freq z.2 := freq_dil hc.le _
  have l : len (A.shift w).1 = a * len (A.shift z).1 := by
    simp only [e, resize_eq, len_smul, abs_of_pos ha]
  have u : A.unitScale w = a * A.unitScale z := by
    change exp (A.s.sign * (z.1 + d)) = _
    rw [add_comm, mul_add, exp_add]; rfl
  have rf : rayFreq (A.shift w) = c * rayFreq (A.shift z) := by
    rw [e, rayFreq_resize ha hb, mul_div_cancel₀ _ ha.ne']
  -- Therefore the same prices suffice.
  change A.Prices K w at h
  constructor
  · rw [← A.pace_tune hp hc]; exact h.pace
  · apply untune_aux ha; rw [← l, ← u]; exact h.size₁
  · apply untune_aux ha; rw [← l, ← u]; exact h.size₂
  · apply untune_aux hc; rw [← rf, ← f]; exact h.freq₁
  · apply untune_aux hc; rw [← rf, ← f]; exact h.freq₂
  · rw [← shiftWidth', ← A.field_tune hp hc, ← A.pace_tune hp hc]; exact h.field
  · intro v; rw [← pd, ← breadth']; exact h.paceDer _
  · intro v; rw [← shiftWidth', ← breadth']; exact h.width₁ _
  · intro v; rw [← shiftWidth', ← breadth']; exact h.width₂ _

/-! ### Comparisons on compact slices, and conclusion -/

private theorem compact_cost {X : Type} [TopologicalSpace X] {S : Set X}
    (h : IsCompact S) {f g : X → ℝ}
    (hf : ∀ x ∈ S, ContinuousAt f x) (hg : ∀ x ∈ S, ContinuousAt g x)
    (hp : ∀ x ∈ S, 0 < g x) : ∀ᶠ K : ℝ in atTop, ∀ x ∈ S, f x ≤ K * g x := by
  have c : ContinuousOn (fun x => f x / g x) S :=
    fun x hx => ((hf x hx).div (hg x hx) (hp x hx).ne').continuousWithinAt
  obtain ⟨B, hB⟩ := (h.image_of_continuousOn c).bddAbove
  exact (eventually_ge_atTop B).mono fun _ hk x hx =>
    (div_le_iff₀ (hp x hx)).mp ((hB (mem_image_of_mem _ hx)).trans hk)

open scoped Pointwise in
private theorem compact_tangent {S : Set Port} (h : IsCompact S)
    {f g : Port → Port → ℝ}
    (hf : ∀ z ∈ S, ∀ v, ContinuousAt (Function.uncurry f) (z, v))
    (hg : ∀ z ∈ S, ∀ v, ContinuousAt (Function.uncurry g) (z, v))
    (hp : ∀ z ∈ S, ∀ v, v ≠ 0 → 0 < g z v)
    (ha : ∀ z v (r : ℝ), f z (r • v) = |r| * f z v)
    (hb : ∀ z v (r : ℝ), g z (r • v) = |r| * g z v) :
    ∀ᶠ K : ℝ in atTop, ∀ z ∈ S, ∀ v, f z v ≤ K * g z v := by
  refine (compact_cost (h.prod (isCompact_sphere 0 1))
    (fun _ h => hf _ h.1 _) (fun _ h => hg _ h.1 _)
    (fun _ h => hp _ h.1 _ (ne_zero_of_mem_sphere one_ne_zero ⟨_, h.2⟩))).mono
      fun K hK z hz v => ?_
  have hv : v ∈ ‖v‖ • Metric.sphere (0 : Port) 1 := by
    rw [smul_sphere _ _ zero_le_one, smul_zero, mul_one, norm_norm,
      Metric.mem_sphere, dist_zero_right]
  obtain ⟨w, hw, e⟩ := hv
  rw [← e, ha, hb, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hK (z, w) ⟨hz, hw⟩) (abs_nonneg _)

private theorem tangent_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Port → E} {z : Port} (h : CAt 1 f z) (v : Port) :
    ContinuousAt (fun p : Port × Port => fderiv ℝ f p.1 p.2) (z, v) :=
  ((h.continuousAt_fderiv (by decide)).comp continuousAt_fst).clm_apply continuousAt_snd

private theorem shiftWidth_cont {z : Port} (h : A.valid z) (v : Port) :
    ContinuousAt (Function.uncurry A.shiftWidth) (z, v) := by
  have c := A.shift_reg h
  have s : ContinuousAt (fun p : Port × Port => A.shift p.1) (z, v) :=
    ContinuousAt.comp (x := (z, v)) (f := Prod.fst) c.continuousAt continuousAt_fst
  exact width_cont s (tangent_cont c v) (A.shift_rays h)

private theorem compact_differential {S : Set Port} (h : IsCompact S)
    (hs : ∀ z ∈ S, A.valid z) :
    ∀ᶠ K : ℝ in atTop, ∀ z ∈ S, ∀ v : Port,
      |fderiv ℝ A.pace z v| ≤ K * breadth z v ∧
      A.shiftWidth z v ≤ K * breadth z v ∧
      breadth z v ≤ K * A.shiftWidth z v := by
  have cp : ∀ z ∈ S, ∀ v, ContinuousAt
      (Function.uncurry (fun z v => |fderiv ℝ A.pace z v|)) (z, v) :=
    fun z hz v => (tangent_cont (A.pace_reg (hs z hz)) v).abs
  have cw := fun z hz => A.shiftWidth_cont (hs z hz)
  have pw : ∀ z ∈ S, ∀ v, v ≠ 0 → 0 < A.shiftWidth z v := fun z hz _ hv =>
    width_pos (A.shift_rays (hs z hz)) fun e =>
      hv ((A.shift_bij (hs z hz)).injective (e.trans (map_zero _).symm))
  have sw : ∀ z v (r : ℝ), A.shiftWidth z (r • v) = |r| * A.shiftWidth z v := by
    intros; simp only [shiftWidth, map_smul, width_smul]
  have cn : ∀ z ∈ S, ∀ v, ContinuousAt (Function.uncurry breadth) (z, v) :=
    fun z hz v => (tangent_cont (picture_reg (hs z hz).2) v).norm
  have pn : ∀ z ∈ S, ∀ v, v ≠ 0 → 0 < breadth z v :=
    fun z hz _ => breadth_pos (hs z hz).2
  have sn : ∀ z v (r : ℝ), breadth z (r • v) = |r| * breadth z v := by
    intros; simp only [breadth, map_smul, norm_smul, Real.norm_eq_abs]
  filter_upwards [
    compact_tangent h cp cn pn
      (by intros; simp only [map_smul, smul_eq_mul, abs_mul]) sn,
    compact_tangent h cw cn pn sw sn,
    compact_tangent h cn cw pw sn sw] with K h₁ h₂ h₃ z hz v
  exact ⟨h₁ z hz v, h₂ z hz v, h₃ z hz v⟩

private theorem compact_prices {S : Set Port} (h : IsCompact S)
    (hs : ∀ z ∈ S, A.valid z) :
    ∀ᶠ K : ℝ in atTop, ∀ z ∈ S, A.Prices K z := by
  have cl : ∀ z ∈ S, ContinuousAt (fun z => len (A.shift z).1) z :=
    fun z hz => continuous_len.continuousAt.comp (A.shift_reg (hs z hz)).continuousAt.fst
  have cr : ∀ z ∈ S, ContinuousAt (fun z => rayFreq (A.shift z)) z :=
    fun z hz => continuous_rayFreq.continuousAt.comp (A.shift_reg (hs z hz)).continuousAt
  have cu : ∀ z ∈ S, ContinuousAt A.unitScale z :=
    fun _ _ => continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_fst)
  have co : ∀ z ∈ S, ContinuousAt (fun _ => (1 : ℝ)) z := fun _ _ => continuousAt_const
  have cf : ∀ z ∈ S, ContinuousAt (fun z => freq z.2) z :=
    fun _ _ => continuous_len.continuousAt.comp continuousAt_id.snd.snd
  have cv : ∀ z ∈ S, ContinuousAt (fun z => A.shiftWidth z (A.field z)) z :=
    fun z hz =>
      (A.shiftWidth_cont (hs z hz) _).comp (x := z) (f := fun z => (z, A.field z))
        (continuousAt_id.prodMk (A.field_reg (hs z hz)).continuousAt)
  have cp := fun z hz => (A.pace_reg (hs z hz)).continuousAt
  have pp := fun z hz => A.pace_pos (hs z hz)
  filter_upwards [
    compact_cost h co cp pp,
    compact_cost h cl cu (fun _ _ => exp_pos _),
    compact_cost h cu cl (fun z hz => len_pos.mpr (A.shift_rays (hs z hz)).1),
    compact_cost h cr cf (fun z hz => freq_pos.mpr (hs z hz).2),
    compact_cost h cf cr (fun z hz => rayFreq_pos (A.shift_rays (hs z hz))),
    compact_cost h cv cp pp,
    A.compact_differential h hs] with K p l u r f v d z hz
  exact ⟨p z hz, l z hz, u z hz, r z hz, f z hz, v z hz,
    fun _ => (d z hz _).1, fun _ => (d z hz _).2.1, fun _ => (d z hz _).2.2⟩

/-- Pointwise prices can be paid with one constant throughout the band. -/
theorem prices : ∀ᶠ K : ℝ in atTop, ∀ z ∈ band, A.Prices K z := by
  let S := Icc 0 A.L ×ˢ ball 1 ×ˢ {p : X 3 | len p = 1}
  have hs : IsCompact S :=
    isCompact_Icc.prod ((ball_compact _).prod ((ball_compact 1).of_isClosed_subset
      (isClosed_eq continuous_len continuous_const)
      (fun _ hp => le_of_eq (show len _ = _ from hp))))
  have hf : ∀ z ∈ S, freq z.2 = 1 := fun _ hz => hz.2.2
  have hv : ∀ z ∈ S, A.valid z := fun z hz =>
    A.ok ⟨hz.2.1, freq_pos.mp (by rw [hf z hz]; exact zero_lt_one)⟩
  refine (A.compact_prices hs hv).mono fun K h z hz => ?_
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico A.pos z.1 0
  rw [zero_add, zsmul_eq_mul] at hn
  have hw : tune (n * A.L) (freq z.2)⁻¹ z ∈ S :=
    ⟨⟨hn.1, hn.2.le⟩, hz.1, freq_dir hz.2⟩
  exact A.untune ((A.per A.s).int_mul n) (inv_pos.mpr (freq_pos.mpr hz.2)) (A.ok hz)
    (hv _ hw) (h _ hw)

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartRay
