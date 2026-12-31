module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Zoom.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Zoom.Diamond
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Inlet flux and uniform estimates

* Transfer current conservation to the zoom inlet by affine invariance.
* Derive smooth density through the vertex, with a formula suited to uniform estimates.
* Finish diamond optics given per-packet hypotheses (`patches`).
* Estimates from zoom tile flatness; proof of `API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Zoom

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Stab.Port Stab.Laser Stab.Laser.Ray Stab.Laser.Ray.Local Ultra Stab.Laser.Polar.Reef EAlg
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section Flux

variable {W : Way} {i : UnitID}
local notation "B" => W.basis i
local notation "F" => fleet W i

/-! ## Current transfer -/

/-- Square root of absolute determinant. -/
def volumeOf (g : Mat 4 4) := Real.sqrt |g.det|

lemma volume_pull (g A : Mat 4 4) :
    volumeOf (pull g A) = |A.det| * volumeOf g := by
  simp only [volumeOf, pull, Matrix.det_mul, Matrix.det_transpose, abs_mul]
  rw [mul_comm |A.det|, mul_assoc, ← sq, mul_comm, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (abs_nonneg _)]

lemma volume_eta : volumeOf (eta 4) = 1 := by simp [volumeOf, eta]

lemma volume_cd {g : Mat 4 4} (h : g.det ≠ 0) : ContDiffAt ℝ ∞ volumeOf g :=
  ((contDiffAt_id.matrix_det).abs h).sqrt (abs_ne_zero.mpr h)

namespace Lens

variable (G : Lens W i) {X : V 4}

lemma volume (hx : ‖X‖ < 1) :
    (F).volume X = |(B).det| * W.vol i.origin (W.blow i X) := by
  change volumeOf (W.zoomG i X) = _
  rw [W.zoomG_in i hx.le, volume_pull]
  rfl

variable {l : Label}
include G

lemma div_zero (h : W.On i.origin i l (W.blow i X)) (hx : ‖X‖ < 1) (s : ℝ)
    {J : V 4 → V 4} (he : J =ᶠ[𝓝 X] fun Y => (s • B⁻¹) *ᵥ W.current i.origin (W.blow i Y)) :
    ∑ j, pd j J X j = 0 := by
  let A := matCL 4 4 (s • B⁻¹)
  have vol : ContDiffAt ℝ ∞ (W.vol i.origin) (W.blow i X) :=
    (volume_cd (G.blow_sliced hx).det_ne).comp _ (G.met_cd i.origin).contDiffAt
  have cd : ContDiffAt ℝ ∞ (W.current i.origin) (W.blow i X) :=
    ((((contDiffAt_const.mul (contDiffAt_apply ..)).exp).mul vol).mul
      (G.flux_cd h.lanes)).smul (G.null_cd h.lanes)
  have d := cd.differentiableAt (by decide)
  have db := (W.cd_blow i).differentiable (by decide) X
  have jac (z) : jacmat A z = s • B⁻¹ :=
    (matCL 4 4).injective ((matCL_jacmat A z).trans A.fderiv)
  have hz : (jacmat (W.current i.origin) (W.blow i X)).trace = 0 := G.current_div h.lanes
  change J =ᶠ[𝓝 X] A ∘ (W.current i.origin ∘ W.blow i) at he
  change (jacmat J X).trace = 0
  rw [he.jacmat_eq, jacmat_comp A.differentiableAt (d.comp X db), jac,
    jacmat_comp d db, W.jacmat_blow, ← mul_assoc, Matrix.trace_mul_cycle,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ G.unit]
  simp [hz]

lemma pull_null (hx : ‖X‖ < 1) :
    -((W.zoomG i X)⁻¹ *ᵥ Bᵀ *ᵥ W.k i.origin (W.blow i X)) =
      B⁻¹ *ᵥ W.nullVec i.origin (W.blow i X) := by
  have t : IsUnit (Bᵀ).det := by rw [Matrix.det_transpose]; exact G.unit
  rw [W.zoomG_in i hx.le, pull, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.mulVec_mulVec, mul_assoc, mul_assoc, Matrix.nonsing_inv_mul _ t,
    mul_one, nullVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]

open WJ

variable {p : V 4 → Reduced.Param} {σ : Half}
local notation "q" => W.inlet i p

lemma flux_pull (h : (q).On σ l X) :
    (q).flux X = W.ζ i ^ 2 * W.flux i.origin (W.blow i X) := by
  have e := G.inlet_flux p (G.inlet_relabel p h).1 (G.diamond_blow h.mem)
  rwa [G.zoom_blow G.present] at e

lemma zoomFlux_pos (h : (q).On σ l X) :
    0 < (q).flux X := by
  rw [G.flux_pull h]
  exact mul_pos (pow_pos (G.ζ_pos G.present) _) (G.flux_pos (G.inlet_relabel p h).1.lanes)

variable (wet : W.Wet i p)
include wet

lemma zoomFlux_cd (h : (q).On σ l X) : ContDiffAt ℝ ∞ (q).flux X := by
  exact (contDiffAt_const.mul ((G.flux_cd (G.inlet_relabel p h).1.lanes).comp X
    (W.cd_blow i).contDiffAt)).congr_of_eventuallyEq
      (((G.inlet_core p wet).near_on h).mono fun _ hh => G.flux_pull hh)

lemma current_pull (h : (q).On σ l X) :
    (Real.exp (2 * W.blow i X 0) * Real.sqrt |(Reduced.decode ((q).c.base X)).det| *
      (q).flux X) • (-((Reduced.decode ((q).c.base X))⁻¹ *ᵥ grad ((q).c.φ σ) X)) =
        ((|(B).det| * W.ζ i ^ 2) • B⁻¹) *ᵥ W.current i.origin (W.blow i X) := by
  have hx := G.dia_lt h.mem
  obtain ⟨a, b⟩ := G.inlet_relabel p h
  have k := G.inlet_k p a (G.diamond_blow h.mem)
  rw [b, G.zoom_blow G.present] at k
  rw [← (G.inlet_core p wet).metric h.mem, G.flux_pull h]
  change (_ * (F).volume X * _) • (-((W.zoomG i X)⁻¹ *ᵥ (q).c.k σ X)) = _
  rw [volume hx, k, G.pull_null hx, current, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
  congr 1
  ring

lemma wav (h : (q).On σ l X) :
    Bichar.Wav ((q).c.g X) ((q).c.k σ X) ∧ ContDiffAt ℝ ∞ ((q).c.φ σ) X := by
  have C := G.inlet_core p wet
  let z := (q).c.toChart X
  have hz := C.toChart_mem le_rfl h.mem
  have sd := signed_mem σ hz h.off_axis
  have e : (q).c.image (signed σ z) = X :=
    (congrArg _ (point_signed σ z)).trans (C.right_inv h.mem)
  constructor
  · rw [← e, Cove.k, C.star.grad_φ sd (signed_pos σ h.off_axis)]
    exact C.star.wav sd
  rw [← C.right_inv h.mem]
  exact C.star.φ_cd σ hz h.off_axis

lemma rate [Reduced.PolarAPI] (h : (q).On σ l X) :
    fderiv ℝ (q).flux X ((q).c.velocity σ X) =
      Reduced.ttRate ((q).c.state X) (jCov ((q).c.φ σ) X) * (q).flux X := by
  have C := G.inlet_core p wet
  obtain ⟨w, cd⟩ := G.wav wet h
  have hx := G.dia_lt h.mem
  have d : DifferentiableAt ℝ (fun Y => 2 * W.blow i Y 0) X :=
    ((differentiableAt_apply ..).comp X ((W.cd_blow i).differentiable (by decide) X)).const_mul _
  refine Reduced.ttRate_flux ((C.base_cd h.mem).of_le (by decide)) (cd.of_le (by decide))
    (C.base_good h.mem) w.ne ?_ d ((G.zoomFlux_cd wet h).differentiableAt (by decide))
    (wet.scale hx) ?_
  · change bil ((q).c.lc X).a ((q).c.k σ X) ((q).c.k σ X) = _
    rw [C.psym_eq h.mem, bil, Matrix.smul_mulVec, dotProduct_smul, ← bil, w.null, smul_zero]
  exact G.div_zero (G.inlet_relabel p h).1 hx _ ((C.near_on h).mono fun _ hh => G.current_pull wet hh)

end Lens

/-! ## Density

Adapts the code and argument of `Stab.Laser.Ray.Local.Density` for regularizing the
vertex Jacobian to a different setting of rays and labels here (and with
zoom factors). Use variables `z = (r,s,a₀,a₁)`. Thus the last three
coordinates are the zoom label. There are two factorizations of the
map to physical spacetime:

* `z` → `localPt` (point in chart coordinates), → `event` (zoom), then `blow`;
* `shift` to physical time and label, then `Way.map`.

Take Jacobian determinants. The first map in the first row features
the factor `r²` from the angular columns. The first map in the second
row has a simple triangular Jacobian. Everything here is local to
one single-packet diamond with a single chart.
-/

open Stab.Laser.Ray.Fleet (polar polar_open)
local notation "Q" => W.inlet i 0

namespace Path

abbrev lab := Label.unpack

def start (z : V 4) := (lab z).pnt (z 0)

variable (W i)

def pt (z : V 4) := ((F).cone 0).route (start z)
def localPt (z : V 4) := (pt W i z).point
def event (z : V 4) := (F).image 0 (pt W i z)
def time (z : V 4) := event W i z 0
def phy (z : V 4) := W.blow i (event W i z)
def shift (z : V 4) := (W.relabel i (lab z)).pack (phy W i z 0)

def factor (z : V 4) := ((F).cone 0).factor (pt W i z)

/-- Displacement in local coordinates per unit radius. -/
def rayVec (z : V 4) :=
  tx (1 - z 0 * ((F).cone 0).phaseRem (pt W i z)) (pt W i z).u

def e0 : V 4 := tx 1 0

/-- We study the density defined using the inlet; its auxiliary parameter
does not matter here, so we set that to zero. -/
structure Here (z : V 4) : Prop where
  g : Lens W i
  label : lab z ∈ (Q).labels
  src : start z ∈ (F).spokes
  dst : pt W i z ∈ polar maxT

variable {W i} {z : V 4}

-- Work under the core hypotheses from now on.

namespace Here

variable (h : Here W i z)
include h

lemma relabel : W.relabel i (lab z) ∈ W.labels i :=
  (h.g.relabel_mem h.g.present 0 _).mpr h.label

lemma small : lab z ∈ (F).labels := by
  have e := h.g.small h.relabel
  rwa [h.g.zoomLabel_relabel h.g.present] at e

lemma core : (F).LocalOK := h.g.fleet_ok

lemma fan : (F).FanOK 0 := h.core.star 0

lemma narrow : rad (lab z).2 < 1 := (h.core.narrow h.small).trans (by norm_num)
lemma unit : rad (start z).u = 1 := rad_skyDir h.narrow.le

lemma cd_start : ContDiffAt ℝ ∞ start z :=
  (Label.cd_pnt (z := (lab z, z 0)) h.narrow).comp
    (f := fun z => (lab z, z 0)) z
    (Label.cd_unpack.contDiffAt.prodMk (contDiffAt_apply ..))

lemma cd_pt : ContDiffAt ℝ ∞ (pt W i) z :=
  (h.fan.route_cd h.src).comp z h.cd_start
lemma cd_local : ContDiffAt ℝ ∞ (localPt W i) z :=
  (Pnt.cd_point h.dst.2).comp z h.cd_pt
lemma cd_event : ContDiffAt ℝ ∞ (event W i) z :=
  (h.core.cd_image 0 h.dst).comp z h.cd_pt
lemma cd_time : ContDiffAt ℝ ∞ (time W i) z :=
  (contDiffAt_apply ..).comp z h.cd_event
lemma cd_rayVec : ContDiffAt ℝ ∞ (rayVec W i) z :=
  (contDiffAt_const.sub ((contDiffAt_apply ..).mul
    ((h.fan.phaseRem_cd h.dst).comp z h.cd_pt))).tx h.cd_pt.snd.snd

lemma near : ∀ᶠ w in 𝓝 z, Here W i w := by
  filter_upwards [
    (Label.cd_unpack (m := ∞)).continuous.continuousAt.eventually ((Q).labels_open.mem_nhds h.label),
    h.cd_start.continuousAt.eventually ((F).spokes_open.mem_nhds h.src),
    h.cd_pt.continuousAt.eventually ((polar_open _).mem_nhds h.dst)]
    with w a b c using ⟨h.g, a, b, c⟩

lemma normal : (start z).normal = start z := by rw [Pnt.normal, dir_eq h.unit]
lemma launch : ((F).cone 0).launch (pt W i z) = start z :=
  (h.fan.launch_route h.src h.dst).trans h.normal
lemma radius : (pt W i z).r = z 0 := h.fan.route_r h.src

lemma local_eq :
    localPt W i z = z 1 • e0 + z 0 • rayVec W i z := by
  have ht := h.fan.phase_expansion h.dst
  rw [h.launch, h.radius, show (start z).t = z 1 from rfl] at ht
  have hu : rad (pt W i z).u = 1 := h.fan.route_u h.src
  rw [localPt, Pnt.point, dir_eq hu, h.radius, e0, rayVec, ← tx_smul, ← tx_smul, ← tx_add,
    mul_one, smul_zero, zero_add, ht]
  congr 1
  ring

lemma dia : localPt W i z ∈ Ray.dia Way.maxT := Pnt.point_dia h.dst
lemma diamond : event W i z ∈ (F).diamond 0 Way.maxT := (F).image_mem 0 h.dst

lemma vertex (hr : z 0 = 0) : pt W i z = start z :=
  (h.fan.route_face h.src hr).trans h.normal

omit h in
lemma time_eq : time W i z = (F).clock 0 (pt W i z).t := (F).chart_time 0 (localPt W i z)

lemma diamond_phy : phy W i z ∈ W.diamond i maxT := h.g.diamond_blow h.diamond

lemma event_zoom : W.zoom i (phy W i z) = event W i z := h.g.zoom_blow h.g.present _

lemma lane {σ : Half} (hs : 0 < σ.sign * (pt W i z).r) :
    W.On i.origin i (W.relabel i (lab z)) (phy W i z) ∧
      W.leg i.origin i (W.relabel i (lab z)) (phy W i z 0) = σ := by
  apply (h.g.short_on h.relabel (Lens.short_dia h.diamond_phy)).mp
  rw [h.event_zoom, h.g.zoomLabel_relabel h.g.present]
  apply (h.fan.on_iff h.dst hs h.small).mpr
  rw [h.launch, h.radius]; rfl

lemma on (hr : z 0 ≠ 0) :
    W.On i.origin i (W.relabel i (lab z)) (phy W i z) := by
  obtain ⟨σ, hs⟩ := exists_half (h.radius.trans_ne hr)
  exact (h.lane hs).1

lemma nullVec (hr : z 0 ≠ 0) :
    (F).ℓ 0 (pt W i z) = B⁻¹ *ᵥ W.nullVec i.origin (phy W i z) := by
  obtain ⟨σ, hs⟩ := exists_half (h.radius.trans_ne hr)
  obtain ⟨hx, e⟩ := h.lane hs
  have k := h.g.inlet_k 0 hx h.diamond_phy
  rw [e, h.event_zoom] at k
  rw [Fleet.ℓ, ← h.fan.grad_φ h.dst hs,
    show grad ((F).φ 0 σ) ((F).image 0 (pt W i z)) = _ from k]
  exact h.g.pull_null (h.g.dia_lt h.diamond)

lemma phy_pd (hr : z 0 ≠ 0) :
    pd 0 (phy W i) z =
      W.ζ i • factor W i z • W.nullVec i.origin (phy W i z) := by
  have hd : HasDerivAt (lab z).pack (Pi.single 0 1) (z 0) := by
    rw [← tx_single_zero]
    exact (hasDerivAt_id' _).tx (hasDerivAt_const _ _)
  have he := (h.cd_event.differentiableAt (by decide)).hasFDerivAt
  have he' : HasFDerivAt (event W i) (fderiv ℝ (event W i) z) ((lab z).pack (z 0)) := by
    rw [lab, Label.pack_unpack]; exact he
  have hh := he'.comp_hasDerivAt _ hd
  -- The path is exactly the route from the fixed label.
  simp only [Function.comp_def, event, pt, start, lab, Label.unpack_pack, Label.pack_time] at hh
  have hv : pd 0 (event W i) z = factor W i z • (F).ℓ 0 (pt W i z) :=
    hh.unique (h.fan.route_deriv (q := start z) h.src h.dst)
  change pd 0 (W.blow i ∘ event W i) z = _
  rw [pd_comp ((W.cd_blow i).differentiable (by decide) _) he.differentiableAt,
    ← jacmat_mulVec, W.jacmat_blow, hv, h.nullVec hr, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h.g.unit, Matrix.one_mulVec]

lemma cd_phy : ContDiffAt ℝ ∞ (phy W i) z :=
  (W.cd_blow i).comp_contDiffAt z h.cd_event

lemma cd_shift : ContDiffAt ℝ ∞ (shift W i) z :=
  Label.cd_pack.comp_contDiffAt z
    (((contDiffAt_const.mul Label.cd_unpack.contDiffAt.fst).prodMk
      Label.cd_unpack.contDiffAt.snd).prodMk (contDiffAt_pi.mp h.cd_phy 0))

lemma det_shift (hr : z 0 ≠ 0) :
    (jacmat (shift W i) z).det =
      W.ζ i ^ 2 * (factor W i z * W.nullVec i.origin (phy W i z) 0) := by
  have hd := h.cd_shift.differentiableAt (by decide)
  let d (a : Fin 3) := if a = 0 then W.ζ i else 1
  have he (a : Fin 3) (b : Fin 4) :
      jacmat (shift W i) z a.succ b = if a.succ = b then d a else 0 := by
    have e (w : V 4) : shift W i w a.succ = d a * w a.succ := by
      cases a using Fin.cases with
      | zero => rfl
      | succ a =>
        simp [d, shift, Way.relabel, lab, Label.pack, Label.unpack]
        rfl
    rw [jacmat_apply, ← pd_apply hd]
    simp only [e]
    rw [pd_const_mul, pd_proj, mul_ite, mul_one, mul_zero]
  have hu : (jacmat (shift W i) z).BlockTriangular id := by
    intro a b hb
    change b < a at hb
    cases a using Fin.cases with
    | zero => exact ((Fin.zero_le b).not_gt hb).elim
    | succ a => rw [he, ite_eq_right hb.ne']
  rw [Matrix.det_of_isUpperTriangular hu, Fin.prod_univ_succ]
  rw [jacmat_apply, ← pd_apply hd,
    show (fun w => shift W i w 0) = (fun w => phy W i w 0) from rfl,
    pd_apply (h.cd_phy.differentiableAt (by decide)), h.phy_pd hr]
  simp [he, d]
  ring

lemma inv_phy (hr : z 0 ≠ 0) : W.inv i.origin (phy W i z) = shift W i z := by
  rw [Way.inv, h.g.label_eq (h.on hr)]; rfl

lemma det_event (hr : z 0 ≠ 0) :
    (W.ζ i ^ 2 * (B).det) * (jacmat (event W i) z).det =
      (jacmat (W.map i.origin i) (W.inv i.origin (phy W i z))).det *
        (factor W i z * W.nullVec i.origin (phy W i z) 0) := by
  have he : W.blow i ∘ event W i =ᶠ[𝓝 z] W.map i.origin i ∘ shift W i := by
    filter_upwards [h.near, (continuous_apply _).continuousAt.eventually_ne hr]
      with w h hr
    rw [Function.comp_apply, Function.comp_apply, shift, Way.map_pack]
    exact (h.on hr).eq.symm
  have cd : ContDiffAt ℝ ∞ (W.map i.origin i) (shift W i z) := by
    refine ContDiffAt.comp (g := Function.uncurry (W.place i.origin i)) _ ?_
      (Label.cd_unpack.contDiffAt.prodMk (contDiffAt_apply ..))
    rw [shift, Label.unpack_pack, Label.pack_time]
    exact h.g.place_cd h.g.present h.relabel (h.on hr).after.le
  have e := congrArg Matrix.det he.jacmat_eq
  rw [jacmat_comp ((W.cd_blow i).differentiable (by decide) _)
    (h.cd_event.differentiableAt (by decide)), W.jacmat_blow,
    jacmat_comp (cd.differentiableAt (by decide)) (h.cd_shift.differentiableAt (by decide)),
    Matrix.det_mul, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin, h.det_shift hr] at e
  rw [h.inv_phy hr]
  apply mul_left_cancel₀ (pow_ne_zero 2 (h.g.ζ_pos h.g.present).ne')
  linear_combination e

end Here

/-! ### Scaled matrix -/

def col (v : V 4 → V 4) (z : V 4) (j : Fin 4) : V 4 :=
  if j = 0 then v z + z 0 • pd j v z
  else if j = 1 then e0 + z 0 • pd j v z
  else pd j v z

def mat (v : V 4 → V 4) (z : V 4) : Mat 4 4 :=
  Matrix.of fun a j => col v z j a

def scale (z : V 4) (j : Fin 4) := if j = 0 ∨ j = 1 then (1 : ℝ) else z 0

namespace Here

variable (h : Here W i z)
include h

lemma cd_col (j) : ContDiffAt ℝ ∞ (fun w => col (rayVec W i) w j) z := by
  have hp : ContDiffAt ℝ ∞ (pd j (rayVec W i)) z := h.cd_rayVec.pd j (by simp)
  have hs := (contDiffAt_apply ℝ ℝ 0 z).smul hp
  by_cases h₀ : j = 0
  · simp only [col, ite_eq_left h₀]
    exact h.cd_rayVec.add hs
  by_cases h₁ : j = 1
  · simp only [col, ite_eq_right h₀, ite_eq_left h₁]
    exact contDiffAt_const.add hs
  simp only [col, ite_eq_right h₀, ite_eq_right h₁]
  exact hp

lemma cd_mat : ContDiffAt ℝ ∞ (mat (rayVec W i)) z :=
  contDiffAt_matrix.mpr fun a j => contDiffAt_pi.mp (h.cd_col j) a

lemma pd_local (j) : pd j (localPt W i) z = scale z j • col (rayVec W i) z j := by
  have he : localPt W i =ᶠ[𝓝 z] fun w => w 1 • e0 + w 0 • rayVec W i w :=
    h.near.mono fun _ h => h.local_eq
  have d (a : Fin 4) : DifferentiableAt ℝ (fun w => w a) z := differentiableAt_apply ..
  have dv := h.cd_rayVec.differentiableAt (by decide)
  rw [he.pd_eq, pd_fun_add ((d _).fun_smul (differentiableAt_const e0)) ((d _).fun_smul dv),
      pd_smul_const (d _), pd_fun_smul (d _) dv, pd_proj, pd_proj]
  fin_cases j <;> simp [col, scale]

lemma jac_local :
    jacmat (localPt W i) z = mat (rayVec W i) z * Matrix.diagonal (scale z) := by
  ext a j
  rw [jacmat_apply, h.pd_local, Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal, mul_comm]
  rfl

lemma det_local :
    (jacmat (event W i) z).det =
      ((jacmat ((F).chart 0) (localPt W i z)).det * (mat (rayVec W i) z).det) * z 0 ^ 2 := by
  rw [show event W i = (F).chart 0 ∘ localPt W i from rfl,
    jacmat_comp ((h.core.chart_cd 0 h.dia).differentiableAt (by decide))
      (h.cd_local.differentiableAt (by decide)), h.jac_local,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← mul_assoc]
  simp [Fin.prod_univ_succ, scale, sq]

/-! ### Value at the face -/

lemma vec_vertex (hr : z 0 = 0) : rayVec W i z = tx 1 (skyDir (lab z).2) := by
  rw [rayVec, hr, zero_mul, sub_zero, h.vertex hr]
  rfl

end Here

def straight (z : V 4) : V 4 := tx 1 (skyDir (lab z).2)

lemma straight_cd (h : rad (lab z).2 < 1) : ContDiffAt ℝ ∞ straight z :=
  contDiffAt_const.tx ((cd_skyDir h).comp (f := fun x => (lab x).2) z
    Label.cd_unpack.contDiffAt.snd)

/-- Covers both the face value (exact) and the flat limit. -/
structure Straight (v : V 4 → V 4) (z : V 4) : Prop where
  narrow : rad (lab z).2 < 1
  cd : ContDiffAt ℝ ∞ v z
  slice : ∀ᶠ w in 𝓝 z, w 0 = z 0 → v w = straight w
  radial : z 0 • pd 0 v z = 0
  temporal : z 0 • pd 1 v z = 0

namespace Straight
variable {v : V 4 → V 4} (h : Straight v z)
include h

lemma angular (a : Fin 2) :
    pd a.succ.succ v z =
      tx 0 (fderiv ℝ skyDir (lab z).2 (Pi.single a 1)) := by
  let u := (lab z).2
  let k (v : V 2) := Label.pack ((lab z).1, v) (z 0)
  have ku : k u = z := Label.pack_unpack z
  have hk : HasFDerivAt k _ u :=
    (txCLE 3).hasFDerivAt.comp u ((hasFDerivAt_const ..).prodMk
      ((txCLE 2).hasFDerivAt.comp u ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))))
  have he : v ∘ k =ᶠ[𝓝 u] fun v => tx 1 (skyDir v) := by
    have ht := hk.continuousAt.tendsto
    rw [ku] at ht
    filter_upwards [ht.eventually h.slice] with v hv
    rw [Function.comp_apply, hv rfl, straight]
    simp only [lab, k, Label.unpack_pack]
  have d₁ := (h.cd.differentiableAt (by decide)).hasFDerivAt
  rw [← ku] at d₁
  have d₂ := d₁.comp u hk
  have d₃ := (txCLE 3).hasFDerivAt.comp u ((hasFDerivAt_const (1 : ℝ) u).prodMk
    (((cd_skyDir (n := ∞) h.narrow).differentiableAt (by decide)).hasFDerivAt))
  rw [ku] at d₂
  rw [pd, ← tx_single_succ, ← tx_single_succ]
  exact congrArg (fun A : V 2 →L[ℝ] V 4 => A (Pi.single a 1))
    (d₂.unique (d₃.congr_of_eventuallyEq he))

omit h in
lemma det_cols {d : V 3} (hd : rad d = 1) (hp : 0 < d 2) (A : Mat 4 4)
    (h₀ : ∀ a, A a 0 = tx 1 d a)
    (h₁ : ∀ a, A a 1 = e0 a)
    (h₂ : ∀ a, A a 2 = tx 0 ![1, 0, -d 0 / d 2] a)
    (h₃ : ∀ a, A a 3 = tx 0 ![0, 1, -d 1 / d 2] a) :
    A.det = -(d 2)⁻¹ := by
  rw [Matrix.det_succ_column A 1]
  simp [Fin.sum_univ_succ, h₁, e0]
  have ha : A.submatrix Fin.succ (Fin.succAbove 1) =
      !![d 0, 1, 0; d 1, 0, 1; d 2, -d 0 / d 2, -d 1 / d 2] := by
    ext a j
    fin_cases j
    · exact (h₀ _).trans (by fin_cases a <;> rfl)
    · exact (h₂ _).trans (by fin_cases a <;> rfl)
    · exact (h₃ _).trans (by fin_cases a <;> rfl)
  rw [ha, Matrix.det_fin_three]
  simp
  have hs := rad_sq d
  rw [hd, dotProduct, Fin.sum_univ_three] at hs
  field_simp
  linear_combination -hs

lemma det_mat :
    (mat v z).det = -(skyDir (lab z).2 2)⁻¹ := by
  have ha (j : Fin 2) :
      pd j.succ.succ v z =
        tx 0 ![(Pi.single j 1 : V 2) 0, (Pi.single j 1 : V 2) 1, -(lab z).2 j / skyDir (lab z).2 2] := by
    rw [h.angular, fderiv_skyDir h.narrow, dotProduct_single, mul_one]
  apply det_cols (rad_skyDir h.narrow.le) (skyDir_pos h.narrow)
  · intro a; simp [mat, col, h.radial, h.slice.self_of_nhds rfl, straight]
  · intro a; simp [mat, col, h.temporal]
  · exact congrFun (ha 0)
  · exact congrFun (ha 1)

end Straight

lemma straight_ok (h : rad (lab z).2 < 1) : Straight straight z := by
  have hp (j : Fin 4) (hj : sp (sp (Pi.single j 1)) = 0) : z 0 • pd j straight z = 0 := by
    let g (u : V 2) := tx 1 (skyDir u)
    have dg : ContDiffAt ℝ ∞ g (sp (sp z)) := contDiffAt_const.tx (cd_skyDir h)
    change z 0 • pd j (g ∘ fun w => sp (sp w)) z = 0
    rw [pd_comp (f := fun w => sp (sp w)) (dg.differentiableAt (by decide)) (differentiable_sp z).sp,
      pd_sp_comp (differentiable_sp _), pd_sp, hj, map_zero, smul_zero]
  exact ⟨h, straight_cd h, .of_forall fun _ _ => rfl, hp 0 (by rw [sp_single_zero, sp_zero]),
    hp (Fin.succ 0) (by rw [sp_single_succ, sp_single_zero])⟩

namespace Here
variable (h : Here W i z)
include h

lemma face (hr : z 0 = 0) : Straight (rayVec W i) z :=
  ⟨h.narrow, h.cd_rayVec, h.near.mono fun _ hw e => hw.vec_vertex (e.trans hr),
    by rw [hr, zero_smul], by rw [hr, zero_smul]⟩

lemma local_face (hr : z 0 = 0) : localPt W i z = tx (lab z).1 0 := by
  rw [localPt, Pnt.point, h.radius, hr, zero_smul, h.vertex hr]
  rfl

lemma vol_face (hr : z 0 = 0) :
    (F).volume (event W i z) * |(jacmat ((F).chart 0) (localPt W i z)).det| = 1 := by
  have hu : pull ((F).g (event W i z)) (jacmat ((F).chart 0) (localPt W i z)) = eta 4 := by
    rw [show event W i z = (F).chart 0 (localPt W i z) from rfl, h.local_face hr, Fleet.chart_center]
    exact h.core.chart_ortho 0 _ (h.core.label_time h.small)
  rw [mul_comm, Fleet.volume, ← volumeOf, ← volume_pull, hu, volume_eta]

end Here

/-! ### Density identity -/

variable (W i)

def regularJac (z : V 4) :=
  (jacmat ((F).chart 0) (localPt W i z)).det * (mat (rayVec W i) z).det

def target (z : V 4) :=
  Real.exp (2 * (W.span i * ((F).clock 0 (lab z).1 - time W i z))) * factor W i z

def density (z : V 4) := (Q).density (lab z, z 0)

variable {W i}

namespace Here

variable (h : Here W i z)
include h

lemma positive : 0 < factor W i z := h.fan.factor_pos h.dst

lemma elapsed :
    W.span i * ((F).clock 0 (lab z).1 - time W i z) =
      W.clock i (W.relabel i (lab z)).1 - phy W i z 0 := by
  have e := h.g.launch_time h.relabel
  rw [h.g.zoomLabel_relabel h.g.present] at e
  have m : W.blowTime i ((F).clock 0 (lab z).1) = _ :=
    (congrArg _ e).trans (h.g.blow_zoomTime h.g.present _)
  rw [← m, phy, W.blow_time]
  simp only [blowTime, time]
  ring

lemma null_pos (hr : z 0 ≠ 0) : 0 < W.nullVec i.origin (phy W i z) 0 := by
  simpa [orientation] using h.g.null_pos (h.on hr)

lemma target_exp (hr : z 0 ≠ 0) :
    let x := phy W i z
    target W i z =
      W.flux i.origin x *
        (W.vol i.origin x * W.nullVec i.origin x 0 *
          |(jacmat (W.map i.origin i) (W.inv i.origin x)).det|) *
        factor W i z := by
  have hx := h.on hr
  have p := h.g.flux_pos hx.lanes
  dsimp only
  rw [target, h.elapsed]
  unfold Way.flux at p ⊢
  rw [h.g.index_eq hx, h.g.proper_eq hx, abs_of_pos (h.null_pos hr)] at p ⊢
  dsimp only at p ⊢
  rw [div_mul_cancel₀]
  intro he; rw [he, div_zero] at p; exact lt_irrefl _ p

lemma identity :
    density W i z * ((F).volume (event W i z) * |regularJac W i z|) = target W i z := by
  by_cases hr : z 0 = 0
  · have hu := skyDir_pos h.narrow
    have hf : factor W i z = 1 := h.fan.factor_face h.dst (h.radius.trans hr)
    have ht : time W i z = (F).clock 0 (lab z).1 := by rw [time_eq, h.vertex hr]; rfl
    rw [density, regularJac, target, hr, Inlet.density, ite_eq_left rfl, abs_mul, (h.face hr).det_mat,
      abs_neg, abs_of_pos (inv_pos_of_pos hu), ← mul_assoc ((F).volume _), h.vol_face hr,
      ht, hf, sub_self, mul_zero, mul_zero, Real.exp_zero, one_mul, one_mul, mul_inv_cancel₀ hu.ne']
  · let x := phy W i z
    have hm : W.ζ i ^ 2 * |(B).det| * (|regularJac W i z| * z 0 ^ 2) =
        |(jacmat (W.map i.origin i) (W.inv i.origin x)).det| *
          (factor W i z * W.nullVec i.origin x 0) := by
      have he := congrArg abs (h.det_event hr)
      rw [h.det_local, abs_mul, abs_mul, abs_mul _ (z 0 ^ 2), abs_pow, abs_pow,
        sq_abs, sq_abs, abs_mul (jacmat (W.map _ _) _).det,
        abs_of_pos (mul_pos h.positive (h.null_pos hr))] at he
      exact he
    have hd : density W i z = z 0 ^ 2 * (W.ζ i ^ 2 * W.flux i.origin x) := by
      have e := h.g.inlet_flux 0 (h.on hr) h.diamond_phy
      rw [h.event_zoom] at e
      rw [density, Inlet.density, ite_eq_right hr]
      exact congrArg (z 0 ^ 2 * ·) e
    have hv : (F).volume (event W i z) = |(B).det| * W.vol i.origin x :=
      Lens.volume (h.g.dia_lt h.diamond)
    rw [hd, hv, h.target_exp hr]
    linear_combination (W.vol i.origin x * W.flux i.origin x) * hm

lemma ne : (F).volume (event W i z) * |regularJac W i z| ≠ 0 :=
  right_ne_zero_of_mul (h.identity.trans_ne
    (show 0 < target W i z from mul_pos (Real.exp_pos _) h.positive).ne')

lemma cd_density : ContDiffAt ℝ ∞ (density W i) z := by
  have ht : ContDiffAt ℝ ∞ (target W i) z :=
    (contDiffAt_const.mul (contDiffAt_const.mul
      (((h.core.clock_cd 0 _ (h.core.label_time h.small)).comp
        (f := fun z => (lab z).1) z Label.cd_unpack.contDiffAt.fst).sub h.cd_time))).exp.mul
      ((h.fan.factor_cd h.dst).comp z h.cd_pt)
  have hj : ContDiffAt ℝ ∞ (regularJac W i) z :=
    (((h.core.chart_cd 0 h.dia).jacmat (by simp)).comp z h.cd_local).matrix_det.mul
      h.cd_mat.matrix_det
  have n := h.g.dia_lt h.diamond
  have hv := ((volume_cd (h.g.zoom_sliced n).det_ne).comp _ (h.g.zoom_cd n)).comp z h.cd_event
  refine (ht.div (hv.mul (hj.abs (abs_ne_zero.mp (right_ne_zero_of_mul h.ne))))
    h.ne).congr_of_eventuallyEq ?_
  exact h.near.mono fun _ h => (eq_div_iff h.ne).mpr h.identity

end Here

variable (G : Lens W i) {p : Pnt} {l : Label} (hp : p ∈ polar maxT) (hl : l ∈ (W.inlet i 0).labels)
  (he : ((fleet W i).cone 0).launch p = l.pnt p.r)
include G hp hl he

lemma here : Here W i (l.pack p.r) := by
  have hs : start (l.pack p.r) = ((F).cone 0).launch p := by
    rw [he, start, lab, Label.unpack_pack, Label.pack_time]
  exact {
    g := G
    label := by rw [lab, Label.unpack_pack]; exact hl
    src := by rw [hs]; exact (G.fleet_ok.star 0).launch_mem hp
    dst := by rw [pt, hs, (G.fleet_ok.star 0).route_launch hp]; exact Pnt.normal_mem hp
  }

lemma density_cd : ContDiffAt ℝ ∞ (Q).density (l, p.r) := by
  have h := here G hp hl he
  have hc := h.cd_density.comp (f := fun w : Label × ℝ => w.1.pack w.2) (l, p.r)
    Label.cd_pack.contDiffAt
  simpa only [Function.comp_def, density, lab, Label.unpack_pack, Label.pack_time] using hc

end Path

lemma Lens.fluxOK [Reduced.PolarAPI] (G : Lens W i) {p} (wet : W.Wet i p) :
    (W.inlet i p).FluxOK where
  cd := G.zoomFlux_cd wet
  pos := G.zoomFlux_pos
  rate := G.rate wet
  density_cd := Path.density_cd G

theorem patches [Reduced.PolarAPI] (h : W.Optics) (g : ∀ {i}, W.has i → Lens W i) :
    W.Patches where
  toOptics := h
  diamond_open hi := (g hi).diamond_open
  diamond_tile hi := (g hi).diamond_tile
  diamond_loc hi ht _ := (g hi).diamond_loc ht
  inlet_core hi := (g hi).inlet_core _
  inlet_fluxOK hi := (g hi).fluxOK
  inlet_clock hi _ := (g hi).clock
  inlet_chart hi _ := (g hi).chart
  inlet_toChart hi _ := (g hi).locate
  inlet_diamond hi _ _ ht _ := (g hi).diamond_iff ht
  inlet_hole hi _ _ := (g hi).hole_iff
  inlet_on hi p _ _ := (g hi).inlet_on p
  inlet_phase hx hd p := (g hx.has).inlet_phase p hx hd
  inlet_k hx hd p := (g hx.has).inlet_k p hx hd
  inlet_flux hx hd p := (g hx.has).inlet_flux p hx hd
  diamond_axis hx := (g hx.has).diamond_axis hx
  diamond_segment hx ht hd _ := (g hx.has).diamond_segment hx ht hd
  cone_width hx := (g hx.has).cone_width hx
  cut_iff hx := (g hx.has).cut_iff hx
  away_exterior hx := (g hx.has).away_exterior hx
  seam_stretch hi := (g hi).seam_stretch
  seam_diamond hi := (g hi).seam_diamond
  exterior_leg hx := (g hx.has).exterior_leg hx
  inlet_point hi p := (g hi).inlet_point p
  inlet_seam hi p := (g hi).inlet_seam p
  short_diamond hi _ _ hl ht := ((g hi).short_pair hl ht).1
  short_bound hi _ _ hl ht := ((g hi).short_pair hl ht).2

end Flux

open Way.Uniform (Band Approach)
open Stab.Laser.Polar (TameAt)

/-! ## Inputs to the diamond geometry -/

variable {W : Hy Way} {i : Hy UnitID} {m : ℕ}
local notation "M" => W.zoomModel i

lemma flat (hf : Ev W.Foot) (hi : Ev (W.has i)) (hc : Chalk W i m) :
    Uniform.Flat M (W.w i) m := by
  have g : Ev (Origin W i) := (hf.and hi).mono fun h => ⟨h.1, h.2⟩
  have transfer : ∀ {x : V 4}, ‖x‖ < 0.8 → ‖x‖ < 1 := fun h => h.trans (by norm_num)
  exact {
    pos := g.mono fun g => g.w_pos g.present
    tiny := near_zero_iff.mpr hc.1
    radius := .of_forall rfl
    at_zero := .of_forall rfl
    valid := g.mono Origin.valid
    normalized := g.mono Origin.normalized
    smooth := g.mono fun g x hx => ⟨g.zoom_cd (transfer hx), g.zoom_sliced (transfer hx)⟩
    close := fun x hx => hc.2 x (transfer hx) }

def Cap (T : ℝ) (z : Pnt) : Prop :=
  |z.t| ≤ T ∧ |z.r| ≤ T ∧ rad z.u = 1

lemma Cap.band {T z} (hz : Cap T z) : Band T z :=
  ⟨hz.1, hz.2.1, rad_pos_iff.mp (hz.2.2.symm ▸ one_pos)⟩

lemma cap_limit {T} {z : Hy Pnt} (hz : Ev (Cap T z)) :
    ∃ q, Cap T q ∧ Near (𝓝 q) z := by
  have c : IsCompact {q | Cap T q} := by
    simp only [Cap, abs_le]
    exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_rad_eq 1))
  exact c.exists_near hz

lemma maxT_le : maxT ≤ 0.025 := by norm_num [maxT, L]

lemma lens [Uniform.API] [Bichar.ChangeAPI] (g : Ev W.Optics) (hi : Ev (W.has i))
    (hc : Chalk W i 100) : Ev (Lens W i) := by
  obtain ⟨R, h⟩ := Uniform.API.near_flat (k := 80) (flat (g.mono fun g => g.toFoot) hi hc)
  have ok : Ev (∀ z : Pnt, Cap 0.25 z → |(M).ρ z - 1| ≤ 0.0001) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨q, hq, hx⟩ := cap_limit hz
    have hd : Near (𝓝 1) ((M).ρ z) := by
      rw [← rad_dir hq.band.2.2]
      exact ((h.Y q hq.band).near hx).map_nhds continuous_rad.continuousAt
    exact hd.mem (Metric.closedBall_mem_nhds _ (show (0 : ℝ) < 0.0001 from by norm_num))
  filter_upwards [g, hi, ok, h.ready] with j g hi ok rd
  refine Setup.lens ⟨g, hi, rd _ maxT_le, fun {z} ht hu un => ok z
    ⟨ht.le.trans (maxT_le.trans (by norm_num)), ?_, un⟩⟩
  unfold Model.arrival at hu
  exact abs_le.mpr (by constructor <;> linarith only [abs_lt.mp ht, abs_lt.mp hu, maxT_le])

lemma ev_patches [Uniform.API] [Bichar.ChangeAPI] [Reduced.PolarAPI]
    (g : Ev W.Optics) (hc : ∀ i : Hy UnitID, Ev (W.has i) → Chalk W i 100) : Ev W.Patches :=
  let h : Ev (∀ i, W.has i → Lens W i) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => lens g hi (hc i hi)
  (g.and h).mono fun h => patches h.1 (h.2 _)

/-! ## All-orders setting -/

structure Tone (W : Hy Way) (i : Hy UnitID) (R : Mat 3 3) : Prop where
  lens : Ev (Lens W i)
  flat (m : ℕ) : Uniform.Flat (W.zoomModel i) (W.w i) m
  cone (m : ℕ) : Uniform.Cone (W.zoomModel i) (W.w i) m R

lemma tone [Uniform.API] [Bichar.ChangeAPI] (g : Ev W.Optics) (hi : Ev (W.has i))
    (hc : ∀ m, Chalk W i m) : ∃ R, Tone W i R := by
  have f (m) := flat (g.mono fun g => g.toFoot) hi (hc m)
  obtain ⟨R, hR⟩ := Uniform.API.near_flat (f (0 + 20))
  refine ⟨R, lens g hi (hc 100), f, fun m => ?_⟩
  obtain ⟨S, hS⟩ := Uniform.API.near_flat (f (m + 20))
  exact hS.rotation.unique hR.rotation ▸ hS

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Hy E} {f : Hy (E → F)} {e : E}

abbrev Smooth (f : Hy (E → F)) (g : E → F) (e : E) :=
  TendsCAt ∞ uf @f g e

lemma bounded_jets (hx : Near (𝓝 e) x) (h : ∀ m, ∃ g, Approach m f g e) :
    AllJetAt .base 1 f x := by
  intro m
  obtain ⟨g, hg⟩ := h m
  exact .of_bound (.const (jnorm m g e + 1))
    ((hg.ev_contDiffAt hx (by simp)).and
      (hx.index_pair.ev ((hg.tendsto_jnorm le_rfl).eventually_le_const (lt_add_one _))))

lemma tame (sm : Ev (ContDiffAt ℝ ∞ f x)) (hx : Near (𝓝 e) x)
    (h : ∀ m, ∃ g, Approach m f g e) : TameAt .base f x :=
  ⟨bounded_jets hx h, fun _ => sm⟩

lemma Smooth.approach {g} (h : Smooth f g e) (m) : ∃ g, Approach m f g e :=
  ⟨_, h.of_le (WithTop.coe_le_coe.mpr le_top)⟩

end

variable {R : Mat 3 3}

namespace Tone
variable (G : Tone W i R)
include G

lemma metric {x} (hx : ‖x‖ < 0.8) : Smooth (W.zoomG i) (fun _ => eta 4) x := by
  refine .infty fun m => ?_
  have h := G.flat m
  refine ((tendsCAt_fixed (c := eta 4)).add
    ((tendsCAt_const h.tiny.tendsto).smul (h.close x hx))).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually h.pos] with z hz
    rw [smul_inv_smul₀ hz.ne', add_sub_cancel]
    rfl
  · exact .of_forall fun _ => by simp

lemma chart {x : V 4} (hx : |x 0| ≤ 0.65) :
    Smooth (M).chart (Uniform.rotate R) x :=
  .infty fun m => (G.cone m).chart x hx

end Tone

/-! ## Reef pier bounds

Estimates needed on a smaller patch follow by taking limits.
-/

lemma margin : 15 * L ≤ maxT := by norm_num [maxT, L]

lemma point_limit {x : Hy (V 4)} (hx : Ev (‖x‖ < 0.1)) :
    ∃ X : V 4, Near (𝓝 X) x ∧ ‖X‖ < 0.8 ∧ |X 0| ≤ 0.65 := by
  have h := hx.mono fun h => h.le
  obtain ⟨X, hn⟩ := exists_near_of_norm_le h
  have m := hn.norm.le (.const _) h
  exact ⟨X, hn, m.trans_lt (by norm_num),
    (norm_le_pi_norm X 0).trans (m.trans (by norm_num))⟩

lemma cap_polar {q} (hp : q ∈ Fleet.polar maxT) (hu : rad q.u = 1) :
    Cap 0.025 q := by
  have h := hp.1.le.trans maxT_le
  exact ⟨by linarith only [h, abs_nonneg q.r], by linarith only [h, abs_nonneg q.t], hu⟩

lemma circle_polar {q} (h : q ∈ circle) : q ∈ Fleet.polar maxT :=
  ⟨h.1.1.trans_le margin, h.1.2⟩

lemma circle_cap {q} (h : q ∈ circle) : Cap 0.025 q := cap_polar (circle_polar h) h.2

variable {q : Hy Pnt}

lemma cap_tame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Pnt → E)} (hq : Ev (Cap 0.025 q)) (sm : Ev (ContDiffAt ℝ ∞ f q))
    (h : ∀ m z, Band 0.025 z → ∃ g, Approach m f g z) : TameAt .base f q := by
  obtain ⟨z, hz, hn⟩ := cap_limit hq
  exact tame sm hn fun m => h m z hz.band

namespace Tone
open scoped Ultra.Grow

variable (G : Tone W i R)
include G

lemma sharp (hq : Ev (q ∈ circle)) :
    rad (((M).fan.launch q).u - q.u) ≺ W.w i := by
  have h := ((G.cone 0).sharp q
    (hq.mono fun h => ⟨(circle_cap h).band, h.2⟩)).map_nhds continuous_rad.continuousAt
  simp only [rad_zero, rad_smul, near_zero_iff] at h
  ugrow [h, (G.flat 0).pos]

lemma lower (hq : Ev (q ∈ circle)) : 1 ≲ (M).fan.factor q := by
  obtain ⟨z, hz, hn⟩ := cap_limit (hq.mono circle_cap)
  have m : Near (𝓝 1) ((M).fan.factor q) := ((G.cone 0).factor z hz.band).near hn
  ugrow [(Near.const _).ev_lt m (show 0.5 < (1 : ℝ) from by norm_num)]

variable {p : Hy (V 4 → Reduced.Param)} {x : Hy (V 4)}
local notation "Q" => W.inlet i p

lemma diamond {T : ℝ} (ht : T ≤ maxT) (hx : Ev (x ∈ (Q).c.diamond T)) :
    Ev (‖x‖ < 0.1) :=
  (G.lens.and hx).mono fun h => h.1.diamond_bound' (Cove.diamond_mono _ ht h.2)

lemma base_limit (hx : Ev (x ∈ (Q).c.diamond (15 * L))) :
    TameAt .base (Q).c.base x ∧ ∃ u, Near (𝓝 u) ((Q).c.base x) ∧ Reduced.Good u := by
  have d := G.diamond margin hx
  obtain ⟨X, hn, hb, _⟩ := point_limit d
  have e : ContDiffAt ℝ ∞ Reduced.encode (eta 4) :=
    Reduced.encode_cd contDiffAt_id (by simp [eta])
  have b : Smooth (Q).c.base (fun _ => Reduced.encode (eta 4)) X :=
    (G.metric hb).post e
  refine ⟨tame ?_ hn b.approach, _, b.near hn, Reduced.good_encode (sliced_eta 4)⟩
  exact (G.lens.and d).mono fun h => h.1.base_cd (h.2.trans (by norm_num))

lemma route (c : Ev (Q).c.Core)
    (hq : Ev (|q.t| < 15 * L ∧ 2 * |q.r| < 15 * L ∧ rad q.u = 1)) :
    TameAt .base (Q).c.cone.route q := by
  have hs : Ev (q ∈ (Q).c.spokes) := by
    filter_upwards [hq] with j h
    refine ⟨h.1.trans_le margin, ?_, rad_pos_iff.mp (h.2.2.symm ▸ one_pos)⟩
    change _ < 8 * L
    linarith only [h.2.1, L_pos]
  refine cap_tame ((hs.and hq).mono ?_) ((c.and hs).mono fun h => h.1.star.route_cd h.2)
    (fun m z hz => ⟨_, (G.cone m).route z hz⟩)
  have h : 8 * L ≤ 0.025 := by norm_num [L]
  exact fun _ a => ⟨a.1.1.le.trans maxT_le, a.1.2.1.le.trans h, a.2.2.2⟩

lemma harbor (a : Scale) (wet : Ev (W.Wet i p))
    (hp : ∀ x : Hy (V 4), Ev (‖x‖ < 1) → TameAt .base p x)
    (hs : 1 ≲[a.slim] W.w i) : (Harbor.mk Q L a).Core := by
  have k : Ev (Q).Core := (G.lens.and wet).mono fun h => h.1.inlet_core _ h.2
  have c : Ev (Q).c.Core := k.mono fun k => k.toCore
  have ht : 1 ≲ tw := by ugrow [tw_pos]
  exact ⟨k, {
    eqL := .of_forall rfl
    core := c
    spread_mem := (G.flat 0).pos.and ((G.flat 0).tiny.mem (ge_mem_nhds one_pos))
    spread_slim := hs
    chart h := by
      have hz := h.mono fun h => dia_mono margin h
      obtain ⟨X, hn, _, hb⟩ := point_limit (hz.mono fun h =>
        (dia_small h).trans (by norm_num [maxT, L]))
      exact tame ((c.and hz).mono fun b => b.1.chart_cd b.2) hn (G.chart hb).approach
    toChart h := by
      obtain ⟨X, hn, _, hb⟩ := point_limit (G.diamond margin h)
      exact tame ((c.and h).mono fun b => b.1.toChart_cd (Cove.diamond_mono _ margin b.2))
        hn fun m => ⟨_, (G.cone m).locate X hb⟩
    base h := (G.base_limit h).1
    base_good h := (G.base_limit h).2
    param h := hp _ ((G.diamond margin h).mono fun h => h.trans (by norm_num))
    launch h := cap_tame (h.mono circle_cap)
      ((c.and (h.mono circle_polar)).mono fun b => b.1.star.launch_cd b.2)
      (fun m z hz => ⟨_, (G.cone m).launch z hz⟩)
    k h := cap_tame (h.mono circle_cap)
      ((c.and (h.mono circle_polar)).mono fun b => b.1.star.k_cd b.2)
      (fun m z hz => ⟨_, (G.cone m).wav z hz⟩)
    hes h := cap_tame (h.mono circle_cap)
      ((c.and (h.mono circle_polar)).mono fun b => b.1.star.hes_cd b.2)
      (fun m z hz => (G.cone m).hes z hz)
    factor h := cap_tame (h.mono circle_cap)
      ((c.and (h.mono circle_polar)).mono fun b => b.1.star.factor_cd b.2)
      (fun m z hz => ⟨_, (G.cone m).factor z hz⟩)
    phaseRem h := cap_tame (h.mono circle_cap)
      ((c.and (h.mono circle_polar)).mono fun b => b.1.star.phaseRem_cd b.2)
      (fun m z hz => ⟨_, (G.cone m).phaseRem z hz⟩)
    boxRem h := cap_tame (h.mono circle_cap)
      ((c.and (h.mono circle_polar)).mono fun b => b.1.star.boxRem_cd b.2)
      (fun m z hz => (G.cone m).boxRem z hz)
    sharp h _ := G.sharp h
    factor_lower := G.lower
    route := G.route c
  }, ht⟩

end Tone

/-! ## Density estimate

Use the regular formula. In the limit, the scaled matrix
is invertible by a direct calculation with straight rays.
-/

open Zoom.Path

variable {Z : V 4}

section

variable {f : Hy (V 4 → V 4)} {g : V 4 → V 4}

lemma Smooth.pd (h : Smooth f g Z) (j) : Smooth (pd j f) (pd j g) Z :=
  (h.fderiv_right (by simp)).clm_apply tendsCAt_fixed

lemma Smooth.jac (h : Smooth f g Z) :
    Smooth (jacmat f) (jacmat g) Z :=
  TendsCAt.pi fun a => .pi fun j => (h.pd j).apply a

lemma Smooth.col (h : Smooth f g Z) (j) :
    Smooth (fun y => col f y j) (fun y => col g y j) Z := by
  have hp := h.pd j
  have hs := (tendsCAt_id.apply 0).smul hp
  by_cases h₀ : j = 0
  · simp only [Path.col, ite_eq_left h₀]
    exact h.add hs
  by_cases h₁ : j = 1
  · simp only [Path.col, ite_eq_right h₀, ite_eq_left h₁]
    exact tendsCAt_fixed.add hs
  simp only [Path.col, ite_eq_right h₀, ite_eq_right h₁]
  exact hp

lemma Smooth.mat (h : Smooth f g Z) : Smooth (mat f) (mat g) Z :=
  TendsCAt.pi fun a => .pi fun j => (h.col j).apply a

lemma Smooth.det {f : Hy (V 4 → Mat 4 4)} {g} (h : Smooth f g Z) :
    Smooth (fun y => (f y).det) (fun y => (g y).det) Z :=
  h.post contDiffAt_id.matrix_det

end

lemma cap_of_limit {T} {z} {u : Hy Pnt} (h : Near (𝓝 z) u) (hc : Ev (Cap T u)) :
    Cap T z := by
  obtain ⟨_, hp, e⟩ := cap_limit hc
  exact e.unique h ▸ hp

lemma Tone.chart_det (G : Tone W i R) (hz : |Z 0| ≤ 0.65) :
    (jacmat (Uniform.rotate R) Z).det ≠ 0 := by
  have h := G.cone 1
  have e : Uniform.rotate Rᵀ ∘ Uniform.rotate R = id := by
    funext x
    simp [Uniform.rotate, Matrix.mulVec_mulVec, h.ortho]
  have c := h.chart Z hz
  have l := h.locate (Uniform.rotate R Z) hz
  have j := jacmat_comp (l.contDiffAt.differentiableAt (by simp))
    (c.contDiffAt.differentiableAt (by simp))
  rw [e, jacmat_id] at j
  exact Matrix.det_ne_zero_of_left_inverse j.symm

lemma narrow_open : IsOpen {z | rad (lab z).2 < 1} :=
  isOpen_lt (continuous_rad.comp (Label.cd_unpack (m := ∞)).snd.continuous) continuous_const

namespace Path

lemma start_cd (h : rad (lab Z).2 < 1) : ContDiffAt ℝ ∞ start Z :=
  (Label.cd_pnt (z := (lab Z, Z 0)) h).comp (f := fun z => (lab z, z 0)) Z
    (Label.cd_unpack.contDiffAt.prodMk (contDiffAt_apply ..))

def landing (z : V 4) : Pnt :=
  ((start z).t + (start z).r, (start z).r, dir (start z).u)

def destination (R : Mat 3 3) (z : V 4) : V 4 := Uniform.rotate R (landing z).point

lemma Here.src_cap {W : Way} {i : UnitID} {z} (h : Here W i z) :
    Cap 0.025 (start z) :=
  ⟨h.src.1.le.trans maxT_le, h.src.2.1.le.trans (show 8 * L ≤ 0.025 by norm_num [L]), h.unit⟩

structure Visit (W : Hy Way) (i : Hy UnitID) (R : Mat 3 3) (z : Hy (V 4)) (Z : V 4) :
    Prop extends Tone W i R where
  nearZ : Near (𝓝 Z) z
  here : Ev (Here W i z)

variable {z : Hy (V 4)}

lemma near_visit (h : Ev (Here W i z)) : ∃ Z, Near (𝓝 Z) z := by
  obtain ⟨p, _, hp⟩ := cap_limit (h.mono Here.src_cap)
  have e : Ev (‖(lab z).2‖ ≤ 1) := h.mono fun h => (norm_le_rad _).trans h.narrow.le
  obtain ⟨u, hu⟩ := exists_near_of_norm_le e
  have n : Near (𝓝 ((p.t, u), p.r)) (lab z, z 0) := (hp.fst.prodMk hu).prodMk hp.snd.fst
  exact ⟨_, (n.map_nhds (Label.cd_pack (m := ∞)).continuous.continuousAt).congr
    (.of_forall (Label.pack_unpack _))⟩

namespace Visit
variable (h : Visit W i R z Z)
include h

lemma narrow : rad (lab Z).2 < 1 := by
  have l := h.nearZ.map_nhds (Label.cd_unpack (m := ∞)).continuous.continuousAt
  have e := l.snd.map_nhds continuous_rad.continuousAt
  exact (e.le (.const _) (h.here.mono fun a => (a.core.narrow a.small).le)).trans_lt (by norm_num)

lemma src : Band 0.025 (start Z) :=
  (cap_of_limit (h.nearZ.map_nhds (start_cd h.narrow).continuousAt)
    (h.here.mono Here.src_cap)).band

lemma route : Smooth (pt W i) landing Z :=
  (start_cd h.narrow).tendsCAt.andThen (.infty fun m => (h.cone m).route _ h.src)

lemma dst : Band 0.025 (landing Z) :=
  (cap_of_limit (h.route.near h.nearZ)
    (h.here.mono fun a => cap_polar a.dst (a.fan.route_u a.src))).band

lemma loc : Smooth (localPt W i) (fun y => (landing y).point) Z :=
  h.route.post (Pnt.cd_point h.dst.2.2)

lemma loc_short : |(landing Z).point 0| ≤ 0.65 := h.dst.1.trans (by norm_num)

lemma dest : Smooth (event W i) (destination R) Z := h.loc.andThen (h.chart h.loc_short)

lemma small : ‖destination R Z‖ < 0.8 :=
  ((h.dest.near h.nearZ).norm.le (.const _)
    (h.here.mono fun a => (a.g.diamond_bound' a.diamond).le)).trans_lt (by norm_num)

lemma vec : Smooth (rayVec W i) straight Z := by
  have m : Smooth (fun y => (M).fan.phaseRem (pt W i y)) 0 Z :=
    h.route.andThen (.infty fun k => (h.cone k).phaseRem _ h.dst)
  have b := (tendsCAt_fixed (c := (1 : ℝ))).sub ((tendsCAt_id.apply 0).mul m)
  refine ((b.prodMk h.route.snd.snd).post (contDiffAt_fst.tx contDiffAt_snd)).congr
    (.of_forall fun _ => rfl) ?_
  filter_upwards [narrow_open.mem_nhds h.narrow] with y hy
  change rad (lab y).2 < 1 at hy
  have u : rad (start y).u = 1 := rad_skyDir hy.le
  change tx (1 - y 0 * 0) (dir (start y).u) = _
  rw [mul_zero, sub_zero, dir_eq u]
  rfl

lemma jac : ∃ J, Smooth (regularJac W i) J Z ∧ J Z ≠ 0 := by
  refine ⟨_, (h.loc.andThen (h.chart h.loc_short).jac.det).mul h.vec.mat.det, ?_⟩
  refine mul_ne_zero (h.chart_det h.loc_short) ?_
  rw [(straight_ok h.narrow).det_mat]
  exact neg_ne_zero.mpr (inv_ne_zero (skyDir_pos h.narrow).ne')

lemma target_limit : ∃ g, Smooth (target W i) g Z := by
  have b : Smooth (fun y => (M).clock (lab y).1) (fun y => (lab y).1) Z :=
    Label.cd_unpack.contDiffAt.fst.tendsCAt.andThen (.infty fun k =>
      (h.cone k).clock _ (h.src.1.trans (by norm_num)))
  have f : Smooth (factor W i) 1 Z :=
    h.route.andThen (.infty fun k => (h.cone k).factor _ h.dst)
  obtain ⟨s, _, hn⟩ := isCompact_Icc.exists_near (x := W.span i)
    (h.lens.mono fun a => ⟨(a.span_pos a.present).le, (a.span_small a.present).le⟩)
  have t := (tendsCAt_fixed (c := (2 : ℝ))).mul
    ((tendsCAt_const hn.tendsto).mul (b.sub (h.dest.apply 0)))
  exact ⟨_, (t.post contDiffAt_id.exp).mul f⟩

lemma density_estimate : TameAt .base (density W i) z := by
  obtain ⟨g, t⟩ := h.target_limit
  obtain ⟨J, j, ne⟩ := h.jac
  have v := (h.dest.andThen (h.metric h.small)).post (volume_cd (sliced_eta 4).det_ne)
  have vn : volumeOf (eta 4) ≠ 0 := by rw [volume_eta]; exact one_ne_zero
  have b := t.div (v.mul (j.post (contDiffAt_id.abs ne)))
    (mul_ne_zero vn (abs_ne_zero.mpr ne))
  refine ⟨(bounded_jets h.nearZ (Smooth.approach b)).congr ?_,
    fun _ => h.here.mono Here.cd_density⟩
  exact h.here.mono fun a => a.near.mono fun _ a => (eq_div_iff a.ne).mpr a.identity

lemma inlet (p : Hy (V 4 → Reduced.Param)) :
    TameAt .base (W.inlet i p).density (lab z, z 0) := by
  have n := (h.nearZ.map_nhds (Label.cd_unpack (m := ∞)).continuous.continuousAt).prodMk
    (h.nearZ.apply 0)
  have e : TameAt .base (fun y : Label × ℝ => y.1.pack y.2) (lab z, z 0) :=
    tame (.of_forall Label.cd_pack.contDiffAt) n (fun m => ⟨_, Label.cd_pack.contDiffAt.tendsCAt⟩)
  have u := e.comp_left (h.density_estimate.congr_point (.of_forall (Label.pack_unpack _).symm))
  simp only [density, lab, Label.unpack_pack, Label.pack_time, Prod.mk.eta] at u
  exact u

end Visit
end Path

lemma Tone.charges (G : Tone W i R) : Charges W i where
  harbor a := G.harbor a
  density p {q l} hq hl he := by
    have h : Ev (Here W i (l.pack q.r)) := by
      filter_upwards [G.lens, hq, hl, he] with j g a b e using here g (circle_polar a) b e
    obtain ⟨Z, hn⟩ := near_visit h
    have v : Visit W i R (l.pack q.r) Z := ⟨G, hn, h⟩
    simpa only [lab, Label.unpack_pack, Label.pack_time] using v.inlet p

public theorem api [Uniform.API] [Bichar.ChangeAPI] [Reduced.PolarAPI] : API where
  flat := flat
  patches := ev_patches
  charges g hi hc := by
    obtain ⟨_, t⟩ := tone g hi hc
    exact t.charges

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Way.Zoom.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Zoom
