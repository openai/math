module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.SlabDefs
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Common
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Sym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEVariableIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobEndSym

/-!
# Smooth-leg WKB solver

Second physical slab lemma of EDrop (`solve`). As in Extension, variable `t` often denotes
Z, not coordinate t.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section

open scoped Dominance Est PD Price

open Filter Topology Function Set Ode

/-!
## Transport coefficients and the flow tube of the WKB problem
-/

section
open VacuumCollapse.Extensions
open Gauge
open scoped EstAuto

abbrev Fiber (ι : Type) := ι → ℂ
/-- An amplitude or field on one diagonal. -/
abbrev Row (ι : Type) := X 4 → Fiber ι

variable {ι : Type} [Fintype ι]

open scoped Matrix.Norms.Elementwise in
/-- Real matrix action on complex vectors, packaged as bilinear. -/
def matrix : (ι → ι → ℝ) →L[ℝ] Fiber ι →L[ℝ] Fiber ι :=
  Matrix.mulVecRealCLM.comp Complex.ofRealCLM.toLinearMap.mapMatrix.toContinuousLinearMap

lemma matrix_apply (b) (u : Fiber ι) (i) : matrix b u i = ∑ j, b i j • u j := by
  simp only [Complex.real_smul]
  rfl

/-- Order-zero transport coupling: add scalar Hessian contraction to
the lower-order coefficient matrix contracted with phase gradient. -/
def mode (P : X 4 → Raw ι) (φ : X 4 → ℝ) (y : X 4) : Fiber ι →L[ℝ] Fiber ι :=
  (∑ μ, ∑ ν, (P y).a μ ν * pds [μ, ν] φ y) • ContinuousLinearMap.id ℝ _ +
    ∑ μ, pd μ φ y • matrix ((P y).b μ)

lemma mode_sm {φ : X 4 → ℝ} {y : X 4} {Q : X 4 → Raw ι} (hq : CAt ⊤ Q y) (hφ : CAt ⊤ φ y) :
    CAt ⊤ (mode Q φ) y := by
  unfold mode Raw.a Raw.b
  est

/-- Fixed data of `solve` (not yet trace and source). -/
public structure WaveData (ι : Type) [Fintype ι] where
  s : Scales
  P : ℋ (Pair ι)
  φ : ℋ (X 4 → ℝ)
  z : ℋ ℝ
  width : ℋ ℝ
  late : Prop
  cP : ∀ y : ℋ (X 4), Ev (y ∈ s.med) → Coeffs s P y
  cp : ∀ y : ℋ (X 4), Ev (y ∈ s.med) → Phase s P.a φ y
  cz : Ev (|z| ≤ 0.35)
  cw : Ev (s.r ^ 120 ≤ width ∧ width ≤ s.r ^ 101)

namespace WaveData
variable (d : WaveData ι)

section
variable [Cur]
/-- Diagonal and off-diagonal operators. -/
def A (y : X 4) := (d.P y).1
def off (y : X 4) := (d.P y).2
def V := charVec d.P.a d.φ
/-- Reciprocal Z coefficient of transport. -/
def lapse (y : X 4) := (d.V y 0)⁻¹
/-- Coupling in normalized transport ODE (moved to RHS). -/
def coeff (y : X 4) := (-d.lapse y) • mode d.A d.φ y
def speed (y : X 4) : X 3 := fun i => d.lapse y * d.V y i.succ
def v (t : ℝ) (x : X 3) := d.speed (X.cons t x)
def foot (y : X 4) := flow d.v (y 0) d.z (X.tail y)
def path (x : X 3) (t : ℝ) := X.cons t (flow d.v d.z t x)

/-- Working flow tube through labels of norm < 1.5w.
Here `foot` is the flow backwards to label space, `path` forward; the
extra spatial radius criterion ensures flows exist, but from valid
labels it's automatic by smallness of β. -/
def tube : Set (X 4) :=
  {y | |y 0| < 0.42 ∧ ‖X.tail y‖ < 1.8*d.s.w ∧ ‖d.foot y‖ < 1.5*d.s.w}
end

/-- Working point for all coefficient and velocity estimates. -/
structure Here (y : ℋ (X 4)) : Prop where
  med : Ev (y ∈ d.s.med)

variable {d} {y : ℋ (X 4)}

namespace Here
variable (h : d.Here y)
include h

lemma coeffs : Coeffs d.s d.P y := d.cP _ h.med
lemma ph : Phase d.s d.P.a d.φ y := d.cp _ h.med
lemma pr : Principal d.s d.P.a y := h.coeffs.toPrincipal
lemma pol : Polar d.s d.P.a d.φ y := h.ph.polar h.pr

lemma V_sm : Ev (CAt ⊤ d.V y) := h.pol.char_sm
lemma V_ne : Ev (d.V y 0 ≠ 0) := h.pol.char_ne
lemma V_unit : ordinary.Dom (1 : ℋ ℝ) (d.V y 0) := h.pol.char_unit
lemma V_x (i : Fin 3) : ordinary.Dom (d.V y i.succ) d.s.β := h.pol.char_x i

lemma lapse_sm : Ev (CAt ⊤ d.lapse y) := by
  evt [h.V_sm, h.V_ne] with hs hn
  unfold lapse; est

lemma lapse_bdd : ordinary.Dom (d.lapse y) 1 := by
  dsimp only [lapse]; dominance! only [h.V_unit]

lemma grad_high (ν) : d.s.K.g.Sym ⊤ (pd ν d.φ) y (d.s.cap 4) 1 := h.ph.high.apply ν

lemma V_high : d.s.K.g.Sym ⊤ d.V y (d.s.cap 4) 1 := by
  unfold V charVec
  est [h.pr.high.cost (d.s.cap_up (by decide : 1 ≤ 4)), h.grad_high]

lemma lapse_high : d.s.K.g.Sym ⊤ d.lapse y (d.s.cap 4) 1 := by
  simpa only [inv_one] using! (h.V_high.apply 0).inv (by dominance! only [h.V_unit]) h.V_ne

lemma mixt' (i : Fin 3) : ordinary.Dom (pds [i.succ, 0] d.φ y) 1 :=
  (h.ph.mixt i).congr (h.ph.comm _ _)

lemma Hess_lo (i : Fin 3) (ν) : ordinary.Dom (pds [i.succ, ν] d.φ y) d.s.w⁻¹ := by
  cases ν using Fin.cases with
  | zero => exact (h.mixt' i).trans (by dominance only [d.s.w_small, d.s.w_mag])
  | succ j => exact (h.ph.Hess i j).trans (by dominance only [(d.s.ω_bounds j).2.1])

/-- Coefficient in a spatial row absorbs even the potential 1/w of the
tt Hessian slot (and we also use mixed boundedness here). -/
lemma slot_lo (i j : Fin 3) (ν) :
    ordinary.Dom (d.P.a y j.succ ν * pds [i.succ, ν] d.φ y) 1 := by
  have hai := h.pr.bound j.succ ν
  cases ν using Fin.cases with
  | zero => dominance only [hai, h.mixt' i]
  | succ k =>
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.succ_zero_eq_one]
      dominance! only [h.pr.tx j, h.Hess_lo i 1, d.s.tiny, d.s.w_small]
    | succ k =>
      have hh := h.ph.Hess i k.succ
      simp only [Scales.ω, X.cons_succ] at hh
      dominance only [hh, hai, d.s.tiny, d.s.w_small]

lemma V_pd (i : Fin 3) (μ) {s : ℋ ℝ} (hs : ordinary.Dom (1 : ℋ ℝ) s)
    (hb : ∀ ν, ordinary.Dom (d.P.a y μ ν * pds [i.succ, ν] d.φ y) s) :
    ordinary.Dom (pd i.succ (fun w => d.V w μ) y) s := by
  have hsum : ordinary.Dom (∑ ν, (pd i.succ d.P.a y μ ν * pd ν d.φ y +
      d.P.a y μ ν * pds [i.succ, ν] d.φ y)) s := by
    refine Dom.sum _ fun ν _ => Dom.add ?_ (hb ν)
    dominance only [hs, h.pr.pd_spa i μ ν, h.pol.grad_bound ν]
  apply (hsum.const_mul 2).congr
  evt [h.pr.sm, h.ph.sm] with ha hf
  unfold V charVec
  pdiff
  rfl

lemma lapse_pd (i : Fin 3) : ordinary.Dom (pd i.succ d.lapse y) d.s.w⁻¹ := by
  have hs : ordinary.Dom (1 : ℋ ℝ) d.s.w⁻¹ := by dominance only [d.s.w_small, d.s.w_mag]
  have hd := h.V_pd i 0 hs (fun ν => by dominance! only [h.Hess_lo i ν, h.pr.bound 0 ν])
  have he : Ev (pd i.succ d.lapse y =
      -(d.V y 0)⁻¹ ^2 * pd i.succ (fun w => d.V w 0) y) := by
    evt [h.V_sm, h.V_ne] with hv hn
    unfold lapse
    pdiff
    rw [inv_pow]
  dominance! only [he, hd, h.V_unit]

lemma speed_sm : Ev (CAt ⊤ d.speed y) := by
  evt [h.V_sm, h.lapse_sm] with hv hl
  unfold speed
  est

/-- Spatial derivative of normalized velocity. Differentiating `lapse`
can lose 1/w, absorbed by smallness of `V_x`. -/
lemma speed_pd (i : Fin 3) : ordinary.Dom (pd i.succ d.speed y) 1 := by
  apply Dom.pi
  intro j
  have hd := h.V_pd i j.succ .refl (h.slot_lo i j)
  have hb : ordinary.Dom (pd i.succ d.lapse y * d.V y j.succ +
      d.lapse y * pd i.succ (fun w => d.V w j.succ) y) 1 := by
    dominance only [h.lapse_pd i, h.V_x j, h.lapse_bdd, hd, d.s.tiny, d.s.w_small]
  apply hb.congr
  evt [h.V_sm, h.lapse_sm] with hv hl
  unfold speed
  pdiff
  rfl

lemma speed_high : d.s.K.g.Sym ⊤ d.speed y (d.s.cap 4) 1 := by
  unfold speed
  est [h.V_high, h.lapse_high]

omit h in
lemma slow {t : ℋ ℝ} {x : ℋ (X 3)} (h : d.Here (X.cons t x)) :
    Slow d.s 1 1 (d.s.R^4) d.v t x := by
  constructor
  · evt [h.speed_sm] with hs
    exact hs.chain (x := (t, x)) (f := fun p => X.cons p.1 p.2) (by est)
  · apply Dom.pi
    intro i
    dsimp only [v, speed]
    dominance only [h.lapse_bdd, h.V_x i]
  · apply Dom.fderiv_of_pd
    intro i
    apply (h.speed_pd i).congr
    evt [h.speed_sm] with hs
    exact (pd_slice i (hs.diff le_top)).symm
  · exact h.speed_high.comp (x := (t, x)) (f := fun p => X.cons p.1 p.2)
      (cons_fits (t := Prod.fst) (g := Prod.snd) Fits.id.fst Fits.id.snd)

/-- Each diagonal coefficient × phase Hessian slot bounded. -/
lemma contraction_lo (μ ν) : ordinary.Dom (d.P.a y μ ν * pds [μ, ν] d.φ y) 1 := by
  cases μ using Fin.cases with
  | zero =>
    cases ν using Fin.cases with
    | zero => exact h.ph.zz
    | succ i => dominance! only [h.pr.bound 0 i.succ, h.ph.mixt i]
  | succ i => exact h.slot_lo i i ν

/-- Each contracted Hessian entry costs only a spatial rate over a gradient.
Use this both to estimate the transport coefficient and to bound the
residual from a transport correction. -/
lemma hessians {n : ℕ} (hn : 1 ≤ n)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} (hs : Ev (CAt ⊤ f y)) {B : ℋ ℝ}
    (hf : ∀ μ, d.s.K.g.Sym ⊤ (pd μ f) y (d.s.cap n) B) (μ ν) :
    d.s.K.g.Sym ⊤ (fun w => d.P.a w μ ν • pds [μ, ν] f w) y (d.s.cap n) (B*d.s.R^n) := by
  have ha := ((h.pr.high.cost (d.s.cap_up hn)).apply μ).apply ν
  cases μ using Fin.cases
  case succ i =>
    simpa only [Scales.cap_succ, one_mul] using!
      ha.smul ((hf ν).pd (l := ⊤) i.succ le_top)
  cases ν using Fin.cases
  case succ i =>
    have mix : d.s.K.g.Sym ⊤ (pds [0, i.succ] f) y (d.s.cap n) (B*d.s.R^n) := by
      have hx := (hf 0).pd (l := ⊤) i.succ le_top
      simp only [Scales.cap_succ] at hx
      refine hx.congr ?_
      evt [hs]
      exact ((hs.lower (l := 2) le_top).ev (by simp)).mono (fun _ => pd_comm _ _)
    simpa only [one_mul] using! ha.smul mix
  refine ((h.pr.fast.cost (d.s.cap_up hn)).smul ((hf 0).pd 0 le_top)).mono ?_
  have hR := d.s.cap_up hn (Fin.succ 0)
  simp only [Scales.cap_succ, pow_one] at hR
  simp only [Scales.cap_zero]
  dominance only [hR]

lemma contraction_hi (μ ν) :
    d.s.K.g.Sym ⊤ (fun w => d.P.a w μ ν * pds [μ, ν] d.φ w) y (d.s.cap 4) (d.s.R^4) := by
  simpa only [smul_eq_mul, one_mul] using!
    h.hessians (by decide) h.ph.sm h.grad_high μ ν

lemma A_sm : Ev (CAt ⊤ d.A y) := h.coeffs.all_sm.mono fun hs => hs.fst
lemma A_bdd : ordinary.Dom (d.A y) 1 := h.coeffs.bound
lemma A_high : d.s.K.g.Sym ⊤ d.A y (d.s.cap 4) 1 :=
  h.coeffs.all_high.fst.cost (d.s.cap_up (by decide))

lemma coeff_sm : Ev (CAt ⊤ d.coeff y) := by
  evt [h.A_sm, h.ph.sm, h.lapse_sm] with ha hf hl
  exact hl.neg.smul (mode_sm ha hf)

lemma mode_bdd : ordinary.Dom (mode d.A d.φ y) 1 := by
  have hc (μ ν) : ordinary.Dom ((d.A y).1 μ ν * pds [μ, ν] d.φ y) 1 := h.contraction_lo _ _
  unfold mode Raw.a Raw.b
  have hb (μ) : ordinary.Dom (matrix ((d.A y).2.1 μ)) 1 := Dom.clm (by est [h.A_bdd]) _
  est [h.pol.grad_bound]

lemma coeff_bdd : ordinary.Dom (d.coeff y) 1 := by
  simpa only [mul_one] using! h.lapse_bdd.neg.smul h.mode_bdd

lemma mode_high : d.s.K.g.Sym ⊤ (mode d.A d.φ) y (d.s.cap 4) (d.s.R^4) := by
  have hc (μ ν) : d.s.K.g.Sym ⊤ (fun w => (d.A w).1 μ ν * pds [μ, ν] d.φ w)
      y (d.s.cap 4) (d.s.R^4) := h.contraction_hi _ _
  unfold mode Raw.a Raw.b
  est [h.A_high, h.grad_high, d.s.huge]

lemma coeff_high : d.s.K.g.Sym ⊤ d.coeff y (d.s.cap 4) (d.s.R^4) := by
  simpa only [one_mul] using! h.lapse_high.neg.smul h.mode_high

end Here

/-! Flow tube, with support fixed in initial labels. -/

variable (d)

lemma widths : Ev (0 < d.width ∧ d.width ≤ d.s.w) := by
  evt [d.cw, d.s.sizes, d.s.tiny.2.2.1] with hw hs ht
  unfold Scales.w
  price +logs only [hw, hs.1, ht]

lemma short {v : ℋ (X 3)} (h : ordinary.Dom v d.s.β) :
    Ev (‖v‖ < d.width/10) := by
  have hw : Ev (d.s.r^120 ≤ d.width) := d.cw.mono fun h => h.1
  have hb : Ev (d.s.β ≤ d.s.r^200) := d.s.sizes.mono fun h => h.2.2.1
  dominance only [hw, hb, d.s.tiny, d.s.r_small, h]

lemma trip {r t : ℋ ℝ} {x : ℋ (X 3)}
    (hr : Ev (|r| < 0.42)) (ht : Ev (|t| < 0.42)) (hx : Ev (‖x‖ < 1.8*d.s.w)) :
    Trip d.s 1 (d.s.R^8) d.v r t x := by
  have h (z : ℋ ℝ) (hz : Ev (z ∈ uIcc r t)) (u : ℋ (X 3))
      (hu : Ev (‖u-x‖ ≤ 0.2*d.s.w)) : d.Here (X.cons z u) := by
    constructor
    evt [hz, hr, ht, hx, hu]
    simp only [Scales.med, mem_ofPred_eq, X.cons_zero, X.tail_cons]
    rw [mem_uIcc] at hz
    price! [norm_le_norm_sub_add u x]
  refine flight ?_ (by norm_num) (fun z hz u hu => (h z hz u hu).slow) .refl ?_ ?_ ?_ ?_
  · dominance only [hr, ht]
  all_goals dominance only [d.s.huge]

lemma cz' : Ev (|d.z| < 0.42) := by evt [d.cz] with h; price

structure Tube (y : ℋ (X 4)) : Prop where
  mem : Ev (y ∈ d.tube)

/-- Label x and time t (value of Z) in the tube parametrization. -/
structure Label (x : ℋ (X 3)) (t : ℋ ℝ) : Prop where
  pos : Ev (‖x‖ < 1.5*d.s.w)
  time : Ev (|t| < 0.42)

variable {d}

lemma Tube.of_box (h : Ev (y ∈ d.s.box)) : d.Tube y := by
  have ht : Ev (|y 0| < 0.42) := by evt [h]; price! only [h.1]
  have hx : Ev (‖X.tail y‖ < 1.8*d.s.w) := by evt [h]; price! only [h.2]
  have hm : ordinary.Dom (d.foot y - X.tail y) d.s.β := (d.trip ht d.cz' hx).move
  constructor
  evt [d.short hm, d.widths, h, ht, hx] with hm hw h ht hx
  exact ⟨ht, hx, by price! only [hm, hw, h.2, norm_le_norm_sub_add (d.foot y) (X.tail y)]⟩

namespace Tube
variable (h : d.Tube y)
include h

lemma here : d.Here y := by
  constructor
  evt [h.mem] with hy
  exact ⟨hy.1, by price! only [hy.2.1]⟩

lemma label : d.Label (d.foot y) (y 0) :=
  ⟨h.mem.mono fun h => h.2.2, h.mem.mono fun h => h.1⟩

lemma trip : Trip d.s 1 (d.s.R^8) d.v (y 0) d.z (X.tail y) :=
  d.trip h.label.time d.cz' (h.mem.mono fun h => h.2.1)

lemma hit : Ev (d.path (d.foot y) (y 0) = y) := by
  evt [h.trip.flows] with hf
  rw [path, foot, hf.flow_symm, X.cons_tail]

lemma short : Ev (‖d.foot y - X.tail y‖ < d.width/10) := d.short h.trip.move

lemma foot_sm : Ev (CAt ⊤ d.foot y) := by
  evt [h.trip.sm] with hs
  exact hs.chain (x := y) (f := fun w => (w 0, d.z, X.tail w)) (by est)

lemma foot_fits : d.s.K.g.Fits ⊤ d.foot y (d.s.cap 8) (fun _ => d.s.R^8) :=
  (h.trip.high.comp (x := y) (f := fun w => (w 0, d.z, X.tail w))
    (time_fits.prodMk ((Fits.const _).prodMk tail_fits))).fits_inv

lemma nhds : Ev (∀ᶠ w in 𝓝 y, w ∈ d.tube) := by
  evt [h.foot_sm, h.mem] with hs hy
  exact (((continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds hy.1)).and
    ((X.continuous_tail.norm.continuousAt.eventually (gt_mem_nhds hy.2.1)).and
    (hs.continuousAt.norm.eventually (gt_mem_nhds hy.2.2))))

lemma germ {P : ℋ (X 4 → Prop)} (hp : ∀ w : ℋ (X 4), d.Tube w → Ev (P w)) :
    Ev (∀ᶠ w in 𝓝 y, P w) := by
  have hall : Ev (∀ w ∈ d.tube, P w) :=
    Ev.forall_imp.mpr fun w hw => hp w ⟨hw⟩
  evt [hall, h.nhds] with hall hn
  filter_upwards [hn] with w hw; exact hall _ hw

end Tube

/-- Spatial cost R⁸ in label space, Z cost S. -/
def labelCap (d : WaveData ι) [Cur] : Fin 3 ⊕ Unit → ℝ :=
  Sum.elim (fun _ => d.s.R^8) (fun _ => d.s.S)

namespace Label
variable {x : ℋ (X 3)} {t : ℋ ℝ} (h : d.Label x t)
include h

lemma start : d.Label x d.z := ⟨h.pos, d.cz'⟩

lemma trip : Trip d.s 1 (d.s.R^8) d.v d.z t x := by
  apply d.trip d.cz' h.time
  evt [h.pos] with hx; price

lemma foot : Ev (d.foot (d.path x t) = x) := by
  evt [h.trip.flows] with hf
  simp only [WaveData.foot, path, X.cons_zero, X.tail_cons, hf.flow_symm]

lemma tube : d.Tube (d.path x t) := by
  constructor
  evt [h.pos, h.time, h.foot, d.short h.trip.move, d.widths] with hx ht hf hm hw
  refine ⟨ht, ?_, by rw [hf]; exact hx⟩
  simp only [path, X.tail_cons]
  exact lt_of_le_of_lt (norm_le_norm_sub_add _ x) (by price! only [hm, hw, hx])

lemma path_sm : Ev (CAt ⊤ (uncurry d.path) (x, t)) := by
  evt [h.trip.sm] with hs
  have hs' := hs.chain (x := (x, t)) (f := fun p => (d.z, p.2, p.1)) (by est)
  unfold uncurry path
  est

lemma end_fits : d.s.K.g.Fits ⊤ (fun p => flow d.v d.z p.2 p.1) (x, t) d.labelCap
    (fun _ => d.s.R^8) := by
  have hi : d.s.K.g.Fits ⊤ (fun p => p) (x, t) d.labelCap
      (Sum.elim (fun _ => d.s.R^8) (fun _ => d.s.S)) := Fits.id
  exact (h.trip.high.comp (x := (x, t)) (f := fun p => (d.z, p.2, p.1))
    ((Fits.const _).prodMk (hi.snd.prodMk hi.fst))).fits_inv

lemma path_fits : d.s.K.g.Fits ⊤ (uncurry d.path) (x, t) d.labelCap (d.s.cap 8) :=
  cons_fits Fits.id.snd h.end_fits

lemma time_germ {P : ℋ (ℝ → Prop)} (hp : ∀ r : ℋ ℝ, d.Label x r → Ev (P r)) :
    Ev (∀ᶠ r in 𝓝 t, P r) := by
  have hall : Ev (∀ r, |r| < 0.42 → P r) :=
    Ev.forall_imp.mpr fun r hr => hp r ⟨h.pos, hr⟩
  evt [hall, h.time] with hall ht
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with r hr
  exact hall _ hr

end Label

end WaveData
end

/-!
## The characteristic transport solver

In leaf labels x, parametrizing the characteristic by t, solve

  U' = coeff(path) U + lapse(path) F(path).

Use Duhamel. Then transfer to spacetime and read
off derivative bounds and propagation of zeros.
-/

section
open Gauge
open scoped EstAuto

variable {ι : Type} [Fintype ι]

namespace WaveData
variable (d : WaveData ι)

/-- Homogeneous transport coefficient in label coordinates. -/
def odeA [Cur] (x : X 3) (t : ℝ) := d.coeff (d.path x t)

variable {d} {x : ℋ (X 3)} {t r u : ℋ ℝ}

namespace Label
variable (h : d.Label x t)
include h

lemma odeA_sm : Ev (CAt ⊤ (uncurry d.odeA) (x, t)) := by
  evt [h.tube.here.coeff_sm, h.path_sm] with hs hp
  exact hs.chain (x := (x, t)) (f := uncurry d.path) hp

lemma odeA_high : d.s.K.g.Sym ⊤ (uncurry d.odeA) (x, t) d.labelCap d.s.S :=
  (((h.tube.here.coeff_high).cost (d.s.cap_up (by decide : 4 ≤ 8))).comp
    (x := (x, t)) (f := uncurry d.path) h.path_fits).mono (by dominance only [d.s.huge])

/-- Drift estimate in labels. Before pulling to the flow we widen the
spatial cost from R⁴ to R⁸ to absorb the size R⁴ of `coeff_high`. -/
lemma odeA_pure : d.s.K.g.Drift ⊤ (fun x => d.odeA x t) x (fun _ => d.s.R^8) 1 := by
  have hs := h.tube.here.coeff_high.comp (x := flow d.v d.z t x) (f := X.cons t)
    (cons_fits (Fits.const _) Fits.id)
  have hh : d.s.K.g.Drift ⊤ (fun w => d.coeff (X.cons t w)) (flow d.v d.z t x)
      (fun _ => d.s.R^8) 1 :=
    hs.drift.reprice (fun _ => by dominance only [d.s.huge]) (fun _ => by dominance only)
  exact hh.comp (x := x) (f := flow d.v d.z t)
    (h.end_fits.comp (f := fun w => (w, t)) (Fits.id.prodMk (Fits.const _)))

lemma between (hr : d.Label x r) (hu : Ev (u ∈ uIcc r t)) : d.Label x u := by
  refine ⟨h.pos, ?_⟩
  evt [hr.time, h.time, hu] with hr ht hu
  rw [mem_uIcc] at hu; price

lemma odeA_seg (hr : d.Label x r) :
    Ev (∀ u ∈ uIcc r t, CAt ⊤ (uncurry d.odeA) (x, u)) :=
  Ev.forall_imp.mpr fun _ hu => (h.between hr hu).odeA_sm

lemma coeff (hr : d.Label x r) : Ev (Coeff (d.odeA x) r t) := by
  evt [h.odeA_seg hr] with hs
  intro u hu
  exact ((hs u hu).chain (x := u) (f := fun u => (x, u)) (by est)).of_le (by exact bot_le)

lemma prop_sm (hr : d.Label x r) :
    Ev (CAt ⊤ (fun p => prop (d.odeA p.1) p.2.1 p.2.2) (x, r, t)) := by
  evt [h.odeA_seg hr] with hs
  exact contDiffAt_prop_param hs

lemma prop_high (hr : d.Label x r) :
    d.s.K.g.Sym ⊤ (fun p => prop (d.odeA p.1) p.2.1 p.2.2) (x, r, t)
      (Sum.elim (fun _ => d.s.R^8) (Sum.elim (fun _ => d.s.S) (fun _ => d.s.S))) 1 := by
  have hb : ordinary.Dom (t-r) 1 := by dominance only [hr.time, h.time]
  have core := sym_prop (A := d.odeA) (p := x) (k := ⊤) (c := fun _ => d.s.R^8)
    (m := ⊤) (w := fun _ => 1) (τ := fun _ => d.s.S)
    ((Mass.one hb).gauge d.s.K.g) (.all fun _ _ => one_ne_zero)
  simp only [div_one] at core
  exact core ((Mass.one hb).propSmall (h.coeff hr)
    (fun v hv => (h.between hr hv).tube.here.coeff_bdd))
    (fun u hu => ⟨(h.between hr hu).odeA_high, (h.between hr hu).odeA_pure⟩)

end Label

/-! Amplitudes and support on the tube. -/

/-- Silent region in label × Z coordinates. Contains the closed early
side (up through `z`) when the option `late` is on. -/
def Quiet (d : WaveData ι) [Cur] (x : X 3) (t : ℝ) : Prop :=
  1.25*d.width < ‖x‖ ∨ (d.late ∧ t ≤ d.z)

/-- Amplitude conditions at one tube point, with size `w`
(not to be confused with box width `d.s.w`). Support controlled in labels. -/
structure Piece (d : WaveData ι) (u : ℋ (Row ι)) (w : ℋ ℝ) (y : ℋ (X 4)) : Prop where
  sm : Ev (CAt ⊤ u y)
  high : d.s.K.g.Sym ⊤ u y (d.s.cap 8) w
  quiet : Ev (d.Quiet (d.foot y) (y 0) → u y = 0)

/-- Throughout tube. -/
def Amp (d : WaveData ι) (u : ℋ (Row ι)) (w : ℋ ℝ) : Prop :=
  ∀ y : ℋ (X 4), d.Tube y → d.Piece u w y

/-- Amplitude conditions on the trace. -/
def Trace (d : WaveData ι) (u : ℋ (Row ι)) (w : ℋ ℝ) : Prop :=
  ∀ y : ℋ (X 4), d.Tube y → Ev (y 0 = d.z) → d.Piece u w y

variable {F G : ℋ (Row ι)} {w v : ℋ ℝ} {y : ℋ (X 4)}

lemma Piece.zero : d.Piece (fun _ => 0) w y :=
  ⟨.all (.const _), .zero, .all (fun _ => rfl)⟩

lemma Trace.zero : d.Trace (fun _ => 0) w :=
  fun _ _ _ => .zero

lemma Piece.mono (h : d.Piece F w y) (hw : d.s.K.g.Dom w v) :
    d.Piece F v y := ⟨h.sm, h.high.mono hw, h.quiet⟩

lemma Piece.add (h : d.Piece F w y) (j : d.Piece G w y) : d.Piece (fun y => F y + G y) w y := by
  refine ⟨?_, h.high.add j.high, ?_⟩
  · evt [h.sm, j.sm] with hf hg; est
  · evt [h.quiet, j.quiet] with hf hg
    intro h0; rw [hf h0, hg h0, add_zero]

lemma Piece.neg (h : d.Piece F w y) : d.Piece (fun y => -F y) w y := by
  refine ⟨?_, h.high.neg, ?_⟩
  · evt [h.sm] with hf; est
  · evt [h.quiet] with hf; intro h0; rw [hf h0, neg_zero]

lemma Amp.mono (h : d.Amp F w) (hw : d.s.K.g.Dom w v) : d.Amp F v :=
  fun y hy => (h y hy).mono hw

lemma Amp.neg (h : d.Amp F w) : d.Amp (fun y => -F y) w :=
  fun y hy => (h y hy).neg

lemma Amp.add (h : d.Amp F w) (j : d.Amp G w) : d.Amp (fun y => F y + G y) w :=
  fun y hy => (h y hy).add (j y hy)

/-- Local operations preserve silence. -/
lemma Amp.local_op (h : d.Amp F w) (hy : d.Tube y)
    (hs : Ev (CAt ⊤ G y))
    (hb : d.s.K.g.Sym ⊤ G y (d.s.cap 8) v)
    (hz : Ev (∀ z, (F =ᶠ[𝓝 z] fun _ => 0) → G z = 0)) :
    d.Piece G v y := by
  have he := hy.germ (P := fun x => d.Quiet (d.foot x) (x 0) → F x = 0)
    (fun x hx => (h x hx).quiet)
  refine ⟨hs, hb, ?_⟩
  evt [he, hz, hy.foot_sm, hs] with he hz hf hs
  rintro (h0|⟨hl, ht⟩)
  · -- Strictly outside the support in labels.
    apply hz
    filter_upwards [he, hf.continuousAt.norm.eventually (lt_mem_nhds h0)] with x he hx
    exact he (.inl hx)
  -- Closed early side: approach from strictly earlier points.
  let p := fun t => X.cons t (X.tail y)
  have hp : Tendsto p (𝓝[<] (y 0)) (𝓝 y) := by
    simpa only [p, X.cons_tail] using
      (show ContinuousAt p (y 0) by unfold p; fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (hs.continuousAt.tendsto.comp hp) tendsto_const_nhds ?_
  filter_upwards [hp.eventually he.eventually_nhds, self_mem_nhdsWithin] with r he hr
  apply hz
  have h0 : (p r) 0 < d.z := lt_of_lt_of_le hr ht
  filter_upwards [he, (continuous_apply 0).continuousAt.eventually (gt_mem_nhds h0)]
    with x he hx
  exact he (.inr ⟨hl, hx.le⟩)

section
variable (d) [Cur] (F G : Row ι)

/-- Carry a field at slice r to endpoint (label, Z),
by the homogeneous propagator. -/
def carry (p : X 3 × ℝ) (r : ℝ) : Fiber ι :=
  prop (d.odeA p.1) r p.2 (F (d.path p.1 r))

/-- Lapse-weighted forcing. -/
def scaled (y : X 4) : Fiber ι := d.lapse y • F y

/-- Transport solution with forcing F and data G, in tube coordinates. -/
def labeled (x : X 3) (t : ℝ) : Fiber ι :=
  d.carry G (x, t) d.z + ∫ r in d.z..t, d.carry (d.scaled F) (x, t) r

/-- Transport solution in original coordinates. -/
def response (y : X 4) : Fiber ι :=
  d.labeled F G (d.foot y) (y 0)

/-- Transport on the diagonal (before lapse normalization). -/
def transport (y : X 4) : Fiber ι :=
  (∑ μ, d.V y μ • pd μ F y) + mode d.A d.φ y (F y)
end

lemma Amp.scaled (hf : d.Amp F w) : d.Amp (d.scaled F) w := by
  intro y hy
  have p := hf y hy
  have hl := hy.here.lapse_high.cost (d.s.cap_up (by decide : 4 ≤ 8))
  refine ⟨?_, by simpa only [one_mul] using! hl.smul p.high, ?_⟩
  · evt [hy.here.lapse_sm, p.sm] with hl hs; exact hl.smul hs
  · evt [p.quiet] with h; intro hy; rw [WaveData.scaled, h hy, smul_zero]

namespace Label
open StableAttractors.Extensions
variable (h : d.Label x t)
include h

lemma carry_sm (hr : d.Label x r) (p : d.Piece F w (d.path x r)) :
    Ev (CAt ⊤ (uncurry (d.carry F)) ((x, t), r)) := by
  evt [h.prop_sm hr, hr.path_sm, p.sm] with hp hx hf
  exact (hp.chain (x := ((x, t), r)) (f := fun p => (p.1.1, p.2, p.1.2)) (by est)).clm_apply
    ((hf.chain (x := (x, r)) (f := uncurry d.path) hx).chain
      (x := ((x, t), r)) (f := fun p => (p.1.1, p.2)) (by est))

lemma carry_high (hr : d.Label x r) (p : d.Piece F w (d.path x r)) :
    d.s.K.g.Sym ⊤ (uncurry (d.carry F)) ((x, t), r)
      (Sum.elim d.labelCap (fun _ => d.s.S)) w := by
  have hi : d.s.K.g.Fits ⊤ (fun z => z) ((x, t), r)
      (Sum.elim d.labelCap (fun _ => d.s.S)) (Sum.elim d.labelCap (fun _ => d.s.S)) := .id
  have hp := (h.prop_high hr).comp
    (x := ((x, t), r)) (f := fun p => (p.1.1, p.2, p.1.2))
    (hi.fst.fst.prodMk (hi.snd.prodMk hi.fst.snd))
  have hf := (p.high.comp (x := (x, r)) (f := uncurry d.path) hr.path_fits).comp
    (x := ((x, t), r)) (f := fun p => (p.1.1, p.2))
    (hi.fst.fst.prodMk hi.snd)
  simpa only [one_mul] using! hp.eval hf

lemma carry_quiet (hr : Ev (r ∈ uIcc d.z t)) (p : d.Piece F w (d.path x r)) :
    Ev (d.Quiet x t → d.carry F (x, t) r = 0) := by
  evt [(h.between h.start hr).foot, hr, p.quiet] with he hr hp
  rw [he] at hp
  intro hq
  rw [carry, hp, map_zero]
  rcases hq with hx | ⟨hl, ht⟩
  · exact .inl hx
  · rw [uIcc_of_ge ht] at hr
    exact .inr ⟨hl, hr.2⟩

lemma pull : Ev (d.response F G (d.path x t) = d.labeled F G x t) := by
  evt [h.foot] with he; rw [response, he]; rfl

variable (hf : d.Amp F w) (hg : d.Trace G w)
include hf hg

lemma labeled_sm : Ev (CAt ⊤ (uncurry (d.labeled F G)) (x, t)) := by
  have hall : Ev (∀ r ∈ uIcc d.z t, CAt ⊤ (uncurry (d.carry (d.scaled F))) ((x, t), r)) :=
    Ev.forall_imp.mpr fun r hr =>
      let h' := h.between h.start hr
      h.carry_sm h' (hf.scaled _ h'.tube)
  have h0 := h.carry_sm h.start (hg _ h.start.tube (.all rfl))
  evt [hall, h0]
  exact (h0.chain (x := (x, t)) (f := fun p => (p, d.z)) (by est)).add
    (contDiffAt_intervalIntegral' (c := uncurry (d.carry (d.scaled F)))
      contDiffAt_const contDiffAt_snd hall)

lemma labeled_high :
    d.s.K.g.Sym ⊤ (uncurry (d.labeled F G)) (x, t) d.labelCap w := by
  have h0 := h.carry_high h.start (hg _ h.start.tube (.all rfl))
  refine (h0.comp (x := (x, t)) (f := fun p => (p, d.z)) (Fits.id.prodMk (.const _))).add ?_
  have hd : d.s.K.g.Drift ⊤ Prod.snd (x, t) d.labelCap d.s.S⁻¹ :=
    Fits.id.snd.drift (by dominance only [d.s.huge])
  refine (sym_integral_var (C := Sum.elim d.labelCap (fun _ => d.s.S))
    (l := 1) (w := w) (f := uncurry (d.carry (d.scaled F)))
    (.const d.z) hd ?_ ?_ ?_ ?_).mono (by simp only [one_mul]; exact .refl)
  · dominance only [d.s.huge]
  · simp only [Sum.elim_inr]; dominance only
  · dsimp only; dominance only [d.cz, h.time]
  · intro r hr
    have h' := h.between h.start hr
    exact h.carry_high h' (hf.scaled _ h'.tube)

lemma quiet : Ev (d.Quiet x t → d.labeled F G x t = 0) := by
  have h0 := h.carry_quiet (.all left_mem_uIcc) (hg _ h.start.tube (.all rfl))
  have hall : Ev (∀ r ∈ uIcc d.z t, d.Quiet x t → d.carry (d.scaled F) (x, t) r = 0) :=
    Ev.forall_imp.mpr fun r hr => h.carry_quiet hr (hf.scaled _ (h.between h.start hr).tube)
  evt [h0, hall]
  intro hq
  rw [labeled, h0 hq, zero_add]
  exact (intervalIntegral.integral_congr (fun r hr => hall r hr hq)).trans
    intervalIntegral.integral_zero

omit hg in
/-- Along the path, labeled solution satisfies the ODE. -/
lemma deriv :
    Ev (HasDerivAt (d.labeled F G x)
      (d.coeff (d.path x t) (d.labeled F G x t) +
       d.lapse (d.path x t) • F (d.path x t)) t) := by
  have hs : Ev (∀ r ∈ uIcc d.z t, CAt 0 (fun u => d.scaled F (d.path x u)) r) := by
    refine Ev.forall_imp.mpr fun r hr => ?_
    have h' := h.between h.start hr
    evt [(hf.scaled _ h'.tube).sm, h'.path_sm] with hf hp
    exact ((hf.chain (x := (x, r)) (f := uncurry d.path) hp).chain
      (x := r) (f := fun u => (x, u)) (by est)).lower le_top
  evt [hs, h.coeff h.start] with hs hc
  exact hc.duhamel_hasDerivAt hs (G (d.path x d.z))

omit hf hg in
lemma path_deriv :
    Ev (HasDerivAt (d.path x) (d.lapse (d.path x t) • d.V (d.path x t)) t) := by
  evt [h.trip.flows, h.tube.here.V_ne] with hf hn
  have he : d.lapse (d.path x t) • d.V (d.path x t) =
      X.cons 1 (d.v t (flow d.v d.z t x)) := by
    ext μ
    cases μ using Fin.cases with
    | zero => simp [lapse, hn]
    | succ _ => rw [X.cons_succ]; rfl
  rw [he]
  exact (hasDerivAt_id' _).xcons hf.hasDerivAt

end Label

namespace Amp
variable (hf : d.Amp F w) (hg : d.Trace G w)
include hf hg

lemma response : d.Amp (d.response F G) w := by
  intro y hy
  have h := hy.label
  constructor
  · evt [h.labeled_sm hf hg, hy.foot_sm] with hs hf
    exact hs.chain (x := y) (f := fun w => (d.foot w, w 0)) (by est)
  · exact (h.labeled_high hf hg).comp (x := y) (f := fun w => (d.foot w, w 0))
      (hy.foot_fits.prodMk time_fits)
  · exact h.quiet hf hg

/-- Thus response solves transport there. -/
lemma response_eq_path (h : d.Label x t) :
    Ev (d.transport (d.response F G) (d.path x t) = F (d.path x t)) := by
  have hs := (hf.response hg _ h.tube).sm
  have he : Ev ((d.response F G) ∘ d.path x =ᶠ[𝓝 t] d.labeled F G x) := by
    apply h.time_germ
    exact fun _ h => h.pull
  evt [hs, he, h.path_deriv, h.deriv (G := G) hf, h.tube.here.V_ne] with hs he hp hd hn
  have hall := ((hs.diff le_top).hasFDerivAt.comp_hasDerivAt t hp).unique
    (hd.congr_of_eventuallyEq he)
  have ht : d.response F G (d.path x t) = d.labeled F G x t := he.eq_of_nhds
  rw [map_smul, fderiv_eq_sum, ← ht, WaveData.coeff, smul_apply] at hall
  simp only [Axes.coord_pi] at hall
  have hl : d.lapse (d.path x t) ≠ 0 := inv_ne_zero hn
  apply smul_right_injective _ hl
  dsimp only
  rw [transport, smul_add, hall, neg_smul]
  abel

lemma response_eq (y : ℋ (X 4)) (hy : d.Tube y) :
    Ev (d.transport (d.response F G) y = F y) := by
  evt [hf.response_eq_path hg hy.label, hy.hit] with he ht
  rwa [ht] at he

end Amp

lemma response_trace (hy : d.Tube y) :
    Ev (y 0 = d.z → d.response F G y = G y) := by
  evt [hy.hit] with he
  intro ht
  rw [ht] at he
  rw [response, labeled, ht, intervalIntegral.integral_same, add_zero, carry, he, prop_self]
  rfl

/-- The Z derivative costs R⁸ too (by the equation). -/
lemma Amp.response_pd (hf : d.Amp F w) (hg : d.Trace G w) (hy : d.Tube y) (μ) :
    d.s.K.g.Sym ⊤ (pd μ (d.response F G)) y (d.s.cap 8) (w * d.s.R^8) := by
  let U : ℋ (Row ι) := d.response F G
  have hu : d.s.K.g.Sym ⊤ U y (d.s.cap 8) w := (hf.response hg _ hy).high
  have hx (i : Fin 3) : d.s.K.g.Sym ⊤ (pd i.succ U) y (d.s.cap 8) (w * d.s.R^8) := by
    simpa only [Scales.cap_succ] using hu.pd (l := ⊤) i.succ le_top
  cases μ using Fin.cases
  case succ i => exact hx i
  have he : d.s.K.g.Sym ⊤
      (fun y => d.lapse y • ((F y - mode d.A d.φ y (U y)) -
        ∑ i : Fin 3, d.V y i.succ • pd i.succ U y))
      y (d.s.cap 8) (w * d.s.R^8) := by
    have up := d.s.cap_up (by decide : 4 ≤ 8)
    est [(hf _ hy).high, hy.here.lapse_high.cost up, hy.here.V_high.cost up,
      hy.here.mode_high.cost up, d.s.huge]
  apply he.congr
  apply hy.germ
  intro y hy
  evt [hf.response_eq hg y hy, hy.here.V_ne] with he hn
  unfold U
  rw [← he, transport, add_sub_cancel_right, Fin.sum_univ_succ, add_sub_cancel_right, lapse,
    inv_smul_smul₀ hn]

end WaveData
end

/-!
## Physical WKB solver

Conjugated drive (divided by iM). The diagonal drive is transport
plus a gain on each correction; iterate to all orders. The off-diagonal
contribution just needs a crude bound.
-/

section
open Gauge
open scoped EstAuto

variable {ι : Type} [Fintype ι]

def freq (M : ℝ) := Complex.I * M

/-- Rest of drive besides formal transport part. Perturbative on diagonal. -/
def lowerDrive (Q : X 4 → Raw ι) (M : ℝ) (φ : X 4 → ℝ) (u : Row ι) (y : X 4) : Fiber ι :=
  (freq M)⁻¹ • (Q y).act u y +
  freq M • (defect (fun w => (Q w).a) φ y • u y)

/-- First order transport term (for possibly nonsymmetric matrix). -/
def current (Q : X 4 → Raw ι) (φ : X 4 → ℝ) (u : Row ι) (y : X 4) : Fiber ι :=
  ∑ μ, ∑ ν, (Q y).a μ ν •
    (pd μ φ y • pd ν u y + pd ν φ y • pd μ u y)

/-- Operator on amplitudes after conjugation and division by iM. -/
def drive (Q : X 4 → Raw ι) (M : ℝ) (φ : X 4 → ℝ) (u : Row ι) (y : X 4) : Fiber ι :=
  current Q φ u y + mode Q φ y (u y) + lowerDrive Q M φ u y

section
variable {φ : X 4 → ℝ} {y : X 4} {u v : Row ι} {M : ℝ}

lemma raw_formula (q : Raw ι) (u : Row ι) (y : X 4) :
    q.act u y = (∑ μ, ∑ ν, q.a μ ν • pds [μ, ν] u y) +
      (∑ μ, matrix (q.b μ) (pd μ u y)) + matrix q.c (u y) := by
  funext i
  simp only [Raw.act, Pi.add_apply, Finset.sum_apply, matrix_apply]

lemma matrix_csmul (b) (c : ℂ) (w : Fiber ι) :
    matrix b (c • w) = c • matrix b w := by
  funext i
  simp [matrix_apply, Finset.mul_sum, mul_left_comm]

/-- Conjugation identity, including nonsymmetric principal matrix. -/
lemma conjugate (Q : X 4 → Raw ι)
    (hu : CAt ⊤ u y) (hφ : CAt ⊤ φ y) (hM : freq M ≠ 0) :
    (Q y).act (fun w => WKB.carrier φ M w • u w) y =
    WKB.carrier φ M y • (freq M • drive Q M φ u y) := by
  let q := Q y
  let e := WKB.carrier φ M y
  let a := freq M
  let W := WKB.wave φ M u
  change q.act W y = e • (a • _)

  have hp : (∑ μ, ∑ ν, q.a μ ν • pds [μ, ν] W y) =
      e • ((∑ μ, ∑ ν, q.a μ ν • pds [μ, ν] u y) +
        a • (current Q φ u y +
          (∑ μ, ∑ ν, q.a μ ν * pds [μ, ν] φ y) • u y +
          a • (defect (fun w => (Q w).a) φ y • u y))) := by
    simp only [W, WKB.pd2_wave M (hφ.lower le_top) (hu.lower le_top), current, defect,
      Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    dsimp only [q, e, a, freq]
    module
  have hb : (∑ μ, matrix (q.b μ) (pd μ W y)) =
      e • ((∑ μ, matrix (q.b μ) (pd μ u y)) +
        a • ∑ μ, pd μ φ y • matrix (q.b μ) (u y)) := by
    simp only [W, WKB.pd_wave M (hφ.lower le_top) (hu.lower le_top),
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [matrix_csmul, map_add, matrix_csmul]
    dsimp only [e, a, freq]
    module
  rw [raw_formula, hp, hb, show W y = e • u y from rfl, matrix_csmul]
  unfold drive mode lowerDrive
  simp only [add_apply, sum_apply,
    smul_apply, ContinuousLinearMap.id_apply]
  dsimp only [a, q]
  rw [smul_add (freq M) (_ + _) (_ + _),
    smul_add (freq M) ((freq M)⁻¹ • _) _, smul_inv_smul₀ hM, raw_formula]
  simp only [smul_add]
  abel

lemma drive_add (Q : X 4 → Raw ι) (M : ℝ) (φ : X 4 → ℝ)
    (hu : CAt ⊤ u y) (hv : CAt ⊤ v y) :
    drive Q M φ (fun w => u w + v w) y = drive Q M φ u y + drive Q M φ v y := by
  unfold drive current lowerDrive
  simp only [raw_formula]
  pdiff
  simp only [pds_add _ (hu.lower le_top) (hv.lower le_top),
    smul_add, map_add, Finset.sum_add_distrib]
  abel

lemma lower_zero (Q : X 4 → Raw ι) (M : ℝ) (φ : X 4 → ℝ)
    (h : u =ᶠ[𝓝 y] fun _ => 0) : lowerDrive Q M φ u y = 0 := by
  simp [lowerDrive, raw_formula, pds_congr _ h, pd_congr _ h, h.eq_of_nhds]

lemma drive_zero (Q : X 4 → Raw ι) (M : ℝ) (φ : X 4 → ℝ)
    (h : u =ᶠ[𝓝 y] fun _ => 0) : drive Q M φ u y = 0 := by
  simp [drive, current, lower_zero Q M φ h, pd_congr _ h, h.eq_of_nhds]

lemma lower_sm {Q : X 4 → Raw ι} (M : ℝ)
    (hq : CAt ⊤ Q y) (hφ : CAt ⊤ φ y) (hu : CAt ⊤ u y) :
    CAt ⊤ (lowerDrive Q M φ u) y := by
  unfold lowerDrive defect
  simp only [raw_formula, Raw.a, Raw.b, Raw.c]
  est

lemma drive_sm {Q : X 4 → Raw ι} (M : ℝ)
    (hq : CAt ⊤ Q y) (hφ : CAt ⊤ φ y) (hu : CAt ⊤ u y) :
    CAt ⊤ (drive Q M φ u) y := by
  unfold drive current Raw.a
  est [mode_sm hq hφ, lower_sm M hq hφ hu]

lemma current_symm {Q : X 4 → Raw ι} (hs : ∀ μ ν, (Q y).a μ ν = (Q y).a ν μ) :
    current Q φ u y = ∑ μ, charVec (fun w => (Q w).a) φ y μ • pd μ u y := by
  unfold current charVec
  simp only [smul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro ν _
  rw [hs]
  module

end

/-! Bounds for conjugated fields. -/

namespace Scales
variable (s : Scales)

lemma freq_mag : Ev (‖freq s.M‖ = |s.M|) := by evt []; simp [freq]

lemma freq_dom : s.K.g.Dom (freq s.M) s.M := by dominance only [s.freq_mag]

lemma ifreq_dom : s.K.g.Dom (freq s.M)⁻¹ s.M⁻¹ := by dominance only [s.freq_mag]

lemma freq_ne : Ev (freq s.M ≠ 0) := by dominance only [s.freq_mag, s.huge]

lemma cap_le (μ) : s.K.g.Dom (s.cap 8 μ) s.S := by
  cases μ using Fin.cases
  · exact .refl
  · simp only [cap_succ]; dominance only [s.huge]

end Scales

namespace WaveData
open scoped Sat.Tactic
variable {d : WaveData ι} {y : ℋ (X 4)} {u F G : ℋ (Row ι)} {w : ℋ ℝ}

namespace Tube
variable (h : d.Tube y)
include h

lemma grad (μ) : d.s.K.g.Sym ⊤ (pd μ d.φ) y (d.s.cap 8) 1 :=
  (h.here.grad_high μ).cost (d.s.cap_up (by decide))

lemma off_high : d.s.K.g.Sym ⊤ d.off y (d.s.cap 8) 1 :=
  h.here.coeffs.all_high.snd.cost (d.s.cap_up (by decide))

lemma off_mode : d.s.K.g.Sym ⊤ (mode d.off d.φ) y (d.s.cap 8) d.s.S := by
  have hh (μ ν) : d.s.K.g.Sym ⊤ (pds [μ, ν] d.φ) y (d.s.cap 8) d.s.S := by
    refine ((h.grad ν).pd μ le_top).mono ?_
    simpa using d.s.cap_le μ
  unfold mode Raw.a Raw.b
  est [h.grad, h.off_high, d.s.huge]

lemma off_defect : d.s.K.g.Sym ⊤ (defect (fun x => (d.off x).a) d.φ) y (d.s.cap 8) 1 := by
  unfold defect Raw.a
  est [h.grad, h.off_high]

/-- Rough off-diagonal bound suffices. -/
lemma off_drive (hu : d.s.K.g.Sym ⊤ u y (d.s.cap 8) w) :
    d.s.K.g.Sym ⊤ (drive d.off d.s.M d.φ u) y (d.s.cap 8) (size d.s w) := by
  have hd (μ) : d.s.K.g.Sym ⊤ (pd μ u) y (d.s.cap 8) (w * d.s.S) :=
    (hu.pd μ le_top).mono (Dom.mul .refl (d.s.cap_le μ))
  have hh (μ ν) : d.s.K.g.Sym ⊤ (pds [μ, ν] u) y (d.s.cap 8) (w * d.s.S * d.s.S) :=
    ((hd ν).pd μ le_top).mono (Dom.mul .refl (d.s.cap_le μ))
  have ha : d.s.K.g.Sym ⊤ (fun x => (d.off x).act u x) y (d.s.cap 8) (w * d.s.S * d.s.S) := by
    simp only [raw_formula, Raw.a, Raw.b, Raw.c]
    est [h.off_high, d.s.huge]
  have hc : d.s.K.g.Sym ⊤ (current d.off d.φ u) y (d.s.cap 8) (w * d.s.S) := by
    unfold current Raw.a
    est [h.grad, h.off_high]
  unfold drive lowerDrive size
  est [h.off_mode, h.off_defect, d.s.freq_dom, d.s.ifreq_dom, d.s.huge]

lemma diag_act (hu : d.Piece u w y)
    (hd : ∀ μ, d.s.K.g.Sym ⊤ (pd μ u) y (d.s.cap 8) (w * d.s.R^8)) :
    d.s.K.g.Sym ⊤ (fun x => (d.A x).act u x) y (d.s.cap 8) (w * d.s.R^16) := by
  have ha := h.here.A_high.cost (d.s.cap_up (by decide : 4 ≤ 8))
  have hp (μ ν) : d.s.K.g.Sym ⊤ (fun x => (d.A x).1 μ ν • pds [μ, ν] u x)
      y (d.s.cap 8) (w * d.s.R^16) := by
    exact (h.here.hessians (by decide) hu.sm hd μ ν).mono (by dominance only)
  simp only [raw_formula, Raw.a, Raw.b, Raw.c]
  est [hu.high, d.s.huge]

/-- Residual gain on diagonal, using approximate eikonal. -/
lemma diag_gain (hu : d.Piece u w y)
    (hd : ∀ μ, d.s.K.g.Sym ⊤ (pd μ u) y (d.s.cap 8) (w * d.s.R^8)) :
    d.s.K.g.Sym ⊤ (lowerDrive d.A d.s.M d.φ u) y (d.s.cap 8) (w / d.s.R) := by
  have hp : d.s.K.g.Sym ⊤ (defect (fun x => (d.A x).a) d.φ)
      y (d.s.cap 8) (1 / (d.s.M * d.s.R)) := h.here.ph.approx
  unfold lowerDrive
  est [h.diag_act hu hd, hu.high, d.s.freq_dom, d.s.ifreq_dom, d.s.huge]

lemma diag_drive (u : ℋ (Row ι)) :
    Ev (drive d.A d.s.M d.φ u y = d.transport u y + lowerDrive d.A d.s.M d.φ u y) := by
  evt [h.here.pr.symm] with hs
  rw [drive, current_symm (Q := d.A) hs]
  rfl

end Tube

lemma Amp.off_drive (hu : d.Amp u w) : d.Amp (drive d.off d.s.M d.φ u) (size d.s w) := by
  intro y h
  refine hu.local_op h ?_ (h.off_drive (hu y h).high) ?_
  · evt [h.here.coeffs.all_sm, h.here.ph.sm, (hu y h).sm] with hq hp hu
    exact drive_sm _ hq.snd hp hu
  · evt []; exact fun _ => drive_zero _ _ _

lemma Amp.gain (hf : d.Amp F w) (hg : d.Trace G w) :
    d.Amp (lowerDrive d.A d.s.M d.φ (d.response F G)) (w / d.s.R) := by
  intro y h
  have hu := hf.response hg
  refine hu.local_op h ?_ (h.diag_gain (hu y h) (hf.response_pd hg h)) ?_
  · evt [h.here.A_sm, h.here.ph.sm, (hu y h).sm] with hq hp hu
    exact lower_sm _ hq hp hu
  · evt []; exact fun _ => lower_zero _ _ _

lemma Amp.congr (hf : d.Amp F w)
    (he : ∀ y : ℋ (X 4), d.Tube y → Ev (G y = F y)) : d.Amp G w := by
  intro y h
  have he' : Ev (G =ᶠ[𝓝 y] F) := h.germ he
  have hu := hf y h
  refine ⟨?_, hu.high.congr he', ?_⟩
  · evt [hu.sm, he'] with hs he; exact hs.congr he
  · evt [hu.quiet, he y h] with hs he; rwa [he]

/-! Iteration in diagonal transport. -/

def error (d : WaveData ι) [Cur] (u F : Row ι) (y : X 4) :=
  drive d.A d.s.M d.φ u y - F y

def level (d : WaveData ι) (w : ℋ ℝ) (n : ℕ) : ℋ ℝ := w / d.s.R^n

/-- Approximate solution on one diagonal to order `n` (error gains `1/Rⁿ`). -/
structure Part (d : WaveData ι) (w : ℋ ℝ) (F G : ℋ (Row ι)) (n : ℕ) (u : ℋ (Row ι)) :
    Prop where
  amp : d.Amp u w
  trace (y : ℋ (X 4)) : d.Tube y → Ev (y 0 = d.z → u y = G y)
  err : d.Amp (d.error u F) (d.level w n)

lemma level_le {n m : ℕ} (h : n ≤ m) : d.s.K.g.Dom (d.level w m) (d.level w n) := by
  apply Dom.of_le
  evt [d.s.huge.1] with hr
  simp only [level, Real.norm_eq_abs, abs_div, abs_pow]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos (by price only [hr]) _)
    (pow_le_pow_right₀ (by price only [hr]) h)

lemma Part.lower {n m : ℕ} (p : d.Part w F G m u) (h : n ≤ m) : d.Part w F G n u :=
  ⟨p.amp, p.trace, p.err.mono (level_le h)⟩

private lemma sat_part (n : ℕ) : Sat (fun u : ℋ (Row ι) => d.Part w F G n u) := by
  sati

lemma start (hf : d.Amp F w) (hg : d.Trace G w) :
    d.Part w F G 1 (d.response F G) := by
  refine ⟨hf.response hg, fun _ hy => response_trace hy, ?_⟩
  simp only [level, pow_one]
  apply (hf.gain hg).congr
  intro y hy
  evt [hy.diag_drive (d.response F G), hf.response_eq hg y hy] with hd ht
  rw [error, hd, ht]
  abel

/-- Transport response to the negative residual improves by one order. -/
lemma advance {n : ℕ} (p : d.Part w F G n u) :
    ∃ u : ℋ (Row ι), d.Part w F G (n+1) u := by
  let f : ℋ (Row ι) := fun y => - d.error u F y
  let v : ℋ (Row ι) := d.response f (fun _ => 0)
  have j : d.Part (d.level w n) f (fun _ => 0) 1 v := start p.err.neg .zero
  have jl : d.Amp v w := j.amp.mono (by
    simpa [level] using level_le (d := d) (w := w) (Nat.zero_le n))
  refine ⟨(fun y => u y + v y), p.amp.add jl, ?_, ?_⟩
  · intro y hy
    evt [p.trace y hy, j.trace y hy] with hp hj
    intro ht; rw [hp ht, hj ht, add_zero]
  · have hl : d.s.K.g.Dom (d.level (d.level w n) 1) (d.level w (n+1)) := by
      simp only [level, pow_succ, pow_zero]; dominance only
    apply (j.err.mono hl).congr
    intro y hy
    evt [(p.amp y hy).sm, (j.amp y hy).sm] with hu hv
    dsimp only [error, f]
    rw [drive_add _ _ _ hu hv]
    abel

/-- One solution with residual gaining to every order, by saturation. -/
lemma complete (hf : d.Amp F w) (hg : d.Trace G w) :
    ∃ u : ℋ (Row ι), ∀ n, d.Part w F G n u := by
  refine Sat.compact_nat sat_part (fun n => ?_)
  have : ∃ u : ℋ (Row ι), d.Part w F G n u := by
    induction n with
    | zero => exact ⟨_, (start hf hg).lower (by decide)⟩
    | succ n ih =>
      obtain ⟨_, p⟩ := ih
      exact advance p
  obtain ⟨_, p⟩ := this
  exact ⟨_, fun _ hi => p.lower hi⟩

/-! From all orders to null physical error. -/

lemma cofinal_rate (d : WaveData ι) (hv : d.s.K.Modt w) (b : ℝ) :
    ∃ n : ℕ, d.s.K.g.Dom (w / d.s.R^n) (d.s.K.val^b) := by
  obtain ⟨c, hc⟩ := hv
  have hr : ¬ d.s.K.Bd 0 d.s.R := by dominance only [d.s.R_big]
  obtain ⟨p, hp, hl⟩ := Scale.not_bd_iff.mp hr
  obtain ⟨n, hn⟩ := exists_nat_gt ((c-b)/p)
  have hi : c-b ≤ p * n := by price only [hp, hn]
  exact ⟨n, by dominance only [hc, hl.pow n, hi]⟩

lemma cap_rough (d : WaveData ι) (μ) :
    d.s.K.g.Dom (d.s.cap 8 μ) (d.s.M * d.s.S) := by
  dominance only [d.s.cap_le μ, d.s.huge]

/-- Crude symbolic control at |M|S cost. -/
lemma carrier_rough (hy : d.Tube y) :
    d.s.K.g.Sym ⊤ (WKB.carrier d.φ d.s.M) y (fun _ => d.s.M*d.s.S) 1 := by
  have hd : d.s.K.g.Drift ⊤ d.φ y (fun _ => d.s.M*d.s.S) d.s.M⁻¹ :=
    .of_pd_top (.of_ev hy.here.ph.sm) fun μ =>
      ((hy.grad μ).cost d.cap_rough).mono (by dominance only [d.s.huge])
  have hd' : d.s.K.g.Drift ⊤ (fun y => d.s.M*d.φ y) y (fun _ => d.s.M*d.s.S) 1 :=
    (hd.map ((show d.s.K.g.Dom d.s.M d.s.M from .refl).clm (ContinuousLinearMap.mul ℝ ℝ))).mono
      (by dominance only)
  apply hd'.phase.congr
  evt []
  refine .of_forall fun y => ?_
  simp only [WKB.carrier, Complex.ofReal_mul]
  congr 1; ring

def physicalError (d : WaveData ι) [Cur] (u F : Row ι) (y : X 4) :=
  WKB.carrier d.φ d.s.M y • (freq d.s.M • d.error u F y)

/-- After undoing conjugation, null error: absorb any losses
from derivatives by choosing a high enough order. -/
lemma null_est (p : ∀ n, d.Part w F G n u) (hy : d.Tube y)
    (hw : d.s.K.Modt w) (b : ℝ) :
    d.s.K.g.Sym ⊤ (d.physicalError u F) y (fun _ => 1) (d.s.K.val^b) := by
  have hn (n : ℕ) :
      d.s.K.g.Sym ⊤ (d.physicalError u F) y (fun _ => d.s.M*d.s.S) (d.s.M * d.level w n) := by
    refine ((carrier_rough hy).smul ((Gauge.Sym.const d.s.freq_dom).smul
      (((p n).err y hy).high.cost d.cap_rough))).mono (by dominance only)
  refine .of_one_cost (hn 0).uc fun l _ _ => ?_
  obtain ⟨a, ha⟩ := d.s.M_mod.mul d.s.S_mod
  obtain ⟨n, hb⟩ := d.cofinal_rate ((d.s.M_mod.mul hw).mul (ha.pow l.length).modt) b
  apply ((hn n).bound_iso l le_top).trans
  unfold level
  dominance only [hb]

/-! Triangular system. -/

lemma Piece.of_local {f : ℋ (Field ι)} (h : Local d.s w d.width f y) (hy : d.Tube y)
    (hl : d.late → Ev (y 0 ≤ d.z → f y = 0)) (i : Bool) :
    d.Piece (Twin.row i f) w y := by
  constructor
  · evt [h.sm] with hs; unfold Twin.row; est
  · exact .pi (fun j => h.high.apply (i, j))
  · have hl' : Ev (d.late → y 0 ≤ d.z → f y = 0) :=
      Ev.imp_iff.mpr fun h => hl (Ev.const_iff.mp h)
    evt [hy.short, d.widths, h.supp, hl'] with he hw hs hl'
    intro h0
    have hv : f y = 0 := by
      rcases h0 with ha|⟨ha, hb⟩
      · exact hs (by price! only [he, ha, hw, norm_le_norm_sub_add (d.foot y) (X.tail y)])
      · exact hl' ha hb
    funext j; rw [Twin.row, hv]; rfl

def source (d : WaveData ι) [Cur] (f : Field ι) (i : Bool) (y : X 4) :=
  (freq d.s.M)⁻¹ • Twin.row i f y

lemma Piece.source {f : ℋ (Field ι)} {i : Bool} (h : d.Piece (Twin.row i f) w y) :
    d.Piece (d.source f i) w y := by
  constructor
  · evt [h.sm] with hs; unfold WaveData.source; est
  · exact ((Gauge.Sym.const d.s.ifreq_dom).smul h.high).mono (by dominance only [d.s.huge])
  · evt [h.quiet] with hs; intro h0; rw [WaveData.source, hs h0, smul_zero]

lemma enlarged (d : WaveData ι) (w : ℋ ℝ) : d.s.K.g.Dom w (size d.s w) := by
  unfold size; dominance only [d.s.huge]

/-- Source on second diagonal, incorporating drive from first. -/
def second (d : WaveData ι) [Cur] (f : Field ι) (u : Row ι) (y : X 4) :=
  d.source f true y + -drive d.off d.s.M d.φ u y

lemma second_amp {f : ℋ (Field ι)} (hu : d.Amp u w) (hf : d.Amp (d.source f true) w) :
    d.Amp (d.second f u) (size d.s w) :=
  (hf.mono (d.enlarged _)).add hu.off_drive.neg

lemma join_sym {P : Gauge} {v : ℋ (Row ι)} {c : ℋ (Fin 4 → ℝ)}
    (hu : P.Sym ⊤ u y c w) (hv : P.Sym ⊤ v y c w) :
    P.Sym ⊤ (Twin.join u v) y c w := by
  apply Gauge.Sym.pi
  rintro ⟨_|_, i⟩
  · exact hu.apply i
  · exact hv.apply i

lemma Piece.join {v : ℋ (Row ι)} (hu : d.Piece u w y) (hv : d.Piece v w y) (hy : d.Tube y) :
    Local d.s w (2*d.width) (Twin.join u v) y := by
  refine ⟨?_, ?_, join_sym hu.high hv.high⟩
  · evt [hu.sm, hv.sm] with hu hv
    rw [CAt.pi_iff]
    rintro ⟨_|_, i⟩
    · exact CAt.pi_iff.mp hu i
    · exact CAt.pi_iff.mp hv i
  · evt [hu.quiet, hv.quiet, hy.short] with hu hv he
    intro h0
    have hm := norm_le_norm_sub_add (X.tail y) (d.foot y)
    rw [norm_sub_rev] at hm
    have hb : 1.25*d.width < ‖d.foot y‖ := by price! only [hm, he, h0]
    funext i; rw [Twin.join, hu (.inl hb), hv (.inl hb)]; simp

/-- Triangular residual from individual errors. -/
lemma residual [Cur] {u v : Row ι} {y}
    (hu : CAt ⊤ u y) (hv : CAt ⊤ v y) (hφ : CAt ⊤ d.φ y)
    (hm : freq d.s.M ≠ 0) (f : Field ι) :
    (d.P.act (osc d.s.M d.φ (Twin.join u v)) - osc d.s.M d.φ f) y =
    Twin.join (d.physicalError u (d.source f false))
      (d.physicalError v (d.second f u)) y := by
  have E (w : Field ι) : osc d.s.M d.φ w = fun y => WKB.carrier d.φ d.s.M y • w y := by
    funext y; rw [osc, WKB.carrier, Complex.ofReal_mul, mul_assoc]
  rw [E, E]
  let e := WKB.carrier d.φ d.s.M
  funext ⟨b, i⟩
  cases b with
  | false =>
    change ((d.A y).act (fun y => e y • u y) y - e y • Twin.row false f y) i =
      (d.physicalError u (d.source f false)) y i
    unfold e
    rw [conjugate _ hu hφ hm, physicalError, error, source, smul_sub, smul_inv_smul₀ hm, smul_sub]
  | true =>
    change ((d.A y).act (fun y => e y • v y) y +
        (d.off y).act (fun y => e y • u y) y - e y • Twin.row true f y) i =
      (d.physicalError v (d.second f u)) y i
    unfold e
    rw [conjugate _ hv hφ hm, conjugate _ hu hφ hm, physicalError, error, second, source]
    simp only [smul_sub, smul_add, smul_inv_smul₀ hm, smul_neg]
    apply congrFun _ i
    abel

/-- Solve triangular system in two applications of `complete`. -/
public theorem solve (d : WaveData ι) (w : ℋ ℝ) (g f : ℋ (Field ι))
    (hw : d.s.K.Modt w)
    (cg : ∀ y : ℋ (X 4), Ev (y ∈ d.s.med ∧ y 0 = d.z) → Local d.s w d.width g y)
    (cf : ∀ y : ℋ (X 4), Ev (y ∈ d.s.med) → Local d.s w d.width f y)
    (cl : d.late → Ev (∀ y ∈ d.s.med, (y 0 = d.z → g y = 0) ∧ (y 0 ≤ d.z → f y = 0))) :
    ∃ u : ℋ (Field ι),
      (∀ y : ℋ (X 4), Ev (y ∈ d.s.box) → Local d.s (size d.s w) (2*d.width) u y) ∧
      Ev (∀ y ∈ d.s.box, y 0 = d.z → u y = g y) ∧
      (d.late → Ev (∀ y ∈ d.s.box, y 0 ≤ d.z → u y = 0)) ∧
      (View.of d.s.K d.s.box).Null (d.P.act (osc d.s.M d.φ u) - osc d.s.M d.φ f) := by
  have src (i : Bool) : d.Amp (d.source f i) w := by
    intro y hy
    apply Piece.source
    refine Piece.of_local (cf y hy.here.med) hy ?_ i
    intro hl
    evt [cl hl, hy.here.med] with h hy
    exact (h y hy).2

  have trace (i : Bool) : d.Trace (Twin.row i g) w := by
    intro y hy hz
    refine Piece.of_local (cg y (Ev.and_iff.mpr ⟨hy.here.med, hz⟩)) hy ?_ i
    intro hl
    evt [cl hl, hy.here.med, hz] with h hy hz; exact fun _ => (h y hy).1 hz
  have trace₂ : d.Trace (Twin.row true g) (size d.s w) :=
    fun y hy hz => (trace true y hy hz).mono (d.enlarged _)

  obtain ⟨u, p⟩ := complete (src false) (trace false)
  have hu := (p 0).amp
  obtain ⟨v, q⟩ := complete (second_amp hu (src true)) trace₂
  have hv := (q 0).amp
  refine ⟨Twin.join u v, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have h := Tube.of_box hy
    exact ((hu y h).mono (d.enlarged _)).join (hv y h) h
  · refine Ev.forall_imp.mpr fun y hy => ?_
    have h := Tube.of_box hy
    evt [(p 0).trace y h, (q 0).trace y h] with p q
    intro hz
    funext ⟨b, i⟩; rw [Twin.join, p hz, q hz]; cases b <;> rfl
  · intro hl
    refine Ev.forall_imp.mpr fun y hy => ?_
    have h := Tube.of_box hy
    evt [(hu y h).quiet, (hv y h).quiet] with hu hv
    intro hz
    funext i; rw [Twin.join, hu (.inr ⟨hl, hz⟩), hv (.inr ⟨hl, hz⟩)]; simp
  · intro n b y hy
    have h : d.Tube y := Tube.of_box hy
    have hw₂ : d.s.K.Modt (size d.s w) := by
      unfold size
      dominance only [hw, d.s.M_mod, d.s.S_mod]
    have hj := join_sym (null_est p h hw b) (null_est q h hw₂ b)
    simp only [View.of, one_mul]
    apply (hj.lower le_top).congr
    apply h.germ
    intro z hz
    evt [(hu z hz).sm, (hv z hz).sm, hz.here.ph.sm, d.s.freq_ne] with hu hv hφ hn
    exact residual hu hv hφ hn f

end WaveData
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab
