module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Far
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraMove
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnSmooth
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Zoom
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.ModelProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Shooting estimates

From the hypotheses `Packet`, we prove:

* Tracking of the transition map and gauge (`path`, `frame`);
* Control on future connection fields (`connection`);
* Success of the exact construction (`ready`);
* Tangential Weyl control at the cut (`curvature`).

All estimates (including for the ODE) are local. Error prices
are given by powers of `toll` and the size α, with a twin
difference factor d.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped SmoothBranching.Ultra.Grow

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Tracking through a living ODE leg

`Track.flow` estimates two perturbed trajectories (and asserts their life)
given one reference trajectory and vector-field bounds in its microhalo.

Proof finds a common flow for all three. Add two static parameters for
interpolation. Sample at (0,0), (ε,0), (ε,εd); because the vector-field
errors along each edge have jets priced at the respective edge length,
there is a simple interpolant with bounded jets. Ordinary ODE perturbation
yields bounded flow jets; so the edge prices survive composition.
-/

section TrackFlow

open SmoothBranching.Ultra Set

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Ramp

private abbrev P := ℝ × ℝ
private abbrev V (E : Type) := ℝ × E → E
private abbrev Data (E : Type) := ℝ × E × ℝ

private def pin (u : P) (p : Data E) : Data (P × E) :=
  (p.1, (u, p.2.1), p.2.2)

section

variable [CompleteSpace E] {V' : V (P × E)} {v : V E} {u : P}

private def Slice (V' : V (P × E)) (v : V E) (u : P) : Prop :=
  (∀ z, (V' z).1 = 0) ∧ ∀ r y, V' (r, u, y) = (0, v (r, y))

private lemma Slice.lift (h : Slice V' v u) {s t : ℝ} {x : E}
    (hl : (odeC v).Lives s x t)
    (hc : ∀ r ∈ uIcc s t, ContDiffAt ℝ 1 V' (r, u, (odeC v).flow s x r)) :
    (odeC V').Lives s (u, x) t ∧ ∀ r ∈ uIcc s t,
      (odeC V').flow s (u, x) r = (u, (odeC v).flow s x r) := by
  let γ (r : ℝ) := (u, (odeC v).flow s x r)
  have e : γ s = (u, x) := Prod.ext rfl (Evolution.flow_self ..)
  have a : (odeC V').Sol γ (uIcc s t) := by
    intro r hr
    refine ⟨hc r hr, ?_⟩
    dsimp only [γ]
    rw [h.2]
    exact (hasDerivWithinAt_const ..).prodMk ((odeC_good v).sol_segment hl r hr).2
  refine ⟨⟨γ, a, e⟩, fun r hr => ?_⟩
  rw [← e]
  exact (odeC_good V').eq_of_sol isPreconnected_Icc a left_mem_uIcc hr

private lemma Slice.project (h : Slice V' v u) {p : Data E}
    (hl : pin u p ∈ (odeC V').flowSet) :
    p ∈ (odeC v).flowSet ∧ (odeC v).flowMap p = ((odeC V').flowMap (pin u p)).2 := by
  obtain ⟨s, x, t⟩ := p
  let γ := (odeC V').flow s (u, x)
  have e : γ s = (u, x) := Evolution.flow_self ..
  have a : (odeC V').Sol γ (uIcc s t) := (odeC_good V').sol_segment hl
  have d (r) (hr : r ∈ uIcc s t) :
      HasDerivWithinAt (fun z => (γ z).1) 0 (uIcc s t) r := by
    rw [← h.1 (r, γ r)]
    exact hasFDerivAt_fst.comp_hasDerivWithinAt _ (a r hr).2
  have b : (odeC v).Sol (fun z => (γ z).2) (uIcc s t) := by
    intro r hr
    have hr₀ := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => (0 : P)) d (C := 0) (fun _ _ => by simp) left_mem_uIcc hr
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, e] at hr₀
    have m : γ r = (u, (γ r).2) := Prod.ext hr₀ rfl
    obtain ⟨hc, hd⟩ := a r hr
    change ContDiffAt ℝ 1 V' _ at hc
    rw [m] at hc hd
    rw [h.2] at hd
    have hd' := hasFDerivAt_snd.comp_hasDerivWithinAt _ hd
    refine ⟨?_, hd'⟩
    have hh : ContDiffAt ℝ 1 (fun z : ℝ × E => (V' (z.1, u, z.2)).2) (r, (γ r).2) :=
      (hc.comp (f := fun z : ℝ × E => (z.1, u, z.2)) (r, (γ r).2)
        (contDiffAt_id.fst.prodMk (contDiffAt_const.prodMk contDiffAt_id.snd))).snd
    simp only [h.2] at hh
    exact hh
  refine ⟨⟨_, b, congrArg Prod.snd e⟩, ?_⟩
  have hr := (odeC_good v).eq_of_sol isPreconnected_Icc b left_mem_uIcc right_mem_uIcc
  rw [e] at hr
  exact hr

end

variable {d ε : Hy ℝ} {k : ℕ} {x : Hy X}

/-- Return to the original ODE after extended-system estimates. -/
private lemma descend [CompleteSpace E] {u : Hy P} {V' : Hy (V (P × E))} {v : Hy (V E)}
    {f : Hy (X → Data E)} (hs : Ev (Slice V' v u))
    (hf : Center k (fun z => pin u (f z)) x)
    (hl : Ev (pin u (f x) ∈ (odeC V').flowSet)) :
    Ev (f x ∈ (odeC v).flowSet) ∧
    Ev ((fun z => (odeC v).flowMap (f z)) =ᶠ[𝓝 x]
      fun z => ((odeC V').flowMap (pin u (f z))).2) := by
  constructor
  · filter_upwards [hs, hl] with _ hs hl
    exact (hs.project hl).1
  · filter_upwards [hs, hl, hf.cd] with _ hs hl hc
    filter_upwards [hc.continuousAt.eventually ((odeC_good V').isOpen_flowSet.mem_nhds hl)]
      with z hz
    exact (hs.project hz).2

private def mark (d ε : ℝ) : Bool → P
  | false => (ε, 0)
  | true => (ε, ε * d)

private def ramp (d ε : ℝ) (v : V E) (w : Bool → V E) : V (P × E) :=
  fun z =>
    let y := (z.1, z.2.2)
    (0, v y + z.2.1.1 • ε⁻¹ • (w false y - v y)
            - z.2.1.2 • (ε * d)⁻¹ • (w false y - w true y))

variable {v : Hy (V E)} {w : Hy (Bool → V E)}

private lemma zero : Ev (Slice (ramp d ε v w) v 0) :=
  .of_forall ⟨fun _ => rfl, fun _ _ => by simp [ramp]⟩

private lemma marks (he : Ev (ε ≠ 0)) (hd : Ev (d ≠ 0)) (i : Bool) :
    Ev (Slice (ramp d ε v w) (w i) (mark d ε i)) := by
  filter_upwards [he, hd] with _ he hd
  refine ⟨fun _ => rfl, fun _ _ => ?_⟩
  cases i <;>
    simp only [ramp, mark, zero_smul, smul_inv_smul₀ he,
      smul_inv_smul₀ (mul_ne_zero he hd), sub_zero, add_sub_cancel, sub_sub_cancel]

private lemma priceMarks (he : ε ≺ 1) (hd : d ≲ 1) :
    Track d k ε (fun _ => 0) (fun i _ => mark d ε i) x := by
  refine ⟨he, .const _, ?_⟩
  simp only [sub_zero]
  have a : Twin d k ε (fun _ _ => ε) x :=
    .single (.const (by simp only [Real.norm_eq_abs]; ugrow []))
  have b : Twin d k ε (fun i _ => (mark d ε i).2) x := by
    refine .const (c := fun i => (mark d ε i).2) (fun i => ?_) ?_
    · cases i <;> simp only [mark, Real.norm_eq_abs] <;> ugrow [hd]
    · simp only [mark, Real.norm_eq_abs]
      ugrow []
  refine (a.prodMk b).congr fun i => ?_
  cases i <;> exact .of_forall (.of_forall fun _ => rfl)

private lemma scale {f : Hy (X → E)} {a : Hy (X → ℝ)} (hf : J k ε f x)
    (ha : J k 1 a x) :
    J k 1 (fun z => a z • ε⁻¹ • f z) x :=
  (ha.smul (hf.const_smul (.refl _)) (.const _)).mono (by ugrow [])

private lemma rampJet {x : Hy (ℝ × P × E)}
    (ht : Track d k ε v w (x.1, x.2.2)) (hv : J k 1 v (x.1, x.2.2))
    (hm : Near (𝓝 0) x.2.1) :
    J k 1 (ramp d ε v w) x := by
  have h := Center.id (k := k) (x := x)
  have a := h.snd.fst.visible hm
  have b := h.fst.prod h.snd.snd
  exact JetAt.zero.prodMk <| ((hv.pre b).add (scale ((ht.dev false).pre b) a.fst.jet)).sub
    (scale (ht.diff.pre b) a.snd.jet)

variable [CompleteSpace E]

/-- Flow estimates at the zero slice and nearby. -/
private lemma perturb {V' : Hy (V (P × E))} {s t : Hy ℝ} {x : Hy E}
    (hk : 2 ≤ k) (hs : Ev (Slice V' v 0)) (hl : Ev ((odeC v).Lives s x t)) (hd : t - s ≲ 1)
    (hj : ∀ r : Hy ℝ, Ev (r ∈ uIcc s t) →
      ∀ y : Hy (ℝ × P × E), Close y (r, 0, (odeC v).flow s x r) → J k 1 V' y)
    (q : Hy (Data (P × E))) (hq : Close q (s, (0, x), t)) :
    Ev (q ∈ (odeC V').flowSet) ∧ J k 1 (fun z => (odeC V').flowMap z - (0, x)) q := by
  have hk' : 1 ≤ k := Nat.le_trans (by decide) hk
  have hc : Ev (∀ r ∈ uIcc s t, ContDiffAt ℝ 1 V' (r, 0, (odeC v).flow s x r)) := by
    refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
    simpa only [Nat.cast_one] using ((hj r hr _ (.refl _)).lower hk').cd
  have ha := (hs.and (hl.and hc)).mono fun h => h.1.lift h.2.1 h.2.2
  have hj' (r : Hy ℝ) (hr : Ev (r ∈ uIcc s t)) (y : Hy (ℝ × P × E))
      (hy : Close y (r, (odeC V').flow s (0, x) r)) : J k 1 V' y := by
    refine hj r hr y (Near.congr hy ?_)
    filter_upwards [ha, hr] with _ ha hr
    rw [ha.2 r hr]
  let D : Hy (Set (ℝ × P × E)) := {p | ContDiffAt ℝ 1 V' p}
  have leg : Move.Leg .base D V' s (0, x) t :=
    .of_base (.of_forall (odeC_good _)) (ha.mono fun h => h.1) hd
      fun r hr => (hj' r hr _ (.refl _)).lower hk'
  have h := leg.perturb hk (fun r hr y hy => by
    have j := hj' r hr y (.of_strict (Budget.strict_base.mp hy))
    refine ⟨?_, j⟩
    change Ev (ContDiffAt ℝ 1 V' y)
    simpa only [Nat.cast_one] using (j.lower hk').cd) (Budget.strict_base.mpr hq.strict)
  exact ⟨h.1, h.2.2⟩

end Ramp

open Ramp

/-- Flow through two small perturbations with a difference price.
Center trajectory given by the flight of `v` from endpoint data `f x`. -/
theorem Track.flow [CompleteSpace E]
    {d ε : Hy ℝ} {k : ℕ} {v : Hy (ℝ × E → E)} {w : Hy (Bool → ℝ × E → E)}
    {x : Hy X} {f : Hy (X → ℝ × E × ℝ)} {g : Hy (Bool → X → ℝ × E × ℝ)}
    (h : Track d k ε f g x) (hk : 1 ≤ k)
    (he : Ev (ε ≠ 0)) (hd : Ev (d ≠ 0)) (hdb : d ≲ 1)
    (hl : Ev (f x ∈ (odeC v).flowSet)) (ht : (f x).2.2 - (f x).1 ≲ 1)
    (hv : ∀ r : Hy ℝ, Ev (r ∈ uIcc (f x).1 (f x).2.2) →
      ∀ y : Hy (ℝ × E), Close y (r, (odeC v).flow (f x).1 (f x).2.1 r) →
      Track d (k + 1) ε v w y ∧ J (k + 1) 1 v y) :
    (∀ i : Bool, Ev (g i x ∈ (odeC (w i)).flowSet)) ∧
    Track d k ε (fun z => (odeC v).flowMap (f z))
      (fun i z => (odeC (w i)).flowMap (g i z)) x := by
  let V' : Hy (Ramp.V (P × E)) := ramp d ε v w
  have hv₀ : Ev (Slice V' v 0) := Ramp.zero
  have p := perturb (Nat.succ_le_succ hk) hv₀
    (x := (f x).2.1) hl ht fun r hr y hy => by
      obtain ⟨a, b⟩ := hv r hr _ (hy.fst.prodMk hy.snd.snd)
      exact rampJet a b (hy.snd.fst.near_left (.const _))
  have H : Track d k ε (fun z => pin 0 (f z)) (fun i z => pin (mark d ε i) (g i z)) x :=
    h.fst.prod (((priceMarks h.small hdb).prod h.snd.fst).prod h.snd.snd)
  have A := descend hv₀ H.center (p _ (.refl _)).1
  have B (i : Bool) := descend (marks (v := v) (w := w) he hd i)
    (H.side i) (p _ (H.close i)).1
  refine ⟨fun i => (B i).1, ?_⟩
  have h' := (H.post (r := fun z => (odeC V').flowMap z - (0, (f x).2.1))
    fun q hq => (p q hq).2).add ((Center.const (0, (f x).2.1)).track h.small)
  simp only [sub_add_cancel] at h'
  exact h'.snd.congr A.2 fun i => (B i).2

end TrackFlow

@[expose] public section
open scoped AP.Reg

open AP hiding Pt
open AP.Bundle

/-! ## An exact guiding trajectory

Our base ODE differs from the flight ODE by using the model
for the past data, and inserting the residual (radial column)
as an inhomogeneous term in the desired radial components.
-/

section Guide

/-- Desired extra radial terms. -/
def forcedA (a : V 3) (p : Pt) := (residual a p).1.1 dw
def forcedN (a : V 3) (p : Pt) := (residual a p).1.2 dw

def guidePush (a : V 3) (v : ℝ × Vehicle) : Vehicle :=
  let p := v.2.1
  let q := v.2.2.1
  let g := v.2.2.2
  (dw, velocity (ratio p q) q.x q.q (modelConn a q) g (phaseAt a p)
    (forcedA a p) (radialN p.x + forcedN a p))

def guide (a : V 3) (p : Pt) : Vehicle := (p, reference a p, referenceG a p)

def guideLaunch (a : V 3) (p : Pt) := guide a (atX p 1)

breg cd_modelState [V 3, Pt] : modelState if (fun _ (p : Pt) => p.q ≠ 0) := by
  intros; unfold modelState; ap_reg; assumption

breg cd_modelConn [V 3, Pt] : modelConn if (fun _ (p : Pt) => p.q ≠ 0) := by
  intros; unfold modelConn; ap_reg; assumption

breg cd_modelCode [V 3, Pt] : modelCode if (fun _ (p : Pt) => Valid p.x p.q) := by
  intros; rename_i h
  unfold modelCode
  ap_reg
  · exact h.u
  · exact h

namespace Lit
variable {p : Pt} (h : Lit p)
include h

lemma cd_residual (a) : ContDiffAt ℝ ∞ (residual a) p := by
  apply ContDiffAt.sub
  · apply cd_transport
    · ap_reg; exact h
    · ap_reg; exact ⟨h.red_pos, h.q⟩
    · ap_reg; exact h.ref_valid a
  · ap_reg; exact h.valid

lemma cd_guidePush (a) :
    ContDiffAt ℝ ∞ (guidePush a) (p.x, guide a p) := by
  have hc := h.cd_residual a
  unfold guide guidePush forcedA forcedN
  ap_reg
  · exact (h.ref_valid a).u
  · exact ⟨h.red_pos.ne', h.q⟩
  · exact h.x.ne'
  · exact ⟨ratio_ne _ _, h.ref_valid a, by rw [det_model]; exact one_ne_zero⟩

lemma rad_forcedA (a) : forcedA a p = (reflected a p).1.1 dw := by
  change (reflected a p).1.1 dw - (modelCode (-a) p).1.1 dw = _
  rw [(adapted_model h.q (-a)).radA, sub_zero]

lemma rad_forcedN (a) :
    radialN p.x + forcedN a p = (reflected a p).1.2 dw := by
  change _ + ((reflected a p).1.2 dw - (modelCode (-a) p).1.2 dw) = _
  rw [(adapted_model h.q (-a)).radN, add_sub_cancel]

lemma guide_deriv (a) :
    HasDerivAt (fun x => guide a (atX p x))
      (guidePush a (p.x, guide a p)) p.x := by
  have hv := velocity_left (ratio_ne p (reference a p)) (h.ref_valid a)
    (s := modelConn a (reference a p)) (by rw [det_model]; exact one_ne_zero)
    (h.detG a) _ (fderiv ℝ (referenceG a) p dw) _ (h.d_ref_vertical a)
  simp only [guidePush, guide]
  rw [h.rad_forcedA, h.rad_forcedN, reflected, transport_A, transport_N, modelForms, hv]
  have hd := ((h.diff_ref a).hasFDerivAt.prodMk (h.diff_G a).hasFDerivAt)
  have hd' : HasFDerivAt _ _ (atX p p.x) := hd
  have dx := atX_deriv p p.x
  exact dx.prodMk (hd'.comp_hasDerivAt (f := atX p) p.x dx)

end Lit

open Set

lemma guide_flow {p : Pt} (h : ∀ x ∈ uIcc 1 p.x, Lit (atX p x)) (a) :
    (odeC (guidePush a)).Lives 1 (guideLaunch a p) p.x ∧
    (odeC (guidePush a)).flow 1 (guideLaunch a p) p.x = guide a p := by
  have hs : (odeC (guidePush a)).Sol (fun x => guide a (atX p x)) (uIcc 1 p.x) :=
    fun x hx =>
      ⟨((h x hx).cd_guidePush a).of_le (show 1 ≤ ∞ by simp),
        ((h x hx).guide_deriv a).hasDerivWithinAt⟩
  exact ⟨⟨_, hs, rfl⟩,
    (odeC_good _).eq_of_sol isPreconnected_uIcc hs left_mem_uIcc right_mem_uIcc⟩

end Guide

open SmoothBranching.Ultra Set

/-! ## Hypotheses

The input bounds on past data are in ordinary cylinder jets (no
zoom; we are well away from x=0), priced relative to the linear
Kerr and critical models. Initially given at regular angles,
we transfer them to any limiting angle ≠ 0 using homogeneity.
-/

structure Packet (A : Hy ℝ) (a : Hy (V 3)) (d α : Hy ℝ) (k : ℕ)
    (s : Hy (Bool → Raw)) (H K : Hy (Bool → Crit)) : Prop
    extends Regime A a d α where
  past : Ev (∀ i, Works (Wing.past.domain A) (s i))
  profiles : Ev (∀ i, (H i).Good ∧ (K i).Good ∧ Crit.Flip (H i) (K i))
  critReg {p : Hy Pt} :
    Ev (p.Work ∧ p.Regular) → Twin d (k + 1) α H p
  errorsReg {p : Hy Pt} :
    Ev (Port A p ∧ p.Regular) →
    Twin d (k + 2) (α * toll p) (fun i => connErr a (s i)) p ∧
    Twin d k (α * toll p ^ 2) (fun i => weylErr a (H i) (s i)) p

lemma cyl_model (a p) : cyl (lk a) p = modelState a p := by
  let q : AP.Pt := ((1, p.x), p.q)
  have he : p.ap = q.zoom (sizeV p) := by
    refine Prod.ext (Prod.ext (mul_one _).symm ?_) rfl
    change p.ap.w = (sizeV p)⁻¹ * p.x
    rw [ap_w, mass_eq, mul_comm]
  rw [cyl_eq, lk, he, KP.model_zoom _ _ (sizeV_ne _), ← mass_eq, mul_one]
  unfold KP.model modelState lin
  rw [KP.axial_smul, KP.axial_smul, smul_dotProduct, smul_dotProduct]
  change KP.modelAt _ p.x _ _ = _
  apply congrArg₂
  · simp [kh, spinPair, axis, q, AP.Pt.u]
  · simp [ih, kh, spinPair, axis, q, AP.Pt.u]

lemma conn_error (a s p) : connErr a s p = backdrop s p - modelConn a p := by
  rw [connErr, cyl_model]
  rfl

section
variable {p : Pt} {r : ℝ}

private lemma scale_crit (hr : 0 < r) {H : Crit} (h : H.Good) (hw : p.Work) :
    H (swing r p) = H p := by
  change H (p.1, (r : ℂ) • p.q) = _
  rw [Complex.coe_smul]
  exact h.homog p hw r hr

private lemma scale_cyl (hr : 0 < r) {s : Raw} (he : EquivAt s p.ap) :
    cyl s (swing r p) = cyl s p := by
  rw [cyl_turn (Complex.ofReal_ne_zero.mpr hr.ne') he, State.turn_real_eq hr.ne']

private lemma scale_model (a : V 3) (hr : 0 < r) (hq : p.q ≠ 0) :
    cyl (lk a) (swing r p) = cyl (lk a) p := by
  let := KP.modelTheory
  exact scale_cyl hr (KP.ModelTheory.equiv _ _ _ hq)

end

private lemma normalize {p : Hy Pt} {x : ℝ} {u : Q} (h : Far p x u) :
    ∃ r : ℝ, 0 < r ∧ Ev (swing r p).Regular := by
  have hu := norm_pos_iff.mpr h.uv
  let r := ‖u‖⁻¹
  have hr : 0 < r := inv_pos.mpr hu
  refine ⟨r, hr, ?_⟩
  have hn := ((Near.const (r : ℂ)).smul h.nu).norm
  have he : ‖(r : ℂ) • u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ hu.ne'
  rw [he] at hn
  exact hn.mem (Icc_mem_nhds (by norm_num) (by norm_num))

private lemma swing_center (c : ℂ) {p : Hy Pt} {k : ℕ} : Center k (swing c) p := by
  have h := (Center.id (k := k) (x := p)).jet.map (swingL c)
  simp only [map_sub] at h
  exact ⟨h⟩

namespace Packet

variable {A : Hy ℝ} {a : Hy (V 3)} {d α : Hy ℝ} {k : ℕ}
  {s : Hy (Bool → Raw)} {H K : Hy (Bool → Crit)}
  (P : Packet A a d α k s H K)
  {p : Hy Pt} {x : ℝ} {u : Q}
include P

lemma axis : SmallAxis a α := ⟨P.pos, P.small, P.spin⟩

lemma crit (h : Far p x u) : Twin d (k + 1) α H p := by
  obtain ⟨r, hr, he⟩ := normalize h
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hw : Ev ((swing r p).Work ∧ (swing r p).Regular) := by
    filter_upwards [h.work, he] with _ hw he
    obtain ⟨hx, hu⟩ := hw.self_of_nhds
    exact ⟨⟨Ioo_subset_Icc_self hx, smul_ne_zero hc hu⟩, he⟩
  refine ((P.critReg hw).comp_right (swing_center r).jet).congr fun i => ?_
  filter_upwards [h.work, P.profiles] with _ hw g
  filter_upwards [hw] with z hz
  exact (scale_crit hr (g i).1 ⟨Ioo_subset_Icc_self hz.1, hz.2⟩).symm

lemma errors (h : Far p x u) (hp : Ev (Port A p)) :
    Twin d (k + 2) (α * toll p) (fun i => connErr a (s i)) p ∧
    Twin d k (α * toll p ^ 2) (fun i => weylErr a (H i) (s i)) p := by
  obtain ⟨r, hr, he⟩ := normalize h
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨c, w⟩ := P.errorsReg ((hp.mono fun hp => hp.turn hc).and he)
  refine ⟨(c.comp_right (swing_center r).jet).congr fun i => ?_,
    (w.comp_right (swing_center r).jet).congr fun i => ?_⟩
  · filter_upwards [hp, P.past] with _ hp hw
    filter_upwards [hp.eventually_here] with z hz
    rw [connErr, connErr, scale_cyl hr ((hw i).equiv _ hz.domain), scale_model a hr hz.q]
  · filter_upwards [hp, P.past, P.profiles, h.work] with _ hp hw g hu
    filter_upwards [hp.eventually_here, hu] with z hz hu
    rw [weylErr, weylErr, scale_cyl hr ((hw i).equiv _ hz.domain), scale_model a hr hz.q,
      scale_crit hr (g i).1 ⟨Ioo_subset_Icc_self hu.1, hu.2⟩]
    rfl

private lemma fields (h : Far p x u) (hp : Ev (Port A p)) :
    Escort d (k + 2) (α * toll p) (modelConn a) (fun i => backdrop (s i)) p (linC 0 x 0) := by
  have v := h.vconn P.axis (k := k + 2)
  exact ⟨⟨h.eps P.axis, v.center, (P.errors h hp).1.congr fun _ =>
    .of_forall (.of_forall fun _ => (conn_error ..).symm)⟩, v.near⟩

/-! ## Chasing the reference leg -/

section Chase
open SmoothBranching.Ultra.Extensions

variable (h : Far p x u) (r : Ev (Runway A p))
include h r

lemma outer {q : Hy Pt} (hq : Close q (reference a p)) :
    Escort d (k + 2) (α * toll p) (modelConn a) (fun i => backdrop (s i)) q (linC 0 (2 - x) 0) :=
  (P.fields (h.after P.axis r hq) (h.in_port P.axis r hq)).weaken
    (.mul .rfl (toll_move (h.after_time hq))) (h.eps P.axis)

lemma start :
    Escort d (k + 2) (α * toll p) red (fun i => padBoost a (s i)) p (1 / 2) ∧
    Track d (k + 2) (α * toll p) (guide a) (fun i => pad a (s i)) p := by
  have he := h.eps P.axis
  have hc := (P.outer h r (.refl _)).pre (h.ref_center P.axis)
  have hi := ((h.shift_x a).escort he).prod hc
  have hd : det (2 - x) (linC 0 (2 - x) 0) ≠ 0 := by rw [det_linC]; exact one_ne_zero
  have hx : 2 - x ≠ 0 := (h.after P.axis r (.refl _)).xv.1.ne'
  have boost₀ := ((h.vred.escort he).prod hi).map
    (fun y => boost y.1 y.2.1 y.2.2) (by ap_reg; exact ⟨by norm_num, hx, hd⟩)
  have boost₁ := (boost₀.track.recenter (h.boost_gap P.axis)).escort
    (h.vred (k := 0)).near
  refine ⟨boost₁, ?_⟩
  have beta₀ := hi.map (fun y => beta y.1 y.2) (by ap_reg; exact hd)
  have eb : Ev (refB a =ᶠ[𝓝 p] fun z => beta (reference a z).x
      (modelConn a (reference a z))) := by
    filter_upwards [h.lights] with _ hl
    filter_upwards [hl] with z hz
    exact (hz.ref_beta _).symm
  have beta₁ := beta₀.congr eb (fun _ => .of_forall .rfl)
  have g := (boost₁.prod beta₁).map (fun y => gauss y.1 y.2) (by ap_reg; norm_num)
  exact (Center.id.track he).prod (((h.ref_center P.axis).track he).prod g.track)

omit r in
private lemma targets :
    Escort d (k + 2) (α * toll p)
      (fun z => (forcedA a z, radialN z.x + forcedN a z))
      (fun _ z => (0, radialN z.x)) p (0, radialN x) := by
  have hc := (h.vx (k := k + 2)).map radialN (by ap_reg; exact h.xv.1.ne')
  have hl := (h.residual_bound (k := k + 2) P.axis).fst
  let L := ContinuousLinearMap.apply ℝ M2 dw
  have hA : J (k + 2) (α * toll p) (forcedA a) p := hl.fst.map L
  have hN : J (k + 2) (α * toll p) (forcedN a) p := hl.snd.map L
  refine (((Visible.const (0 : M2)).prod hc).escort (h.eps P.axis)).recenter ?_
  have hh (x y : M2) : x - (x + y) = -y := by rw [← sub_sub, sub_self, zero_sub]
  exact (hA.neg.prodMk hN.neg).congr (.of_forall (.of_forall fun _ =>
    Prod.ext (zero_sub _) (hh _ _)))

/-- Tracking the ODE vector field near the guide. -/
lemma vector {y : Hy (ℝ × Vehicle)} (hy : Close y (p.x, guide a p)) :
    Track d (k + 2) (α * toll p) (guidePush a) (fun i => push a (s i)) y ∧
    J (k + 2) 1 (guidePush a) y := by
  have hp : Close y.2.1 p := hy.snd.fst
  have hq : Close y.2.2.1 (reference a p) := hy.snd.snd.fst
  have hg : Close y.2.2.2 (referenceG a p) := hy.snd.snd.snd
  have f := h.close hp
  have g := h.after P.axis r hq
  have i := (Center.id (x := y) (k := k + 2)).snd
  have he := h.eps P.axis
  have ht : Near (𝓝 (Real.log (flatR x))) (y.2.2.1.t - y.2.1.t) := by
    have hb : Near (𝓝 0) (y.2.1.t - p.t) := hp.fst.fst
    simpa only [sub_zero, sub_sub_sub_cancel_right] using (h.after_time hq).sub hb
  -- Common fields.
  have R := ((i.snd.fst.fst.fst.sub i.fst.fst.fst).visible ht).map Real.exp (by ap_reg)
  have X := (g.vx.prod g.vu).pre i.snd.fst
  have V := (f.vphase P.axis).pre i.fst
  have G := i.snd.snd.visible (hg.near_left (h.vg (k := 0) P.axis).near)
  -- Perturbed inputs.
  have S := (P.outer h r hq).pre i.snd.fst
  have T := ((P.targets f).pre i.fst).weaken (.mul .rfl (toll_move hp.fst.fst)) he
  have O := (((R.prod X).escort he).prod S).prod (((G.prod V).escort he).prod T)
  have e := O.map (fun z => (dw, velocity z.1.1.1 z.1.1.2.1 z.1.1.2.2 z.1.2
    z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2)) (by
      ap_reg
      dsimp only
      exact ⟨(Real.exp_pos _).ne', ⟨g.xv.1.ne', g.uv⟩, by rw [det_linC]; exact one_ne_zero⟩)
  exact ⟨e.track, e.visible.jet⟩

omit P in
private lemma along {z : Hy ℝ} (hz : Ev (z ∈ uIcc 1 p.x)) :
    (∃ x', Far (atX p z) x' u) ∧ Ev (Runway A (atX p z)) := by
  have hr : Ev (Runway A (atX p z)) := by
    filter_upwards [r, hz] with _ hr hz
    exact hr.atX_here hz
  obtain ⟨x', ⟨l, r⟩, hx⟩ := isCompact_Icc.exists_near (x := (atX p z).x)
    (hr.mono fun hr => Ioo_subset_Icc_self hr.x)
  exact ⟨⟨x', h.late, hx, h.nu, ⟨lt_of_lt_of_le (by norm_num) l,
    lt_of_le_of_lt r (by norm_num)⟩, h.uv⟩, hr⟩

private lemma staged :
    Track d (k + 1) (α * toll p) (fun z => ((1 : ℝ), guideLaunch a z, z.x))
      (fun i z => (1, launch a (s i) z, z.x)) p := by
  have N := Center.id (k := k + 2) (x := p)
  have i : Center (k + 2) (fun z => atX z 1) p :=
    (N.fst.fst.prod (.const 1)).prod N.snd
  obtain ⟨⟨_, h₁⟩, r₁⟩ := along h r (.of_forall left_mem_uIcc)
  have he := h.eps P.axis
  exact (((Center.const 1).track he).prod
    (((P.start h₁ r₁).2.pre i).prod (N.fst.snd.track he))).lower (Nat.le_succ _)

section
attribute [local irreducible] guide guideLaunch guidePush launch push
attribute [local semireducible] flight

/-- Tracking the shot through k+1 jets (allows differentiation later). -/
lemma chase :
    (∀ i : Bool, Ev (lives a (s i) p)) ∧
    Track d (k + 1) (α * toll p) (guide a) (fun i => flight a (s i)) p := by
  have ref : Ev (∀ z, Runway A z →
      (odeC (guidePush a)).Lives 1 (guideLaunch a z) z.x ∧
      (odeC (guidePush a)).flow 1 (guideLaunch a z) z.x = guide a z) := by
    filter_upwards [runway_lit P.large] with _ hr
    exact fun z hz => guide_flow (fun _ hx => hr _ (hz.atX_here hx)) a
  have ht : p.x - 1 ≲ 1 := AuxJet.near_real (h.nx.sub (.const 1))
  have hd := P.pair.mono fun h => h.1.ne'
  have hdb : d ≲ 1 := .of_le (P.pair.mono fun h => h.1.le) (P.pair.mono fun h => h.2)
  have out := (P.staged h r).flow (v := guidePush a) (w := fun i => push a (s i))
    (Nat.succ_pos _) (P.pos.mono fun ha => mul_ne_zero ha.ne' (toll_pos _).ne')
    hd hdb ((ref.and r).mono fun hh => (hh.1 _ hh.2).1) ht
    (fun t ht y hy => by
      obtain ⟨⟨_, hf⟩, hr⟩ := along h r ht
      apply P.vector hf hr
      refine Near.congr hy ?_
      filter_upwards [ref, hr] with _ ref hr
      rw [← (ref _ hr).2]
      simp only [guideLaunch]
      rfl)
  refine ⟨out.1, out.2.congr ?_ (fun _ => .of_forall .rfl)⟩
  filter_upwards [ref, r] with _ ref r
  filter_upwards [r.eventually_here] with z hz
  exact (ref _ hz).2.symm

end

lemma path :
    Track d (k + 1) (α * toll p) (reference a) (fun i => landing a (s i)) p :=
  (P.chase h r).2.snd.fst

lemma frame :
    Escort d (k + 1) (α * toll p) (referenceG a) (fun i => gauge a (s i)) p (gauss (1 / 2) 0) :=
  ⟨(P.chase h r).2.snd.snd, (h.vg (k := 0) P.axis).near⟩

private lemma delay :
    Escort d (k + 1) (α * toll p)
      (fun z => ratio z (reference a z))
      (fun i z => ratio z (landing a (s i) z))
      p (Real.exp (Real.log (flatR x))) := by
  have N : Center (k + 1) (fun z => -z.t) p := by
    simpa only [zero_sub] using (Center.const 0).sub
      (Center.id (k := k + 1) (x := p)).fst.fst
  have t := (P.path h r).fst.fst.add (N.track (h.eps P.axis))
  -- subtraction has been written as addition
  have hm := (h.shift_t (k := 0) a).near
  simp only [ratio, sub_eq_add_neg] at hm ⊢
  exact (t.escort hm).map Real.exp (by ap_reg)

/-! The transformed forms. -/

attribute [local irreducible] carry encode reference referenceG in
lemma form :
    Escort d k (α * toll p) (fun z => (modelCode (-a) z).1)
      (fun i z => (crossed a (s i) z).1) p (encode x u (linC 0 x 0)) := by
  have f := P.path h r
  have g := P.frame h r
  have lim := h.after P.axis r (.refl _)
  have X := f.fst.snd.escort lim.nx
  have U := f.snd.escort lim.nu
  have B := f.after fun _ => P.outer h r
  have Z := ((X.prod U).prod B).map (fun y => encode y.1.1 y.1.2 y.2)
    (by ap_reg; exact ⟨lim.xv.1.ne', lim.uv⟩)
  obtain ⟨_, L⟩ := f.fderiv
  obtain ⟨_, M⟩ := g.track.fderiv
  have inputs := ((((P.delay h r).prod g).prod Z).lower (Nat.le_succ k)).prod (L.prod M)
  have rf : Track d k (α * toll p) (fun z => (reflected a z).1)
      (fun i z => (crossed a (s i) z).1) p :=
    (inputs.map (fun y => carry y.1.1.1 y.1.1.2 y.2.1 y.2.2 y.1.2) (by ap_reg)).track
  exact ⟨rf.recenter (h.residual_bound P.axis).fst,
    (h.vforms (k := 0) P.axis.neg).near⟩

end Chase

/-! ## Future bounds and exact solution -/

omit P in
private lemma positive {S : Hy (Pt → Conn)} (h : Far p x u)
    (hs : Visible k S p (linC 0 x 0)) :
    Ev (1 / 2 ≤ det p.x (S p)) := by
  have hn := ((h.vx.prod hs).map (fun y => det y.1 y.2) (by ap_reg)).near
  dsimp only at hn
  rw [det_linC] at hn
  exact ((Near.const (1 / 2)).ev_lt hn (by norm_num)).mono fun h => h.le

attribute [local irreducible] decode carry encode

private lemma future (h : Far p x u) (r : Ev (Runway A p)) :
    Escort d k (α * toll p) (modelConn (-a)) (fun i => backdrop (recipe.collar a (s i)))
      p (linC 0 x 0) := by
  have hf := P.form h r
  have hi := (h.vx.prod (h.vu (k := k))).escort (d := d) (h.eps P.axis)
  have ho := (hi.prod hf).map (fun y => decode y.1.1 y.1.2 y.2)
    (by ap_reg; exact ⟨h.xv.1.ne', h.uv⟩)
  dsimp only at ho
  rw [decode_encode _ h.uv] at ho
  refine ho.congr ?_ fun i => .of_forall (.of_forall fun z => collar_conn _ _ z)
  filter_upwards [h.work] with _ hw
  filter_upwards [hw] with z hz
  exact (decode_encode _ hz.2 _).symm

lemma connection (h : Far p x u) (r : Ev (Runway A p)) :
    Twin d k (α * toll p) (fun i => connErr (-a) (recipe.collar a (s i))) p :=
  (P.future h r).track.err.congr fun _ => .of_forall (.of_forall fun _ => conn_error ..)

omit P in
private lemma norm_flat : ‖gauss (1 / 2) 0‖ < 4 := by
  rw [gauss, norm_smul, norm_matrix]
  norm_num [mat, M2.a, M2.b, M2.c, M2.d, ampl]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma test (h : Far p x u) (r : Ev (Runway A p)) (i : Bool) :
    Ev (Test a (s i) p) := by
  have hg := (P.frame h r).side i
  have hb := (P.start h r).1.side i
  have hq := (P.path h r).close i
  filter_upwards [h.lit, (P.chase h r).1 i,
    h.harbor_time r hq, h.in_harbor P.axis r hq, hg.near.norm.ev_lt (.const _) norm_flat,
    (Near.const (1 / 4)).ev_lt hb.near (by norm_num), positive h ((P.future h r).side i)]
    with _ hl he ht hm hg hb hd
  exact ⟨⟨hl, he, ht, hm, hg.le, fun _ => hb.le⟩, lt_of_lt_of_le (by norm_num) hd⟩

private lemma readyOne (i : Bool) : Ev (Ready A a (s i)) := by
  have hd : Ev (∀ q : Pt, Port A q → q.Regular → 1 / 2 ≤ det q.x (backdrop (s i) q)) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hp => ev_imp.mpr fun hr => ?_
    obtain ⟨_, _, h⟩ := port_far P.large hp hr
    exact positive h ((P.fields h hp).side i)
  have ht : Ev (∀ p : Pt, Runway A p → p.Regular → Test a (s i) p) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun hr => ?_
    obtain ⟨_, _, h⟩ := runway_far P.large hp hr
    exact P.test h hp i
  filter_upwards [near_atTop.mp P.large 1, P.past, hd, ht] with _ hA hp hd ht
  exact ⟨hA, hp i, hd _, ht _⟩

lemma ready : Ev (∀ i, Ready A a (s i)) := by
  filter_upwards [P.readyOne false, P.readyOne true] with _ h g
  exact fun | false => h | true => g

end Packet

/-! ## Weyl error on the cut

Here alone we need the profile flip. On x=1 the flat transition
fixes coordinates, so (for tangential jets there) the critical
discrepancy has an extra toll: it lies on the final error scale.

For the estimate we extend a formula valid on the cut, using
cancellation against the *flat transition* (and its Weyl
transformation) nearby. This way we can use ordinary jets,
restricting just once.
-/

section CutPrice

section Transfer
open scoped AP.CR

def flatG := gauss (1 / 2) 0

attribute [local irreducible] ampl

lemma swap (w : W) :
    actW flatG w = fun j => ((-2 : ℂ) ^ j.val / 4) * conj (w j.rev) := by
  apring [ampl_sq (show (0 : ℝ) < 1 / 2 by norm_num)]

lemma actW_add (g v w) : actW g (v + w) = actW g v + actW g w := by
  have h : W.bar (v + w) = W.bar v + W.bar w := by apring
  rw [actW, h, W.pull_add]; rfl

lemma weigh_add (r v w) : weigh r (v + w) = weigh r v + weigh r w := by apring

lemma weigh_smul (r t : ℝ) (w) : weigh r (t • w) = t • weigh r w := by apring

/-- Weyl transfer at the cut: r = ratio = past x-coordinate. -/
def transfer (r : ℝ) (g : M2) : W →L[ℝ] W :=
  fdCLM (fun w => r⁻¹ ^ 2 • actW g (weigh r w))
    (by intro v w; rw [weigh_add, actW_add, smul_add])
    (by intro t w; rw [weigh_smul, actW_smul, smul_comm])

lemma transfer_apply (r g w) :
    transfer r g w = r⁻¹ ^ 2 • actW g (weigh r w) := rfl

breg cd_transfer [ℝ, M2] : transfer if (fun r _ => r ≠ 0) := by
  intros; apply cd_clm; intro v
  simp only [transfer_apply]
  ap_reg
  assumption

/-- Transfer with extra factor for past mass scale. -/
def via (r : ℝ) (g : M2) := r⁻¹ • transfer r g

breg cd_via [ℝ, M2] : via if (fun r _ => r ≠ 0) := by
  intros; unfold via; ap_reg <;> assumption

variable {H K : Crit} {p : Pt}

lemma transfer_flat (h : Crit.Flip H K) (hu : p.q ≠ 0) (hx : p.x = 1) :
    via 1 flatG (H p) = K p := by
  simp [via, transfer_apply, swap]
  exact (funext (h p hu hx)).symm

lemma weyl_error (a H s p) :
    weylErr a H s p =
      (cyl s p).psi - (modelState a p).psi - mass p • H p := by
  rw [weylErr, cyl_model]; rfl

lemma weyl_split (a H s p) :
    (cyl s p).psi =
      (modelState a p).psi + weylErr a H s p + mass p • H p := by
  rw [weyl_error, add_assoc, sub_add_cancel, add_sub_cancel]

lemma Lit.collar_transfer (h : Lit p) (hx : p.x = 1) (a s) :
    (cyl (recipe.collar a s) p).psi =
      transfer (refR p) (gauge a s p) (cyl s (reference a p)).psi := by
  rw [collar_weyl]
  simp only [crossed_weyl, landing_initial _ _ hx, ref_x, h.ratio_ref, hx, inv_one, mul_one,
    weigh_one, transfer_apply]

lemma Lit.model_transfer (h : Lit p) (hx : p.x = 1) (a) :
    (residual a p).2 =
      transfer (refR p) (referenceG a p) (modelState a (reference a p)).psi -
        (modelState (-a) p).psi := by
  change (reflected a p).2 - (modelCode (-a) p).2 = _
  rw [reflected, transport_W, h.ratio_ref]
  simp only [modelCode, code, ref_x, hx, mul_one, weigh_one, transfer_apply]

end Transfer

private def critical (a : V 3) (s : Raw) (H : Crit) (p : Pt) : W :=
  (via (refR p) (gauge a s p) - via (flatR p.x) flatG) (H (reference a p)) +
    via 1 flatG (H (reference a p) - H (mirror p))

/-- Extension of the Weyl error formula off the cut: sum of the
model residual, gauge discrepancy on model, transformed past error,
and critical discrepancy. -/
private def spread (a : V 3) (s : Raw) (H : Crit) (p : Pt) : W :=
  let q := reference a p
  let r := refR p
  let g := gauge a s p
  (residual a p).2 +
  (transfer r g - transfer r (referenceG a p)) ((modelState a q).psi) +
  transfer r g (weylErr a H s q) +
  mass p • critical a s H p

private lemma spread_cut {a : V 3} {s : Raw} {H K : Crit} {p : Pt}
    (hf : Crit.Flip H K) (h : Lit p) (hx : p.x = 1) :
    weylErr (-a) K (recipe.collar a s) p = spread a s H p := by
  have hc (g) : transfer (refR p) g (mass (reference a p) • H (reference a p)) =
      mass p • via (refR p) g (H (reference a p)) := by
    rw [h.mass_ref, map_smul, via, smul_apply, smul_smul]
  simp only [spread, critical, mirror_cut hx, hx, flatR_one]
  rw [weyl_error, h.collar_transfer hx, weyl_split a H s, h.model_transfer hx]
  rw [map_sub, transfer_flat hf h.q hx, map_add, map_add, hc,
    sub_apply, sub_apply, smul_add, smul_sub, smul_sub]
  abel

namespace Packet

variable {A : Hy ℝ} {a : Hy (V 3)} {d α : Hy ℝ} {k : ℕ}
  {s : Hy (Bool → Raw)} {H K : Hy (Bool → Crit)}
  (P : Packet A a d α k s H K)
  {p : Hy Pt} {x : ℝ} {u : Q}
include P

variable (h : Far p x u) (r : Ev (Runway A p))
include h r

private lemma crit_diff :
    Twin d k (α * toll p)
      (fun i z => H i (reference a z) - H i (mirror z)) p := by
  have t : Track d k (toll p) (reference a) (fun _ => mirror) p :=
    ⟨h.small, h.ref_center P.axis, .single (by
      simpa only [neg_sub] using (h.mirror_jet (k := k) P.axis).neg)⟩
  simpa only [neg_sub] using (t.changeInput (r := H)
    fun _ hq => P.crit (h.after P.axis r hq)).neg

attribute [local irreducible] via gauge reference

private lemma crit_pay :
    Twin d k (α * toll p) (fun i => critical a (s i) (H i)) p := by
  have hc := (P.crit (h.after P.axis r (.refl _))).of_le (Nat.le_succ k)
  have hc' := hc.comp_right (h.ref_center P.axis).jet
  have hd := (P.crit_diff h r).map (via 1 flatG)
  have g := (((P.frame h r).lower (Nat.le_succ k)).weaken
    (by ugrow [P.small]) h.small).recenter (h.gauge_jet P.axis)
  have f := ((h.vr (k := k)).escort (d := d) h.small).recenter h.refR_jet
  have v := (f.prod g).map (fun y => via y.1 y.2) (by ap_reg; exact h.flat_pos.ne')
  exact ((v.track.err.clm_apply hc').mono (by ugrow [])).add hd

attribute [local irreducible] transfer residual critical

private lemma spread_pay :
    Twin d k (α * toll p ^ 2) (fun i => spread a (s i) (H i)) p := by
  have g := (P.frame h r).lower (Nat.le_succ k)
  have t := ((h.vr.escort (h.eps P.axis)).prod g).map (fun y => transfer y.1 y.2)
    (by ap_reg; exact h.flat_pos.ne')
  have hq := h.after P.axis r (.refl _)
  have ht := toll_move (h.after_time (a := a) (.refl _))
  have ref := h.ref_center P.axis (k := k)
  have m := (hq.psi_jet P.axis).pre ref
  have w := (P.errors hq (h.in_port P.axis r (.refl _))).2.comp_right ref.jet
  have e := Twin.single (d := d) (h.residual_jet P.axis (k := k)).snd
  have j := t.track.err.clm_apply (.single m)
  have l := t.twin.clm_apply w
  have c := (Twin.single h.mass_jet).smul (P.crit_pay h r)
  exact ((e.add (j.mono (by ugrow [ht]))).add
    (l.mono (by ugrow [ht]))).add (c.mono (by ugrow []))

omit P h r in
lemma freeze_center : Center k p.freeze p :=
  (Center.id.fst.fst.prod (.const p.x)).prod Center.id.snd

lemma curvature (hx : Ev (p.x = 1)) :
    Twin d k (α * toll p ^ 2) (fun i z =>
      weylErr (-a) (K i) (recipe.collar a (s i)) (p.freeze z)) p := by
  have f := freeze_center (p := p) (k := k)
  refine ((P.spread_pay h r).comp_right (r := p.freeze) f.jet).congr fun i => ?_
  filter_upwards [P.profiles, h.lights, f.cd, hx] with _ hg hl hc hx
  filter_upwards [hc.continuousAt.eventually (show ∀ᶠ z in 𝓝 (p.freeze p), Lit z from hl)]
    with z hz
  exact spread_cut (hg i).2.2 hz hx

end Packet

end CutPrice

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam
