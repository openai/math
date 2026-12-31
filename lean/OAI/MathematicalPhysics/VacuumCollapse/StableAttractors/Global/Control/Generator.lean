module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Correction.Q1Localization
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalCrossAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QSecant
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSeamAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyDependence
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHLGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Generating local crossing experiments

Starting with a family of corrected data (`local_workshop`), construct a family of
short-time solutions to the reduced equations. This is common to
crossing ([V] Q5.1) and distinction ([V] R5, R6).
Compute the differential of this family, including its homogeneous
wave equation and its initial data from the constraint variables.

Offsets: n denotes the working level — n+4 spatial derivatives in L².
This is also the spacetime Sobolev level for each metric in the family.
But we differentiate the family at a much lower spacetime level.

Main result: `Front.crossing` gives the experiment in a germ along a cut.
See `Cross` (return to original coordinates), `Refine` (linearized PDE
estimates), `Experiment` (rank and coverage).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control

set_option autoImplicit false
open scoped Accelerate FastAdditive

open CAt.Extensions
open Correction Torus ER Wave Set Filter Topology

abbrev T := Ten ℝ

variable {n : ℕ}

def unpackL : T →L[ℝ] Mat 4 :=
  .pi fun i => .pi fun j => .proj s(i, j)

theorem open_temporal : IsOpen {v : T | Temporal (unpack v)} :=
  isOpen_iff_mem_nhds.mpr fun v (hv : Temporal _) =>
    ((unpackL.continuous.tendsto v).eventually hv.eventually).mono
      fun v' h => h (unpack_swap v')

/-! ## Completing Cauchy data -/

/-- Metric at the slice from H (unit lapse, zero shift). -/
def place (H : M) : T := pack (Mat.adm 1 0 (HK.decH H))

/-- Time derivative there from (H, ∂H, K). -/
def speed (z : Fiber) : T :=
  velocity (place z.1) (fun i => fderiv ℝ place z.1 (z.2.1 i))
    (HK.decK z.1 z.2.2) 0

theorem place_temporal {H : M} (h : H.PosDef) : Temporal (unpack (place H)) :=
  temporal_pack_adm _ one_pos (HK.posDef_decH h)

theorem place_reg {H : M} (h : H.PosDef) : CAt ⊤ place H :=
  pack_adm_cAt contDiffAt_const contDiffAt_const (HK.smooth_decH h.det_pos)

theorem speed_reg {z : Fiber} (h : z.1.PosDef) : CAt ⊤ speed z := by
  have h1 : CAt ⊤ Prod.fst z := contDiffAt_fst
  refine velocity_cAt (h1.thenPost (place_reg h)) ?_ ?_ contDiffAt_const (place_temporal h)
  · exact contDiffAt_pi.mpr fun i =>
      (h1.thenPost ((place_reg h).fderiv_right (by simp))).clm_apply
        (contDiffAt_pi.mp contDiffAt_snd.fst i)
  · exact (h1.prodMk contDiffAt_snd.snd).thenPost (HK.smooth_decK h.det_pos _)

/-- Cauchy data, as Sobolev fields. -/
def prepare : Correction.Pair n → YFld (n+3) T :=
  fun v => (Fld.post place (left v), Fld.post speed (valJet v))

def initial (d : Data) : YData T := (Loc.value d.1, Loc.vel d.1 d.2)

structure Prep (v : Correction.Pair n) : Prop where
  reg : CAt 1 prepare v
  temporal (x : X 3) : Temporal (unpack ((prepare v).1 x))
  val : (prepare v).val = initial (decode v)
  deriv (q : Correction.Pair n) (x : X 3) :
    (fderiv ℝ prepare v q).1 x = fderiv ℝ place (v.1 x) (q.1 x) ∧
    (fderiv ℝ prepare v q).2 x = fderiv ℝ speed (valJet v x) (valJet q x)

/-- Preparing harmonic-gauge Cauchy data; first variation formulas. -/
theorem preparation {v : Correction.Pair n} (h : Good v) : Prep v := by
  have hp x : CAt ⊤ place (left v x) := place_reg (h x).1
  have hs x : CAt ⊤ speed (valJet v x) := speed_reg (h x).1
  have pv : (prepare v).1.val = place ∘ v.1 := post_val _ hp
  have p := post_smooth _ hp
  have s := post_smooth _ hs
  refine ⟨p.prodMk s, fun x => ?_, Prod.ext pv ((post_val _ hs).trans ?_), fun q x => ?_⟩
  · rw [pv]; exact place_temporal (h x).1
  · change _ = sliceVelocity (place ∘ v.1) _ _
    funext x
    have e (i : Idx) := pd_chain i ((place_reg (h x).1).differentiableAt (by simp))
      ((reg_one v.1).differentiable one_ne_zero x)
    simp only [sliceVelocity, Function.comp_def, e]
    rfl
  · rw [show fderiv ℝ prepare v = _ from p.diff1.fderiv_prodMk s.diff1]
    exact ⟨post_fderiv _ hp q x, post_fderiv _ hs q x⟩

/-! ## The spacetime field and its jets

`Shape` will hold the periodically extended solution; in particular we
can vary a shape as an independent parameter when constructing
geometric optics near the solution.
-/

/-- Spacetime field space, in packed variables. -/
abbrev Shape := Fld 4 (↑(60 : ℕ)) T

namespace Shape

abbrev g (u : Shape) : X 4 → Mat 4 := tensor u.val

def eval (x : X 4) : Shape →L[ℝ] T := Fld.eval (by norm_num) x

private theorem eval_reg (x) : CAt 42 eval x :=
  (smooth_eval (n := 42) (by norm_num)).contDiffAt

theorem read_eq (w : List (Fin 4)) (hw : w.length ≤ 2) (u : Shape) (x) :
    pds w u x = pds w eval x u :=
  pds_clm (ContinuousLinearMap.apply ℝ T u) w ((eval_reg x).lower
    (by exact_mod_cast (by omega : w.length ≤ 42)))

/-- Reading the jet of the field at a point. -/
def read (w : List (Fin 4)) (hw : w.length ≤ 2) (x : X 4) : Shape →L[ℝ] T :=
  (pds w eval x).copy (fun u => pds w u x) (funext fun _ => read_eq w hw _ x)

theorem joint_pds (w : List (Fin 4)) (hw : w.length ≤ 2) :
    ContDiff ℝ 40 (fun z : Shape × X 4 => pds w z.1.val z.2) := by
  simp only [read_eq w hw]
  refine contDiff_iff_contDiffAt.mpr fun z =>
    (contDiffAt_snd.thenPost ((eval_reg z.2).pds w ?_)).clm_apply contDiffAt_fst
  exact_mod_cast (by omega : 40 + w.length ≤ 42)

theorem joint : ContDiff ℝ 40 (fun z : Shape × X 4 => z.1.val z.2) :=
  joint_pds [] (by simp)

theorem reg (u : Shape) : ContDiff ℝ 40 u.val :=
  joint.comp (contDiff_const.prodMk contDiff_id)

theorem reg_g (u : Shape) : ContDiff ℝ 40 u.g :=
  unpackL.contDiff.comp u.reg

theorem joint_g : ContDiff ℝ 40 (fun z : Shape × X 4 => z.1.g z.2) :=
  unpackL.contDiff.comp joint

private def render (x : X 4) : Shape →L[ℝ] (Slot IdS → ℝ) :=
  (ContinuousLinearMap.pi fun k : Slot IdS =>
    (.proj k.2 : T →L[ℝ] ℝ) ∘L read k.word k.word_length x).copy
      (fun u => slots u (pd 0 u) x) (funext fun _ => funext <| Slot.slots_pds _ _)

private theorem render_val (x : X 4) (u : Shape) : render x u = slots u (pd 0 u) x := rfl

theorem joint_slots :
    ContDiff ℝ 40 (fun z : Shape × X 4 => slots z.1 (pd 0 z.1) z.2) := by
  refine contDiff_pi.mpr fun k => ?_
  simp only [Slot.slots_pds]
  exact contDiff_pi.mp (joint_pds k.word k.word_length) k.2

end Shape

/-! ## Linearization of the reduced equations -/

abbrev eqn (Λ : ℝ) := (Loc.pureGauge Λ).qeq

private theorem eqn_per (Λ : ℝ) : QPer univ (eqn Λ) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ z _ _ =>
    congrArg (fun w => qsym.low (w, z)) (Loc.pure_const Λ _ _)⟩

namespace Shape

/-- Linearized reduced wave equation; principal part definitionally `wpOf (u.g x)`. -/
abbrev linear (u : Shape) (Λ : ℝ) : LinearEq IdS := (eqn Λ).linear u

theorem joint_linear (Λ : ℝ) (u : Shape) (x : X 4) (h : Temporal (u.g x)) :
    CAt 40 (fun z : Shape × X 4 => z.1.linear Λ z.2) (u, x) :=
  (contDiffAt_snd.prodMk (joint_slots.contDiffAt (x := (u, x)))).thenPost
    (QSym.Reg.coeff (k := 40) (p := x) (u := slots u (pd 0 u) x) (Loc.pure_reg Λ h))

theorem reg_linear (u : Shape) (Λ : ℝ) (x : X 4) (h : Temporal (u.g x)) :
    CAt 40 (u.linear Λ) x :=
  (joint_linear Λ u x h).right

theorem per_linear (u : Shape) (Λ : ℝ) : Per (u.linear Λ) := by
  intro x k
  unfold linear QSym.linear eqn Frozen.qeq
  have hs : slots u (pd 0 u) (x + step k) = slots u (pd 0 u) x := by
    funext j
    simp only [Slot.slots_pds, u.has.per.pds _ x k]
  rw [QSym.coeff_rebase, QSym.coeff_rebase, Loc.pure_const Λ _ x, hs]

end Shape

/-! ## Short-time evolution -/

variable {Λ t : ℝ} {U : Set (X 3)}

/-- Evolution of a controlled family of corrected data (`local_workshop`).
Harmonic-gauge reduced equations on a torus slab, not yet restricted
to the domain of vacuum propagation. `enc` is slice data in (H,K);
`out` is the (extended) spacetime metric in packed variables. -/
structure Generator (Λ t : ℝ) (n : ℕ) (U : Set (X 3)) where
  large : 190 ≤ n
  dom : Set (Knob n U)
  open_dom : IsOpen dom
  zero : 0 ∈ dom
  I : Set ℝ
  nhds : I ∈ 𝓝 t
  enc : Knob n U → Correction.Pair (n+1)
  working : ∀ p ∈ dom, Working Λ enc p
  out : Knob n U → Shape
  reg : COn 1 out dom
  high : ∀ p ∈ dom, Torus.Has (↑(n+4 : ℕ)) (out p)
  seam : ∀ p ∈ dom, ydata (out p) t = initial (decode (enc p))
  ready : ∀ p ∈ dom, ∀ x ∈ slab I, Loc.Ready Λ (out p) x

theorem Shape.slab_temporal (t : ℝ) (u : Shape)
    (h : ∀ x, Temporal (u.g (X.cons t x))) :
    ∃ I ∈ 𝓝 t, ∀ᶠ v in 𝓝 u, ∀ x ∈ slab I, Temporal (v.g x) := by
  have ev : ∀ᶠ z in 𝓝 (u, t), ∀ x, Temporal (unpack (z.1 (X.cons z.2 x))) := by
    refine per_tube (fun z x k => congrArg (Temporal ∘ unpack)
      (z.1.has.per.xslice z.2 x k)) fun x => ?_
    have c : Continuous (fun z : (Shape × ℝ) × X 3 => z.1.1 (X.cons z.1.2 z.2)) :=
      joint.continuous.comp (continuous_fst.fst.prodMk
        (X.continuous_cons.comp (continuous_fst.snd.prodMk continuous_snd)))
    exact (c.tendsto ((u, t), x)).eventually (open_temporal.eventually_mem (h x))
  obtain ⟨_, hv, I, hi, hh⟩ := mem_nhds_prod_iff.mp ev
  use I, hi
  filter_upwards [hv] with v hv' x hx
  have := hh (show (v, x 0) ∈ _ from ⟨hv', hx⟩) x.tail
  rwa [X.cons_tail] at this

private theorem solve (Λ t : ℝ) {n : ℕ} (hn : 130 ≤ n)
    {d : YFld n T} (h : ∀ x, Temporal (unpack (d.1 x))) :
    ∃ I ∈ 𝓝 t, ∃ Φ : YFld n T → Shape,
      CAt 1 Φ d ∧ ∀ᶠ d' in 𝓝 d,
        Torus.Has n (Φ d') ∧ ydata (Φ d') t = d'.val ∧
        (∀ x ∈ slab I, Loc.Ready Λ (Φ d') x) := by
  have hj := d.has.jet (by omega)
  have hr (x) : (eqn Λ).Reg n (X.cons t x) (d.1 x) := Loc.pure_reg Λ (h x)
  have hg (x) : ∀ᶠ z in 𝓝 (X.cons t x, d.1 x), ((eqn Λ).wp z).Good :=
    ((continuous_snd.tendsto (X.cons t x, d.1 x)).eventually
      (open_temporal.eventually_mem (h x))).mono fun _ hz => Temporal.wpOf_good hz
  obtain ⟨_, hi, _, hp, _, hr0, _, hq⟩ :=
    (eqn_per Λ).exists_tube univ_mem hj.cont hj.per (fun x => (hr x).wp)
      (fun x => (hr x).low _ rfl) hg
  obtain ⟨δ, hδ, Φ, hΦ, e⟩ := cauchy_contDiff 60 (by decide) hn hi hp hr0 hq
  obtain ⟨J, hJ, ev⟩ := Shape.slab_temporal t (Φ d)
    (fun x => by
      change Temporal (unpack ((ydata (Φ d) t).1 x))
      rw [e.self_of_nhds.2.2]
      exact h x)
  refine ⟨_, inter_mem (Icc_mem_nhds (sub_lt_self t hδ) (lt_add_of_pos_right t hδ)) hJ, Φ, hΦ, ?_⟩
  filter_upwards [e, hΦ.continuousAt.eventually ev] with d' hd ht
  obtain ⟨high, sol, seam⟩ := hd
  refine ⟨high, seam, fun x hx =>
    ⟨((Shape.reg (Φ d')).of_le (by decide)).contDiffAt, ht x hx.2, ?_⟩⟩
  simpa only [Pi.zero_apply, add_zero] using sol.eqn x hx.1

theorem generate (t : ℝ) (hn : 190 ≤ n)
    {S : Knob n U → Correction.Pair (n+1)} (h : ∀ᶠ p in 𝓝 0, Working Λ S p) :
    ∃ A : Generator Λ t n U, A.enc = S := by
  let d : Knob n U → YFld (n+4) T := prepare ∘ S
  have hw := h.self_of_nhds
  have hd : CAt 1 d 0 := hw.reg.thenPost (preparation hw.good).reg
  obtain ⟨I, hi, Φ, hΦ, e⟩ := solve Λ t (by omega) (preparation hw.good).temporal
  have reg : CAt 1 (Φ ∘ d) 0 := hd.thenPost hΦ
  obtain ⟨W, spec, ho, hz⟩ := mem_nhds_iff.mp
    ((h.and (reg.ev (by decide))).and (hd.continuousAt.eventually e))
  exact ⟨{
    large := hn
    dom := W
    open_dom := ho
    zero := hz
    I := I
    nhds := hi
    enc := S
    working := fun _ hp => (spec hp).1.1
    out := Φ ∘ d
    reg := fun _ hp => (spec hp).1.2
    high := fun _ hp => (spec hp).2.1
    seam := fun _ hp => (spec hp).2.2.1.trans (preparation (spec hp).1.1.good).val
    ready := fun _ hp => (spec hp).2.2.2
  }, rfl⟩

namespace Generator
variable (A : Generator Λ t n U)

abbrev data (p : Knob n U) := decode (A.enc p)
abbrev low (p : Knob n U) := base (A.enc p)

section
variable {p : Knob n U} (hp : p ∈ A.dom)
include hp

theorem low_good : Good (A.low p) := (A.working p hp).good

theorem prepared (x : X 3) :
    Loc.Prepared (A.out p) t (A.data p).1 (A.data p).2 x := by
  change (ydata (A.out p) t).1 x = _ ∧ (ydata (A.out p) t).2 x = _
  rw [A.seam p hp]
  exact ⟨rfl, rfl⟩

theorem joint {x : X 4} :
    CAt 1 (fun z => A.out z.1 z.2) (p, x) :=
  ((contDiffAt_fst.thenPost (A.reg p hp)).prodMk contDiffAt_snd).thenPost
    ((Shape.joint.of_le (by decide)).contDiffAt)

theorem eventually_ready {x : X 4} (hx : x 0 = t) :
    ∀ᶠ z in 𝓝 (p, x), Loc.Ready Λ (A.out z.1) z.2 := by
  have ht := ((continuous_apply 0).comp continuous_snd).tendsto (p, x)
  simp only [Function.comp_apply, hx] at ht
  filter_upwards [(continuous_fst.tendsto (p, x)).eventually (A.open_dom.eventually_mem hp),
    ht.eventually A.nhds] with z hz hx using A.ready _ hz _ hx

theorem high_g {x : X 4} : HAt (n+4) (A.out p).g x :=
  ((A.high p hp).clm unpackL).hAt x

end

/-! ## First variation -/

/-- Variation in direction q. -/
abbrev vary (p q : Knob n U) := fderiv ℝ A.out p q

variable {p : Knob n U} (hp : p ∈ A.dom)
include hp

private theorem vary_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Shape →L[ℝ] E) {g : Knob n U → E} {D : Knob n U →L[ℝ] E}
    (hd : HasFDerivAt g D p) (e : ∀ p' ∈ A.dom, L (A.out p') = g p')
    (q : Knob n U) :
    L (A.vary p q) = D q :=
  DFunLike.congr_fun (((A.reg p hp).diff1.hasFDerivAt.thenPost L.hasFDerivAt).unique
    (hd.congr_of_eventuallyEq ((A.open_dom.eventually_mem hp).mono e))) q

open Control.Shape

/-- Homogeneous linearized wave equation on the time slab. -/
theorem vary_wave (q : Knob n U) (x : X 4) (hx : x ∈ slab A.I) :
    pds [0, 0] (A.vary p q) x = ((A.out p).linear Λ x).acc (A.vary p q) x := by
  have reg : (eqn Λ).Reg 1 x (Slot.lower (render x (A.out p)) none) :=
    Loc.pure_reg Λ (A.ready p hp x hx).temp
  have H := A.vary_eq hp (read [0, 0] (by decide) x)
    (((A.reg p hp).diff1.hasFDerivAt.thenPost (render x).hasFDerivAt).thenPost
      reg.rhs_right.diff1.hasFDerivAt)
    (fun r hr => by rw [render_val, QSym.rhs_slots]; exact (A.ready r hr x hx).wave) q
  simp only [ContinuousLinearMap.comp_apply, QSym.Reg.fderiv_rhs reg] at H
  rw [render_val, render_val, Coeff.rhs_slots] at H
  exact H

/-- Initial data for that equation. We state the formula at the base regularity
(level 4) where correction is estimated. -/
theorem vary_seam (q : Knob n U) :
    ydata (A.vary p q) t =
      (fderiv ℝ prepare (A.low p) (fderiv ℝ A.low p q)).val := by
  have seam (r) (hr : r ∈ A.dom) : ydata (A.out r) t = (prepare (A.low r)).val := by
    rw [A.seam r hr]
    exact (preparation (A.low_good hr)).val.symm
  have dl : DifferentiableAt ℝ A.low p :=
    (A.working p hp).reg.diff1.thenPost base.differentiableAt
  have dv := dl.hasFDerivAt.thenPost (preparation (A.low_good hp)).reg.diff1.hasFDerivAt
  -- Differentiate the identity of pairs (displacement at x, velocity at x).
  refine (Equiv.arrowProdEquivProdArrow _ _ _).symm.injective (funext fun x => ?_)
  let y := X.cons t x
  let R : YFld 4 T →L[ℝ] T × T :=
    (observe (n := 2) x).prodMap (observe (n := 1) x)
  exact A.vary_eq hp ((eval y).prod (read [0] (by decide) y)) (dv.thenPost R.hasFDerivAt)
    (fun r hr => congrArg (fun d => (d.1 x, d.2 x)) (seam r hr)) q

end Generator

/-! ## Crossing a null cut -/

/-- Background chart with vacuum metric up to a null cut. -/
structure Front (Λ : ℝ) (n : ℕ) where
  W : Set (X 4)
  openW : IsOpen W
  g : X 4 → Mat 4
  d : X 4 → ℝ
  large : 190 ≤ n
  temporal : ∀ x ∈ W, Temporal (g x)
  high : ∀ x ∈ W, HAt (n+4) g x
  vacuum : ∀ x ∈ W, d x ≤ 0 → ric g x = Λ • g x
  regD : COn 2 d W
  null : ∀ x ∈ W, d x = 0 →
    Lightlike (g x) dtCov (-(g x).inv.mv (fun i => pd i d x))

/-- Classical regularity used for the coordinate maps. -/
abbrev level (n : ℕ) := n-15

theorem negative_grad (M : Mat 4) (d : X 4 → ℝ) (x : X 4) :
    M.inv.mv (fun i => pd i (fun y => -d y) x) = -M.inv.mv (fun i => pd i d x) := by
  simp only [pd_neg, ← Mat.mv_neg]
  rfl

namespace Front
variable (F : Front Λ n)

include F in
theorem width {k : ℕ∞} (h : k ≤ 50) : k ≤ level n := by
  have := F.large
  exact h.trans (by exact_mod_cast (by unfold level; omega : 50 ≤ level n))

/-- Good initial times. These are full measure; see Experiment.
For Cross we have classical regularity so this holds for all times. -/
def Traces (t : ℝ) : Prop :=
  ∀ x, X.cons t x ∈ F.W →
    HAt (n+4) (F.g ∘ X.cons t) x ∧
    ∀ i, HAt (n+3) (pd i F.g ∘ X.cons t) x

theorem temp_at (p) (hp : p ∈ F.W) : TemporalAt n F.g p :=
  ⟨(F.high p hp).cAt (by omega), (F.openW.eventually_mem hp).mono F.temporal⟩

theorem metric (p) (hp : p ∈ F.W) : MetricAt 2 F.g p := by
  have := F.large
  exact ((F.temp_at p hp).of_le (by exact_mod_cast (by omega : 2 ≤ n))).metricAt

theorem gap {p : X 4} (hp : p ∈ F.W) (hz : F.d p = 0) {I : Set ℝ} (hi : p 0 ∈ I) :
    Loc.NullGap F.g (fun y => -F.d y) I p :=
  ⟨hi, by simp [hz], (F.regD _ hp).neg,
    (F.openW.eventually_mem hp).mono fun x hx _ he => by
      rw [negative_grad]
      exact F.null x hx (neg_eq_zero.mp he)⟩

theorem horizontal {p : X 4} (hp : p ∈ F.W) (hz : F.d p = 0) :
    ∃ v : X 4, v 0 = 0 ∧ fderiv ℝ F.d p v = -1 := by
  obtain ⟨v, hv, he⟩ := (F.gap hp hz (mem_univ _)).spatial (F.temporal _ hp)
  use v, hv
  simpa only [fderiv_fun_neg, neg_apply, neg_eq_iff_eq_neg] using! he

theorem cut {x : X 3} (hx : X.cons t x ∈ F.W) (hz : F.d (X.cons t x) = 0) :
    fderiv ℝ (F.d ∘ X.cons t) x ≠ 0 := by
  obtain ⟨v, hv, he⟩ := F.horizontal hx hz
  have hc := (cAt_cons t x).diff1.thenPost_apply ((F.regD _ hx).differentiableAt (by decide)) v.tail
  rw [← jac_mv, jac_cons_mv, ← hv, X.cons_tail, he] at hc
  exact fun h => (neg_ne_zero.mpr one_ne_zero) (hc.symm.trans (DFunLike.congr_fun h v.tail))

private theorem sliced (ht : F.Traces t) :
    Slice Λ n (X.cons t ⁻¹' F.W) (F.d ∘ X.cons t) (induced (X.cons t) F.g) := by
  have hl := F.large
  have p (x : X 3) (hx : X.cons t x ∈ F.W) : (pullMetric (X.cons t) F.g x).PosDef :=
    (pullMetric_cons ..).symm ▸ (F.temporal _ hx).slice_posDef
  have m1 (x : X 3) hx : MetricAt 1 F.g (X.cons t x) :=
    (F.metric _ hx).lower (by decide)
  have e : (↑(n+4 : ℕ) : ℕ∞) - 1 = ↑(n+3 : ℕ) := by
    norm_cast
  have reg (x : X 3) (hx : X.cons t x ∈ F.W) :=
    hlAt_induced (J := ↑(n+4 : ℕ)) (by exact_mod_cast (by omega : 10 ≤ n+4))
      (hlAt_of_cAt (.of_forall <| cAt_cons t)) (hlAt_coe.mpr (ht x hx).1)
      (by rw [e]; exact (ht x hx).2) (m1 x hx) (τ := fun _ => dtCov)
      (F.temporal _ hx) continuousAt_const (p x hx)
  rw [e] at reg
  exact ⟨⟨fun x hx => (reg x hx).1, fun x hx => (reg x hx).2, p⟩,
    fun x hx => induced_symm _ (cAt_cons t x) (m1 x hx),
    fun x hx hd => induced_constraints (cAt_cons t x)
      (F.metric _ hx)
      (F.temporal _ hx) continuousAt_const
      (p x hx) (F.vacuum _ hx hd)⟩

end Front

variable {F : Front Λ n}

/-- Properties of a generator in a germ at a cut. Points `x` are in
harmonic coordinates here, just as in `Generator`. -/
structure Shelter (F : Front Λ n) (A : Generator Λ t n U)
    (C : Loc.Harm) (x : X 3) : Prop where
  coords : ∀ᶠ y in 𝓝 (X.cons t x), Loc.GoodAt (level n) F.g t C y
  vacuum : ∀ᶠ z in 𝓝 (0, X.cons t x), t < z.2 0 → Loc.Einstein Λ (A.out z.1).g z.2
  agree : ∀ᶠ z in 𝓝 (0, X.cons t x), t ≤ z.2 0 → F.d (C.F z.2) ≤ 0 →
    (A.out z.1).g z.2 = C.H z.2
  pre : ∀ y ∈ U, F.d (X.cons t y) < 0
  region : ∃ o, U ⊆ Metric.ball o 3 ∧ x ∈ Metric.ball o 3
  mem : X.cons t x ∈ F.W
  cut : F.d (X.cons t x) = 0

/-- Correct the slice data, evolve, and recover vacuum and agreement on the
pre-side in harmonic coordinates. We only need a good trace of the *original*
chart metric; we don't spend high regularity changing coordinates, since the
unknown in the harmonic chart can be constructed directly from those data. -/
theorem Front.crossing (ht : F.Traces t) {K : Set (X 3)} (hK : IsCompact K)
    (hc : ∀ x ∈ K, X.cons t x ∈ F.W ∧ F.d (X.cons t x) = 0)
    {o : X 3} (ho : K ⊆ Metric.ball o 3) :
    ∃ (U : Set (X 3)) (A : Generator Λ t n U) (C : Loc.Harm), ∀ x ∈ K, Shelter F A C x := by
  have hc₁ : Continuous (X.cons t : X 3 → X 4) :=
    X.continuous_cons.comp (continuous_const.prodMk continuous_id)
  obtain ⟨V, U, hV, hKV, hVW, hU, ⟨o', hr⟩, S, hS⟩ := local_workshop hK
    (F.openW.preimage hc₁) (fun x hx => (hc x hx).1) ho (F.sliced ht)
    (fun x hx => (cAt_cons t x).thenPost ((F.regD _ hx).lower (by decide)))
    (fun x hx => ⟨(hc x hx).2, F.cut (hc x hx).1 (hc x hx).2⟩)
  obtain ⟨A, rfl⟩ := generate t F.large (hS.mono fun _ => And.left)
  have := F.large
  obtain ⟨C, hC⟩ := Loc.coords (N := n) (by omega) F.g t
  refine ⟨U, A, C, fun x hx => ?_⟩
  obtain ⟨hxw, hz⟩ := hc x hx
  have coords := hC x (F.temp_at _ hxw)
  have ready := A.eventually_ready A.zero (X.cons_zero t x)
  have hi := ((A.open_dom.eventually_mem A.zero).and hS).prod_nhds (hV.eventually_mem (hKV hx))
  let h (p) := (A.data p).1
  let k (p) := (A.data p).2
  refine ⟨coords, ?_, ?_, hU, ⟨o', union_subset_iff.mp hr |>.2, hr (.inl (hKV hx))⟩, hxw, hz⟩
  · -- Restore vacuum from the constraints.
    refine Loc.evolve (w := fun p => A.out p) (h := h) (k := k)
      (A.joint A.zero).continuousAt ready ?_
    filter_upwards [hi] with z hz
    obtain ⟨⟨hp, hw, hs⟩, hv⟩ := hz
    obtain ⟨pos, symm⟩ := hw.good.dec z.2
    exact ⟨A.prepared hp _, pos, symm, (hs _ hv).1⟩
  · -- Domain of dependence up to the cut.
    refine (Loc.match_gap (w := fun p => A.out p) (b := 0) (coords.mono fun _ => And.right)
      (F.gap hxw hz (by simp))
      ((F.openW.eventually_mem hxw).mono fun y hy _ hd => F.vacuum _ hy (neg_pos.mp hd).le)
      (ready.mono fun _ hz _ => hz) (h := h) (k := k) ?_).mono fun _ e ht hd =>
        e ht (neg_nonneg.mpr hd)
    filter_upwards [hi] with z hz hd
    obtain ⟨⟨hp, _, hs⟩, hv⟩ := hz
    obtain ⟨eh, ek⟩ := (hs _ hv).2 (neg_pos.mp hd).le
    rw [← induced_cons (F.temporal _ (hVW hv))]
    exact ⟨A.prepared hp _, Prod.ext eh.symm ek.symm⟩

namespace Shelter
variable {A : Generator Λ t n U} {C : Loc.Harm} {x : X 3} (h : Shelter F A C x)
include h

theorem left :
    ∀ᶠ y in 𝓝 (X.cons t x), Loc.Left (level n) F.g t C y :=
  h.coords.mono fun _ => And.left

theorem right :
    ∀ᶠ y in 𝓝 (X.cons t x), Loc.Right (level n) F.g t C y :=
  h.coords.mono fun _ => And.right

theorem y_fixed : C.Y (X.cons t x) = X.cons t x :=
  (h.left.self_of_nhds.init rfl).1

theorem y_tendsto : Tendsto C.Y (𝓝 (X.cons t x)) (𝓝 (X.cons t x)) := by
  have hc := h.left.self_of_nhds.reg.continuousAt.tendsto
  rwa [h.y_fixed] at hc

end Shelter

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control
