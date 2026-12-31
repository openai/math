module
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastComplex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Casting.Casting
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.SealDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Plan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Cx
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PowerBall.FifthPlotOn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym

/-!
# Early matching in the geometric comparison

Proof for `Lathe`. Here:

* Set up pole quantities (`C`, Eulerian columns; `A`, chart action;
  `B`, principal read) and their moving variations (`dC`, etc.).

* Prove analytic estimates for comparing symbols on modes to pole
  quantities (through `Cut.dRead`).
* Turn those into the matching by cp operations (especially
  `Pass.synth` and `Pass.product_rule`).
* `finish` is the result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform hypotheses (esp. estimates / Pass lemmas)

open scoped Accelerate FastAdditive FastComplex

@[expose] public section
noncomputable section

open Packet Fifth ER PS
open scoped Matrix.Norms.Elementwise

variable [Epoch]

/-- The data around which we organize this calculation.
See `Pass` for the hypotheses: given an early wave comparison in the
sense of `Marked`, we'll produce the corresponding branch comparison. -/
structure Blank where
  i : BID
  l : LF
  F : FVec
  du : CLight
  s : Face.Slots
  ds : Face.Slots
  a : ℝ
  msg : CMsg

namespace Blank
open scoped Dominance EvRW Price Tactic.Generic VDom

section
variable [Cur] (w : Blank)

abbrev ship := birth w.i
abbrev t := w.ship.early
abbrev x := axisEvent w.t
abbrev o : Z4 := (w.x, -X.cons 1 0)
abbrev d := w.ship.d w.t
abbrev Y := w.s.pose.field w.ds.pose
abbrev G (_w : Blank) := glass 0

/-- Lifted infinitesimal coordinate change. -/
def liftY (u : Z4) : Z4 :=
  (X.cons 0 (w.Y (X.tail u.1)), -((jac w.Y (X.tail u.1)).tp.mv u.2))

/-! ## Pole quantities

The pole `o` is the reference phase-point on the axis. For moving
quantities keep using the *nominal* chart, evaluating at the moving
point expressed in this chart. Thus `dA`, for example, is just
differentiating `mount` in direction `Y`. And for read action `B`,
the dot gets contributions both from motion of the pole itself
and from varying the metric.
-/

def A := mount w.x
def dMountAt (u : Z4) := fderiv ℝ mount u.1 (w.liftY u).1
def dA := w.dMountAt w.o
def C := Face.boxMat w.i w.s
def dC := Face.dotMat w.i w.s w.ds w.a w.l
def HMetric := (w.l (w.s.pose.event w.t)).1
def dView : Glass.View := ((w.A.mulVec w.HMetric, 0), 0)

def B := w.G.topB w.o
def medium := fderiv ℝ (Glass.pointFn Glass.topB) (w.G.view w.o) w.dView
def phaseAt (u : Z4) := fderiv ℝ w.G.topB u (w.liftY u)
def phase := w.phaseAt w.o
def dB := w.medium + w.phase

/-! ## Symbols -/

/-- Advection. -/
def adv (u : Z4) : ℂ := Complex.I * ((u.2 ⬝ᵥ w.Y (X.tail u.1) : ℝ) : ℂ)

/-- Normalized reading symbol at medium parameter `s`. -/
def readAt (s : ℝ) :=
  w.d ^ (1/2 : ℝ) • pScope.read (glass (s • w.l)) 1

def read := w.readAt 0

/-- Medium variation. -/
def sec := tiny⁻¹ • (w.readAt tiny - w.read)

/-- Change by advection. -/
def comm := cpPlan.prod 1 w.adv w.read - cpPlan.prod 1 w.read w.adv

/-- The effective read variation (after adding back advection). -/
def dRead := w.sec + w.comm

end

/-- Minus longitudinal frequency. -/
def lam (u : Z4) := -(u.2 0)

/-- Scalar factor common to `read` and `dRead` at principal order. -/
def weight [Cur] (w : Blank) (u : Z4) :=
  w.d ^ (1/2 : ℝ) * lam u ^ (1/2 : ℝ)

/-! ## Assumptions -/

structure Pass (w : ℋ Blank) : Prop where
  born : Born w.i
  setup : SetUp w.ship w.l w.F
  board : OnBoard w.ship w.du (5*p)
  marked : Face.Marked w.i w.l w.F w.du w.s w.ds w.a w.msg
  packed : Packed w.ship.parcel (home w.i) (K.val ^ (2*nine))
  constraint : Margin w.i (-10*b) (test (home w.i))

class Tools : Prop extends Casting.Equipment where
  lowBook : LowBook
  frame : ∃ s : Set (Source.Frame cfg), IsCompact s ∧ (∀ z ∈ s, z.Valid) ∧
    Ev (∀ t, uframe t ∈ s)

omit [Epoch] in
theorem tools : Usually Tools := by
  generic e => exact {
    toEquipment := demand% Casting.equip
    lowBook := demand% lowBook
    frame := ((demand% tapeBook) tuned (.all tuned_norm)).part.frame_compact }

attribute [local instance] Tools.lowBook

set_option linter.overlappingInstances false -- Ladder redundant, must be local for price

variable [Ladder] [Tools] {w : ℋ Blank}

/-! ## Basic pose estimates -/

namespace Pass
variable (h : Pass w)
include h

theorem sail : Sail w.ship w.t := Flight.sail h.born (start h.born)

theorem time : Ev (w.t ∈ seg w.ship) := by
  evt [stage_seg h.born (start h.born), (reach h.born (start h.born)).mem] with a b
  exact a b

theorem valid : Ev (w.s.Valid) := by
  evt [h.marked.frame, Casting.Equipment.maps.valid] with e v
  change w.s.1.Valid
  rw [e]; exact v _

theorem event : Ev (w.s.pose.event w.t = chart w.x) := by
  evt [h.marked.frame] with e
  change w.s.1.1.event _ = _
  rw [e]
  rfl

/-- Pose motion: rescale to take limits in a valid frame. -/
theorem motion {x : ℋ (X 3)} (hx : Cv x Cyl.focus) : K.Sym z (2*nine) w.Y x := by
  obtain ⟨s, hc, hv, he⟩ := Tools.frame
  obtain ⟨s₀, h₀, hs⟩ := exists_cv_mem hc (x := w.s.1) (by
    evt [he, h.marked.frame] with he h
    rw [h]; exact he _)
  let u : ℋ ℝ := K.val ^ (2*nine)
  have hu : K.Mag (2*nine) u := K.pow_mag _
  have hd := (hu.inv.bd.smul h.marked.ds_bd.fst.fst).cv_of_neg (by price)
  have hh := ((CvJet.const (hs.post continuous_fst.continuousAt)).prodMk
    ((CvJet.const hd).prodMk (CvJet.id hx))).smooth
    ((hv _ h₀).smooth_field 0 Cyl.focus)
  have hh' := (Gauge.Sym.const hu.bd.dom).smul hh.sym.of_ordinary
  refine ((hh'.cost (c' := fun _ => K.val ^ z) (fun _ => by dominance only)).mono
    (t := K.val ^ (2*nine)) (by dominance only)).congr ?_
  apply Ev.all
  intro
  have hn : u ≠ 0 := (Real.rpow_pos_of_pos K.pos _).ne'
  apply Filter.Eventually.of_forall
  intro y
  change _ = u • w.s.pose.field (u⁻¹ • w.ds.pose) y
  simp only [Y, Source.Pose.field, Source.Pose.dt, map_smul, Mat.mv_smul]
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

end Pass

/-! ## Estimate helpers -/

section
omit [Epoch] [Ladder] [Tools]
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℋ (E → F)} {x y : ℋ E} {p c m : ℝ}

theorem sym_fderiv (h : K.Sym c m f x) : K.Sym c (m+c) (fderiv ℝ f) x := by
  exact h.drift.fderiv_bound le_top (fun _ => by dominance only)

theorem sym_taylor (h : ∀ t : ℋ E, K.Bd p (t-x) → K.Sym c m f t) (hy : K.Bd p (y-x)) :
    K.Bd (m+c+c+p+p) (f y - (f x + fderiv ℝ f x (y-x))) := by
  simp only [← sub_sub]
  refine .of_dom (Gauge.remainder_segment fun t ht => ?_)
  have hd := hy.segment_left ht
  exact ⟨(h t hd).uc.diff le_top,
    ((Patch.sym_spread (fun v hv => sym_fderiv (h v hv)) hd).clm_apply hy).dom⟩

theorem boost {u v : ℋ E} {d : ι → ℝ} {n : ℝ}
    (hf : K.ASym d m f u) (hv : ∀ i, K.Bd (n - d i) (Axes.coord i v)) :
    K.Bd (m+n) (fderiv ℝ f u v) := by
  simp only [fderiv_eq_sum]
  refine .sum _ (fun i _ => ?_)
  have hi : K.Bd (m + d i) (pd i f u) :=
    .of_dom ((hf.pd i le_top).mono (k := ⊤) (t := K.val ^ (m+d i)) (by dominance only)).val
  exact ((hv i).smul hi).mono (by price)

end

omit [Epoch] [Ladder] [Tools] in
theorem via {E : Type} [NormedAddCommGroup E]
    {x y z : ℋ E} {p q r : ℝ} (hx : K.Bd p (x-y)) (hy : K.Bd q (y-z)) (hr : max p q ≤ r) :
    K.Bd r (x-z) := by
  simpa only [sub_add_sub_cancel] using (hx.add_max hy).mono hr

/-! ## Near the pole

Compare at points close to the pole (`Near`) using isotropic symbol
estimates: all caps `z` here, even for frequency derivatives.
-/

section
variable {u : ℋ Z4} {c : ℋ ((Fin 4 ⊕ Fin 3) → ℝ)}

theorem pos_fits (hc : ∀ i : Fin 3, K.g.Dom (K.val ^ z) (c (.inl i.succ))) :
    K.g.Fits ⊤ (fun v => X.tail v.1) u c (fun _ => K.val ^ z) := by
  refine .of_coord fun i => ⟨K.val ^ (-z), ?_, by dominance only⟩
  exact Gauge.Drift.coord_self (x := u) (c := c) (.inl i.succ) (by dominance only [hc i])

theorem freq_sym {ℓ : ℝ} (hc : ∀ i : Fin 3, K.g.Dom (K.val ^ (-ℓ)) (c (.inr i)))
    (hu : K.Bd ℓ u.2) :
    K.g.Sym ⊤ Prod.snd u c (K.val ^ ℓ) := by
  refine Gauge.Drift.sym (.pi fun i => ?_) hu.dom
  exact Gauge.Drift.coord_self (x := u) (c := c) (.inr i) (by dominance only [hc i])

end

theorem Pass.jac_sym (h : Pass w) {x : ℋ (X 3)} (hx : Cv x Cyl.focus) :
    K.Sym z (3*nine) (jac w.Y) x :=
  (h.motion hx).drift.kjac_sym.mono (by dominance only)

/-- Close to the pole (after frequency normalization). -/
def Near (w : ℋ Blank) (u : ℋ Z4) := K.Bd (-0.4*α*p) (u - w.o)

variable {u : ℋ Z4}

theorem near_self (w : ℋ Blank) : Near w w.o := by unfold Near; simp only [sub_self]; exact .zero

theorem Near.box (hu : Near w u) : AxisBox w.t u.1 :=
  hu.fst.mono (by price)

theorem Near.tail_pos (hu : Near w u) : K.Bd (- (400*nine)) (X.tail u.1 - Cyl.focus) := by
  have h := hu.fst.tail
  simp only [Prod.fst_sub, o, x, axisEvent, X.tail_sub, X.tail_cons] at h
  exact h.mono (by price)

theorem Near.tail (hu : Near w u) : Cv (X.tail u.1) Cyl.focus :=
  Cv.perturb_bd cv_const hu.tail_pos (by price)

theorem Near.freq (hu : Near w u) : K.Bd 0 u.2 := by
  have e := hu.snd
  simp only [Prod.snd_sub, o] at e
  vdom [e]

def sp : X 3 →L[ℝ] X 4 :=
  (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ (X 3))

theorem Pass.liftY_sym (h : Pass w) (hu : Near w u) :
    K.Sym z (3*nine) w.liftY u := by
  have hf := pos_fits (u := u) (c := fun _ => K.val ^ z) (fun _ => .refl)
  apply Gauge.Sym.prodMk
  · exact (((h.motion hu.tail).clm sp).comp (x := u) hf).mono (t := K.val ^ (3*nine))
      (by dominance only)
  · exact (((h.jac_sym hu.tail).tp.comp (x := u) hf).mv
      (freq_sym (fun _ => by dominance only) hu.freq)).neg.mono (t := K.val ^ (3*nine))
      (by dominance only)

theorem mount_sym (v : ℋ (X 4)) : K.Sym z 0 mount v := by
  have h := Casting.jac_slow (chart_drift_z v)
  simp only [Scale.Sym, Real.rpow_zero]
  refine Gauge.Sym.pi fun i => Gauge.Sym.pi fun j => ?_
  simp only [mount, columns, Matrix.of_apply, pullTen_eq]
  exact (Casting.jac_test h _).coord i

theorem Near.top {f : ℋ LF} (hu : Near w u) (g : AxisContent w.t f) :
    K.Sym z 0 (glass f).topB u :=
  ((tip_glass g).glances hu).2.2

/-! ## Pole estimates -/

namespace Pass
variable (h : Pass w)
include h

theorem optic : AxisContent w.t 0 :=
  Soft.content (bearing_seg (quiet_zero _) h.time)

theorem A_bd : K.Bd 0 w.A := (mount_sym w.x).kval

theorem dMountAt_sym (hu : Near w u) : K.Sym z (4*nine) w.dMountAt u := by
  have hf := sym_fderiv (mount_sym u.1)
  exact (((Gauge.Drift.kid u).fst.kthen hf).keval (h.liftY_sym hu).fst).kmono (by price)

theorem dA_bd : K.Bd (4*nine) w.dA := (h.dMountAt_sym (near_self w)).kval

theorem B_bd : K.Bd 0 w.B := ((near_self w).top h.optic).kval

theorem phaseAt_sym (hu : Near w u) : K.Sym z (4*nine) w.phaseAt u :=
  ((sym_fderiv (hu.top h.optic)).keval (h.liftY_sym hu)).kmono (by price)

theorem phase_bd : K.Bd (4*nine) w.phase := (h.phaseAt_sym (near_self w)).kval

theorem dView_bd : K.Bd nine w.dView := by
  have he : K.Bd nine w.HMetric := by
    apply (h.setup.smooth h.time _ (near_self w).box).kval.fst.congr
    unfold HMetric; evt [h.event] with e; rw [e]
  unfold dView
  refine .prodMk (.prodMk ?_ .zero) .zero
  exact (h.A_bd.el_mulVec he).mono (by price)

section

private local instance : Axes Glass.View (Fin (Module.finrank ℝ Glass.View)) :=
  .ofBasis (Module.finBasis ℝ _)

private theorem point_sym {v : ℋ Glass.View} (hv : K.Bd (-179*nine) (v - w.G.view w.o)) :
    K.Sym 0 0 (Glass.pointFn Glass.topB) v := by
  obtain ⟨a, hc, hg⟩ := ((tip_glass h.optic).glances (near_self w)).1
  exact Patch.sym_cv (Cv.perturb_bd hc hv (by price)) (Glass.topB_ofPoint.reg hg)

theorem medium_bd : K.Bd nine w.medium := by
  have hh := sym_fderiv (h.point_sym (v := w.G.view w.o) (by simp only [sub_self]; exact .zero))
  exact (hh.kval.clm_apply h.dView_bd).mono (by price)

theorem view_add (σ : ℋ ℝ) :
    Ev ((glass (σ • w.l)).view w.o = w.G.view w.o + σ • w.dView) := by
  evt [h.event] with he
  simp only [Glass.view, Glass.optic, dView, G, glass, viewGlass, A,
    HMetric, he, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  simp only [← mount_mulVec, metric, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    Prod.fst_zero, add_zero, Matrix.mulVec_add]
  rw [← Matrix.mulVec_smul]; rfl

/-- At the pole, on changing the low input, the view changes exactly linearly.
Taylor the principal read matrix as a smooth function of this view. -/
theorem medium_taylor {σ : ℋ ℝ} (hs : K.Bd (-180*nine) σ) :
    K.Bd (-350*nine) ((glass (σ • w.l)).topB w.o - (w.B + σ • w.medium)) := by
  have hv : K.Bd (-179*nine) ((glass (σ • w.l)).view w.o - w.G.view w.o) := by
    refine ((hs.smul h.dView_bd).mono (by price)).congr ?_
    evt [h.view_add σ] with e; rw [e]; abel
  refine ((sym_taylor (fun _ hv => h.point_sym hv) hv).mono (by price)).congr ?_
  evt [h.view_add σ] with e
  rw [← Glass.topB_ofPoint.raw, ← Glass.topB_ofPoint.raw, e,
    add_sub_cancel_left, map_smul]
  rfl

end

theorem dB_bd : K.Bd (4*nine) w.dB :=
  (h.medium_bd.mono (by price)).add h.phase_bd

end Pass

/-! ## Symbols on patches -/

variable {P : Patch pScope}

omit [Epoch] [Ladder] [Tools] in
theorem cxL_bd {ι κ : Type} [Fintype ι] [Fintype κ] {a : ℋ (Matrix ι κ ℝ)} {p : ℝ}
    (ha : K.Bd p a) : K.Bd p (cxL a) :=
  .of_dom (ha.dom.clm cxL)

/-- Principal read, complexified, with the depth factor.
See `Pass.error` for the bound on the difference. -/
def top [Cur] (w : Blank) (f : LF) : Symbol BIndex IdS :=
  fun u => w.d ^ (1/2 : ℝ) • cxL ((glass f).topB u)

namespace Pass
variable (h : Pass w)
include h

theorem scale (l : Lens w.ship w.t P) :
    K.Bd (nine - (1/2)*P.ℓ) (w.d^(1/2 : ℝ)) := by
  have hp : Ev (0 < w.d) := .all (Birth.d_pos ..)
  have hm := l.mag
  change K.Mag _ (w.ship.parcel.tone / w.d) at hm
  dominance only [hp, hm, h.sail.shape.tone_hi]

theorem low {σ : ℋ ℝ} (hs : K.Bd (-180*nine) σ) :
    AxisLow w.t nine (σ • w.l) := fun x hx =>
  ((Gauge.Sym.const hs.dom).smul (h.setup.smooth h.time _ hx)).mono (by dominance only)

theorem error (l : Lens w.ship w.t P)
    {σ : ℋ ℝ} (g : AxisContent w.t (σ • w.l)) :
    K.ASym P.cap (-0.7*p) (w.readAt σ - w.top (σ • w.l)) P.z := by
  have he := ((g.fits l.axis).lead_read.error (h := 1)
    (by change K.Bd (0.03*p) _; dominance only)) _ P.box_self
  change K.ASym P.cap ((1/2)*P.ℓ - 0.79*p) _ _ at he
  refine (((Gauge.Sym.const (h.scale l).dom).smul he).mono (by dominance only)).congr ?_
  refine .all (Filter.Eventually.of_forall fun u => ?_)
  simp only [readAt, top, Pi.sub_apply, Pi.smul_apply, smul_sub]; rfl

theorem read_sym (l : Lens w.ship w.t P) : P.Sym nine w.read := by
  intro u hu
  have hs := pScope.regular_read.sym (h.optic.fits l.axis) ps_one u hu
  simp only [read, readAt, zero_smul]
  change K.ASym P.cap nine _ _
  change K.ASym P.cap _ _ _ at hs
  exact ((Gauge.Sym.const (h.scale l).dom).smul hs).mono
    (t := K.val ^ nine) (by dominance only)

theorem patch_pos (l : Lens w.ship w.t P) {u : ℋ Z4} (hu : P.box u) :
    Cv (X.tail u.1) Cyl.focus := by
  have hb : K.Bd (-0.02*p) (u.1 - P.z.1) := hu.1
  have ht := (hb.add_max l.axis.center).tail
  simp only [sub_add_sub_cancel, X.tail_sub, axisEvent, X.tail_cons] at ht
  exact Cv.perturb_bd cv_const ht (by price)

theorem adv_sym (l : Lens w.ship w.t P) : P.Sym (1.1*p) w.adv := by
  intro u hu
  let cap : ℋ ((Fin 4 ⊕ Fin 3) → ℝ) := fun i => K.val ^ P.cap i
  have hp := pos_fits (u := u) (c := cap) fun i => by
    simp only [cap, Patch.cap, Sum.elim_inl, l.slope]
    exact .refl
  have hy := (h.motion (h.patch_pos l hu)).comp (x := u) hp
  have hf := freq_sym (c := cap) (fun _ => .refl) hu.freq.bd
  have hs := Gauge.Sym.sum Finset.univ fun i _ => (hf.coord i).mul (hy.coord i)
  have he := (Gauge.Sym.fixed Complex.I).mul (hs.clm Complex.ofRealCLM)
  have hl : P.ℓ ≤ 1.04*p := P.upper
  exact he.mono (t := K.val ^ (1.1*p)) (by dominance only [hl])

theorem adv_ok : FlightOK w.ship w.t w.adv (1.1*p) := by
  refine h.sail.ok fun P l => ?_
  have hs := h.adv_sym l _ P.box_self
  refine ⟨hs, ?_⟩
  have he : ∀ [Cur] (u : ℝ), w.adv (P.z.1, u • P.z.2) = u • w.adv P.z := by
    intro _ u
    simp only [adv, smul_dotProduct, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
    exact mul_left_comm ..
  simp only [he]
  exact (K.plot_id _).smul (.const_bd (Scale.Bd.of_dom hs.val))

theorem read_ok : FlightOK w.ship w.t w.read nine := by
  refine h.sail.ok fun P l => ⟨h.read_sym l _ P.box_self, ?_⟩
  simp only [read, readAt, Pi.smul_apply, zero_smul]
  exact (Scale.Plot.const_bd (h.scale l)).smul
    (radial pScope.regular_read (h.optic.fits l.axis) ⟨1, by norm_num⟩)

end Pass

/-! ## From patches to modes

Work on a mode (`Cut`): after normalizing frequency, we're very close
to the pole; homogeneity gives the model for `readAt` (`Cut.lead`).
-/

/-- Conditions used of a patch at an actual mode. -/
structure Cut (w : ℋ Blank) (P : Patch pScope) : Prop extends Lens w.ship w.t P where
  tip : Tip rates w.x P.ℓ P.z

theorem Pass.cut {x : ℋ (X 3)} {k : ℋ Net.Key} (h : Pass w)
    (hx : Ev (x ∈ w.ship.parcel.box)) (hk : Ev (k ∈ w.ship.parcel.band)) :
    ∃ P : Patch pScope, (∀ [Cur], P.z = mode w.ship w.t x k) ∧ Cut w P := by
  obtain ⟨P, e, hP, ht⟩ := h.sail.tip hx hk
  exact ⟨P, congrFun e _, hP, ht⟩

def normalize (u : Z4) := (u.1, (lam u)⁻¹ • u.2)

namespace Cut
variable (c : Cut w P) (h : Pass w)
include c

theorem positive : Ev (0 < lam P.z) := c.tip.neg.mono fun h => neg_pos.mpr h

theorem size : K.Mag P.ℓ (lam P.z) := c.tip.freq.neg

theorem near : Near w (normalize P.z) := c.tip.normalize Fact.out

theorem scaled :
    Ev (((normalize P.z).1, lam P.z • (normalize P.z).2) = P.z) := by
  evt [c.positive] with hp
  simp [normalize, hp.ne']

theorem top_base {f : ℋ LF} (g : AxisContent w.t f) :
    Ev (w.top f P.z = w.weight P.z • cxL ((glass f).topB (normalize P.z))) := by
  evt [((tip_glass g).glances c.near).2.1, c.positive, c.scaled] with hg hp he
  have e := Glass.topB_ofPoint.dil hg.toGood hp
  rw [he] at e
  rw [top, e, map_smul, smul_smul]
  rfl

include h

theorem cost : K.Bd nine (w.weight P.z) := by
  have hl : K.Bd ((1/2)*P.ℓ) (lam P.z ^ (1/2 : ℝ)) := by dominance only [c.size, c.positive]
  exact ((h.scale c.toLens).mul hl).mono (by price)

theorem lead {σ : ℋ ℝ} (g : AxisContent w.t (σ • w.l)) :
    K.Bd (-350*nine)
      (w.readAt σ P.z - w.weight P.z • cxL ((glass (σ • w.l)).topB w.o)) := by
  have he := Scale.Bd.of_dom (h.error c.toLens g).val
  have hs := cxL_bd (Patch.sym_spread (fun _ ht => Near.top ht g) c.near)
  simp only [map_sub] at hs
  simp only [Pi.sub_apply] at he
  evrw [c.top_base g] at he
  have hx := (c.cost h).smul hs
  simp only [smul_sub] at hx
  exact via he hx (by price)

theorem base :
    K.Bd (-350*nine) (w.read P.z - w.weight P.z • cxL w.B) := by
  simpa only [read, B, G, zero_smul] using
    c.lead h (σ := 0) (by simpa only [zero_smul] using h.optic)

theorem affine {σ : ℋ ℝ} (hs : K.Bd (-180*nine) σ) :
    K.Bd (-340*nine)
      (w.readAt σ P.z - w.weight P.z • cxL (w.B + σ • w.medium)) := by
  have he := c.lead h (FlightFilm.axis_content (h.low hs) (by price))
  have hm := cxL_bd (h.medium_taylor hs)
  have hx := (c.cost h).smul hm
  simp only [map_sub, smul_sub] at hx
  exact via he hx (by price)

/-- Lipschitz on the very same affine error gives control even on the
much smaller secant scale (`tiny`). -/
theorem secant :
    K.Bd (-150*nine) (w.sec P.z - w.weight P.z • cxL w.medium) := by
  have err : (K.ball ℝ).On (K.ball _) (-180*nine) (-340*nine)
      (fun σ => w.readAt σ P.z - w.weight P.z • cxL (w.B + σ • w.medium)) := by
    refine ⟨fun hs => c.affine h hs, ?_⟩
    intro σ p
    have s := p.plot.normed
    have g : P.Arc (fun t => glass (σ t • w.l)) :=
      FlightFilm.axis_arc c.axis (fun _ ht => h.low (p.bd _ ht)) (by price) (fun _ hx =>
        s.smul (.const_bd (h.setup.smooth h.time _ hx).kval))
    have one : pScope.ArcSmall (fun _ => 1) := ⟨K.plot_const _ _, fun _ _ => ps_one⟩
    have u := (Scale.Plot.const_bd (h.scale c.toLens)).smul (pScope.regular_read.plot g one)
    have v := (Scale.Plot.const_bd h.B_bd).add (s.smul (.const_bd h.medium_bd))
    exact (u.sub ((Scale.Plot.const_bd (c.cost h)).smul (v.map cxL))).ball
  have ti : K.Mag (-b) tiny := K.pow_mag _
  refine ((ti.inv.bd.smul (err.lip_zero ti.bd (by price))).mono (by price)).congr ?_
  evt [ti.lo.ne_zero] with ht
  rw [zero_smul, add_zero, map_add, map_smul, smul_add, smul_comm _ tiny, ← sub_sub,
    sub_right_comm, sub_sub_sub_cancel_right, smul_sub, inv_smul_smul₀ ht]
  rfl

end Cut

/-! ## Commutator

The scalar advection commutes at zeroth order; the first-order term is
the derivative along the cotangent lift. Pass to the homogeneous symbol
and normalize frequency after, or equivalently before, this derivative.
-/

def stretch (r : ℝ) (u : Z4) : Z4 := (u.1, r • u.2)

theorem liftY_dil [Cur] (w : Blank) (u : Z4) (r : ℝ) :
    w.liftY (stretch r u) = stretch r (w.liftY u) := by
  simp only [liftY, stretch, Mat.mv_smul, smul_neg]

theorem phase_dil [Cur] (w : Blank) (u : Z4) (r : ℝ) (hr : 0 < r) (hu : w.G.Reg u) :
    fderiv ℝ (w.top 0) (stretch r u) (w.liftY (stretch r u)) =
      (w.d ^ (1/2 : ℝ) * r ^ (1/2 : ℝ)) • cxL (w.phaseAt u) := by
  have h : Moves w.G.topB (stretch r u) (stretch r (w.liftY u)) _
      (r ^ (1/2 : ℝ) • w.phaseAt u) :=
    ⟨(Glass.topB_ofPoint.cAt_one (hu.dil hr)).diff le_rfl, rfl,
      Glass.topB_ofPoint.fderiv_dil hu hr _⟩
  rw [liftY_dil, ← smul_smul, ← map_smul]
  exact (h.map (w.d ^ (1/2 : ℝ) • cxL)).velocity

section
omit [Ladder] [Tools]
variable [Cur] {w : Blank} {u : Z4}

theorem adv_deriv (hy : DifferentiableAt ℝ w.Y (X.tail u.1)) (v : Z4) :
    fderiv ℝ w.adv u v = Complex.I * (((u.2 ⬝ᵥ
      fderiv ℝ w.Y (X.tail u.1) (X.tail v.1) + v.2 ⬝ᵥ w.Y (X.tail u.1)) : ℝ) : ℂ) := by
  have h := Moves.id u v
  exact ((h.snd.dot (h.fst.tail.trans (.of_diff hy))).map (Complex.I • Complex.ofRealCLM)).velocity

theorem pd_adv_freq (hy : DifferentiableAt ℝ w.Y (X.tail u.1)) (i : Fin 3) :
    pd (.inr i) w.adv u = Complex.I * ((w.liftY u).1 i.succ : ℂ) := by
  rw [pd, adv_deriv hy, axis_inr]
  simp [liftY, dotProduct, axis_apply]

theorem pd_adv_space (hy : DifferentiableAt ℝ w.Y (X.tail u.1)) (i : Fin 3) :
    pd (.inl (PS.sp i)) w.adv u = -(Complex.I * ((w.liftY u).2 i : ℂ)) := by
  change pd (.inl i.succ) w.adv u = _
  rw [pd, adv_deriv hy, axis_inl]
  have e : X.tail (axis (X 4) i.succ) = axis (X 3) i := by
    ext; simp [X.tail_apply, axis_apply]
  simp only [e, zero_dotProduct, add_zero, liftY, Pi.neg_apply, Complex.ofReal_neg,
    mul_neg, neg_neg]
  rw [dotProduct_comm]; rfl

/-- The commutator for the truncated (through first order) products.
No derivative in time because the point motion is spatial. -/
theorem principal_comm (hy : DifferentiableAt ℝ w.Y (X.tail u.1)) :
    approx 1 2 w.adv w.read u - approx 1 2 w.read w.adv u =
      fderiv ℝ w.read u (w.liftY u) := by
  refine Eq.trans ?_ (fderiv_eq_sum w.read u (w.liftY u)).symm
  rw [Fintype.sum_sum_type, Fin.sum_univ_succ]
  simp only [approx_two, Complex.ofReal_one, mul_one, pd_adv_freq hy,
    pd_adv_space hy, Axes.coord_inl, Axes.coord_inr, Axes.coord_pi]
  have hx : (w.liftY u).1 0 = 0 := by rfl
  have jl (a : ℂ) (x : Matrix BIndex IdS ℂ) : Join.m a x = a • x := rfl
  have jr (x : Matrix BIndex IdS ℂ) (a : ℂ) : Join.m x a = a • x := rfl
  simp only [hx, zero_smul, zero_add, jl, jr, add_sub_add_left_eq_sub, Finset.smul_sum,
    smul_smul, mul_neg, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  simp only [neg_smul, Complex.coe_smul, Finset.sum_neg_distrib, sub_neg_eq_add]
  rfl

end

namespace Cut
variable (c : Cut w P) (h : Pass w)
include c h

/-- Lift derivative: for the principal read this scales exactly by homogeneity;
after scaling, approximate at pole as for the base. -/
theorem phase :
    K.Bd (-350*nine) (fderiv ℝ (w.top 0) P.z (w.liftY P.z) -
      w.weight P.z • cxL w.phase) := by
  have hf := cxL_bd (Patch.sym_spread (fun _ ht => h.phaseAt_sym ht) c.near)
  refine (((c.cost h).smul hf).mono (by price)).congr ?_
  evt [((tip_glass h.optic).glances c.near).2.1, c.positive, c.scaled] with hg hp he
  have e := phase_dil w _ _ hp hg
  change stretch _ _ = _ at he
  rw [he] at e
  rw [e, map_sub, smul_sub]; rfl

/-- Cost of the lift derivative is small with the patch caps:
frequency component grows with frequency, but so does inverse frequency cap. -/
theorem liftY_coord (i : Fin 4 ⊕ Fin 3) :
    K.Bd (4*nine - P.cap i) (Axes.coord i (w.liftY P.z)) := by
  have e : Ev (w.liftY P.z = stretch (lam P.z) (w.liftY (normalize P.z))) := by
    evt [c.scaled] with he
    rw [← liftY_dil, stretch, he]
  evrw [e]
  have hb := (h.liftY_sym c.near).kval
  cases i with
  | inl i =>
    exact (hb.fst.coord i).mono (by simp only [Patch.cap, Sum.elim_inl, c.slope]; price)
  | inr i =>
    exact ((c.size.bd.smul hb.snd).coord i).mono (by simp only [Patch.cap, Sum.elim_inr]; price)

theorem lift :
    K.Bd (-350*nine) (fderiv ℝ w.read P.z (w.liftY P.z) -
      w.weight P.z • cxL w.phase) := by
  have he : K.ASym P.cap (-0.7*p) (w.read - w.top 0) P.z := by
    simpa only [zero_smul, read] using h.error c.toLens (σ := 0)
      (by simpa only [zero_smul] using h.optic)
  have herr := boost he (c.liftY_coord h)
  have hr := h.read_sym c.toLens _ P.box_self
  refine via (herr.congr ?_) (c.phase h) (by price)
  evt [he.uc.diff le_top, hr.uc.diff le_top] with he hr
  have ht : DifferentiableAt ℝ (w.top 0) P.z := by
    simpa only [sub_sub_cancel] using! hr.sub he
  rw [fderiv_sub hr ht]; rfl

theorem commutator :
    K.Bd (-350*nine) (w.comm P.z - w.weight P.z • cxL w.phase) := by
  have hd := c.slope
  have hl := c.tip.lower
  have h0 : 0 ≤ 0.23*pScope.r := by change _ ≤ 0.23*p; price
  have hx : P.d < pScope.plan.d := by change _ < 0.7*p; price
  have hk : -P.ℓ < -(pScope.plan.d + 0) := by change _ < -(0.7*p + 0); price
  have ha := (h.adv_sym c.toLens).stencil h0
  have hb := (h.read_sym c.toLens).stencil h0
  have ea := (ha.expansion hb (K.const_bd 1) hx hk 2).bd
  have eb := (hb.expansion ha (K.const_bd 1) hx hk 2).bd
  refine via ((ea.sub_max eb).congr ?_) (c.lift h) (by price)
  evt [(h.motion c.near.tail).uc.diff le_top] with hy
  rw [← principal_comm (u := P.z) hy, comm, Pi.sub_apply]
  exact sub_sub_sub_comm ..

/-- Effective read variation on modes: has exactly the desired pole
model to principal order (`Cut.base` is the corresponding static estimate). -/
theorem dRead :
    K.Bd (-150*nine) (w.dRead P.z - w.weight P.z • cxL w.dB) := by
  refine ((c.secant h).add ((c.commutator h).mono (by price))).congr ?_
  refine .all ?_
  intro; rw [Blank.dRead, Pi.add_apply, Blank.dB, map_add, smul_add]
  abel

end Cut

/-! ## Reading the column identities -/

section
variable [Cur] (w : Blank)

def col := w.A * w.C
def dCol := w.dA * w.C + w.A * w.dC
def panel := w.B * w.col
def dPanel := w.dB * w.col + w.B * w.dCol

def spin := w.ds.1.2
def frameData := Face.motion w.s w.ds w.a
def pol := Glass.pol (w.a - (jac w.Y Cyl.focus).tr / 2) w.spin

end

namespace Pass
variable (h : Pass w)
include h

/-- Column identities: physical identity, zero constraint variation,
physical variation by the polarization matrix `pol`.
Here `variation_panel` gives these identities before adjusting `dC`
for scalar message rescaling (`a`). -/
theorem panels : Ev (
    w.panel.submatrix BIndex.y id = 1 ∧
    w.dPanel.submatrix BIndex.c id = 0 ∧
    w.dPanel.submatrix BIndex.y id = w.pol) := by
  evt [(Casting.Equipment.maps.high w.t).uc 2 le_top, h.valid, h.marked.frame,
    LowBook.temporal, (LowBook.sym (w.s.pose.event w.t)).uc.ev_one le_top] with hu hv he ht hr
  have e := variation_panel hu hv he (ht _) hr w.HMetric w.ds (frozen 0)
  dsimp only at e
  have g : viewGlass g0 (frozen 0) = w.G := by
    have gm : metric 0 = g0 := add_zero _
    rw [G, glass, gm]
  rw [g] at e
  let dC := Ep.dPanel w.t g0 w.s w.HMetric w.ds
  let M := w.dB * w.col + w.B * (w.dA * w.C + w.A * dC)
  change w.panel.submatrix _ _ = 0 ∧ w.panel.submatrix _ _ = 1 ∧
    M.submatrix _ _ = 0 ∧ M.submatrix _ _ = _ at e
  have hm : w.dPanel = M + w.a • w.panel := by
    have : w.dC = dC + w.a • w.C := rfl
    simp only [dPanel, M, panel, dCol, col, this, Matrix.mul_add,
      Matrix.mul_smul]
    abel
  rw [hm]
  simp only [Matrix.submatrix_add, Matrix.submatrix_smul, e.1, e.2.1, e.2.2.1,
    Pi.add_apply, Pi.smul_apply, e.2.2.2, smul_zero, add_zero, true_and]
  change Glass.pol (-(jac w.Y Cyl.focus).tr / 2) w.spin + _ = _
  rw [pol, Glass.pol, Glass.pol, neg_div, sub_eq_add_neg, add_smul]
  abel

theorem col_bd : K.Bd nine w.col :=
  (h.A_bd.el_mul h.marked.panel).mono (by price)

theorem dCol_bd : K.Bd (5*nine) w.dCol :=
  ((h.dA_bd.el_mul h.marked.panel).add_max (h.A_bd.el_mul h.marked.panel')).mono (by price)

theorem pol_bd : K.Bd (5*nine) w.pol := by
  let L : Matrix BIndex (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toContinuousLinearMap
      ⟨⟨fun A => A.submatrix BIndex.y id, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hd : K.Bd (5*nine) w.dPanel :=
    ((h.dB_bd.el_mul h.col_bd).add_max (h.B_bd.el_mul h.dCol_bd)).mono (by price)
  exact (Scale.Bd.of_dom (hd.dom.clm L)).congr (h.panels.mono fun e => e.2.2)

end Pass

theorem frame_eq (F : FVec) (u : Z3) : frame F u = F.lo Cyl.focus u := by
  have e : F.field Cyl.focus = fun x => F.field 0 (x - Cyl.focus) := by
    funext x; simp [FVec.field]
  simp only [frame, FVec.lo, FVec.left, FVec.phase, center, e]
  have je : jac (fun x => F.field 0 (x-Cyl.focus)) u.1 = jac (F.field 0) (u.1-Cyl.focus) := by
    ext; simp only [jac_apply, pd, fderiv_comp_sub]
  rw [je]

def spatial (u : Z4) : Z3 := (X.tail u.1, u.2)

/-- `pol - adv` acts as the prescribed frame on modes. -/
theorem Cut.frame_mode (c : Cut w P) (h : Pass w) :
    K.Bd (-200*nine)
      ((cxL w.pol - w.adv P.z • 1) - frame w.F (spatial P.z)) := by
  have hf := c.tip.field (Fact.out)
    (by price) (by unfold tipSlack; price)
    (fun _ hx => h.motion (Cv.perturb_bd cv_const hx (by price))) w.spin w.a
  have he : K.Bd (-200*nine)
      ((cxL w.pol - w.adv P.z • 1) - w.frameData.lo Cyl.focus (spatial P.z)) := by
    have hp := hf.1
    change K.Bd _ (w.frameData.phase Cyl.focus (spatial P.z) - _) at hp
    have hp' := (K.const_bd Complex.I).mul (Scale.Bd.of_dom (hp.dom.clm Complex.ofRealCLM))
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1
    refine ((hp'.smul (K.const_bd M)).mono (by price)).congr ?_
    evt [hf.2] with e
    change ∀ _, (jac (w.frameData.field _) _).tr = _ at e
    rw [FVec.lo, FVec.left, e, adv]
    have s : w.frameData .scalar = w.a := rfl
    have r : w.frameData .spin = w.spin := rfl
    rw [s, r, Complex.ofRealCLM_apply, Complex.ofReal_sub, mul_sub, sub_smul, neg_mul, neg_smul]
    change _ = _ - (_ + cxL w.pol)
    dsimp only [M]; abel
  have hl := c.tip.lower
  have hu := c.tip.upper
  have hf := Scale.Bd.of_dom
    (FVec.lo_sym h.marked.mem c.near.tail_pos (by price) P.freq.bd (by price)).val
  refine via he (hf.congr ?_) (by price)
  refine .all ?_
  intro
  rw [frame_eq]
  have e := FVec.lo_add (w.frameData - w.F) w.F Cyl.focus
  rw [sub_add_cancel] at e
  rw [e, Pi.add_apply, add_sub_cancel_right]
  rfl

/-! ## Action on one comoving parcel -/

variable {y : ℋ (X 3)}

section
variable {A E F : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [Join A E F] [Join.OK A E F]

def sl [Cur] (w : Blank) (a : Z4 → A) : Z3 → A :=
  fun z => a (X.cons w.t z.1, z.2)

def op [Cur] (w : Blank) (a : Z4 → A) : (X 3 → E) → X 3 → F :=
  cpOp w.ship w.t (w.sl a)

/-- Charging the action: symbol on modes, input on box. -/
theorem Pass.act (h : Pass w)
    {a : ℋ (Z4 → A)} {f : ℋ (X 3 → E)} {p q : ℝ}
    (ha : ∀ P : Patch pScope, Cut w P → K.Bd p (a P.z))
    (hf : Margin w.i q f) : Margin w.i (p+q+nine) (w.op a f) := by
  intro y hy
  apply Scale.Bd.of_dom
  refine (cp_box (N := K.val ^ p) h.sail.shape ?_ (fun v hv => (hf v hv).dom)).trans ?_
  · intro k hk
    obtain ⟨P, he, hc⟩ := h.cut hy hk
    have ha := ha P hc
    simp only [he] at ha
    exact ha.dom
  · dominance only

omit [Ladder] [Tools]
variable [Cur] (w : Blank) (a a' : Z4 → A) (f g : X 3 → E) (c : ℝ)

theorem op_add_left : w.op (a+a') f = w.op a f + w.op a' f :=
  funext fun _ => cpOp_add_left ..

theorem op_add_right : w.op a (f+g) = w.op a f + w.op a g :=
  funext fun _ => cpOp_add_right ..

theorem op_sub_left : w.op (a-a') f = w.op a f - w.op a' f :=
  funext fun _ => cpOp_sub_left ..

theorem op_sub_right : w.op a (f-g) = w.op a f - w.op a g :=
  funext fun _ => cpOp_sub_right ..

theorem op_smul_left : w.op (c • a) f = c • w.op a f := by
  rw [← Complex.coe_smul, ← Complex.coe_smul c (w.op a f)]
  exact funext fun _ => cpOp_smul_left ..

theorem op_smul_right : w.op a (c • f) = c • w.op a f := by
  rw [← Complex.coe_smul, ← Complex.coe_smul c (w.op a f)]
  exact funext fun _ => cpOp_smul_right ..

theorem cp_early (f : X 4 → E) (y : X 3) :
    cpOpT w.ship a f (X.cons w.t y) = w.op a (fun u => f (X.cons w.t u)) y := by
  rw [cpOpT, X.cons_zero, X.tail_cons]; rfl

end

/-! ## Gate: comoving data normalized by depth -/

section
variable [Cur] (w : Blank)

-- Depth normalization factor. Held constant in spacetime.

abbrev factor := w.d ^ (-Source.m rates)
def block (u : CLight) := w.factor • recast w.ship u
def page (u : CLight) (y : X 3) := w.block u (X.cons w.t y)
def U := w.page (baseBeam w.i)
def V := w.page w.du

/-- Input variation after adding back the advection. -/
def red := w.V + w.op w.adv w.U

end

namespace Pass
variable (h : Pass w)
include h

theorem roll {u : ℋ CLight} {r : ℝ} (hu : OnBoard w.ship u r) :
    Roll w.ship.parcel (w.block u) w.t fastT (K.val ^ r) := by
  refine ((Casting.pull_roll h.sail (hu _ h.time)).smul h.sail.shape
    (a := fun _ => w.factor) (.const .refl)).mono ?_
  refine Gauge.Dom.refl.congr (.all ?_)
  intro
  have hp : 0 < w.d := w.ship.d_pos w.t
  rw [← mul_assoc, factor, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, one_mul]

theorem packed_U : Packed w.ship.parcel w.U (K.val ^ nine) :=
  (h.roll (Dock.beam h.born)).slice

theorem U_bd : Margin w.i nine w.U :=
  fun _ hy => Scale.Bd.of_dom (h.packed_U.val hy)

theorem V_bd : Margin w.i (5*p) w.V :=
  fun _ hy => Scale.Bd.of_dom ((h.roll h.board).slice.val hy)

end Pass

/-! ## Real matrices acting on complex vectors

Bundle as a real bilinear map `push`. The action is complex-linear
in the vector, which will be used to commute with packet averages.
-/

section
omit [Epoch] [Ladder] [Tools]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def push : Matrix ι κ ℝ →L[ℝ] (κ → ℂ) →L[ℝ] (ι → ℂ) :=
  (Matrix.mulVecBilin ℝ ℝ ∘ₗ cxLin).toContinuousBilinearMap

theorem push_mul {ν : Type} [Fintype ν] (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ)
    (v : ν → ℂ) : push (A * B) v = push A (push B v) := by
  change (cx (A * B)).mulVec _ = _
  rw [cx_mul, ← Matrix.mulVec_mulVec]; rfl

theorem push_one [DecidableEq ι] (v : ι → ℂ) : push 1 v = v := by
  change (cx 1).mulVec v = v
  rw [cx_one, Matrix.one_mulVec]

end

section
omit [Tools]
variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {M N : ℋ (Matrix ι κ ℝ)} {u v : ℋ (κ → ℂ)} {a b : ℝ}

theorem push_bd (hm : K.Bd a M) (hu : K.Bd b u) : K.Bd (a+b) (push M u) :=
  (cxL_bd hm).el_mulVec hu

theorem push_cmp (hm : K.Bd (-350*nine) (M-N)) (hn : K.Bd (4*nine) N)
    (hu : K.Bd (-50*nine) (u-v)) (hv : K.Bd (4*nine) v) :
    K.Bd (-46*nine) (push M u - push N v) := by
  have hb := hu.add_max hv
  simp only [sub_add_cancel] at hb
  have he := (push_bd hm hb).add_max (push_bd hn hu)
  simp only [map_sub, sub_apply, sub_add_sub_cancel] at he
  exact he.mono (by price)

end

/-! ## Inputs

Show that `U` and the de-advected input `red` agree with their
column models (`U_cmp`, `red_cmp`).

* `exactWind`: true derivative along `Y`. `advection`: the
  `Op(adv)` version agrees.
* `wind_data`: apply Leibniz; both `mount` and the tensor
  (still in Eulerian components but sampled at aligned points)
  contribute. `deAdvect` accounts for adding back advection on the
  tensor, before changing components.
* `mount` terms are slow, so may use axis values (`mount_gap`,
  `dMount_gap`).
-/

section
omit [Ladder] [Tools]
variable [Cur] (w : Blank) (u : CLight)

/-- `Face.coord` extended to spacetime. -/
def coords (x : X 4) := w.factor • u (chart x)
abbrev loc (y : X 3) := Face.pos w.i y
abbrev point (y : X 3) := X.cons w.t (w.loc y)
abbrev wind (y : X 3) := sp (w.Y (w.loc y))
def dMount (y : X 3) := fderiv ℝ mount (w.point y) (w.wind y)

theorem point_eq (y : X 3) : w.ship.com (X.cons w.t y) = w.point y :=
  w.ship.com_cons ..

theorem mount_pull (x : X 4) :
    pullTenℂ chart u x = push (mount x) (u (chart x)) := by
  change _ = (cx (mount x)).mulVec _
  funext i
  apply Complex.ext <;>
    simp [Matrix.mulVec, dotProduct, cx, pullTenℂ, ← mount_mulVec]

theorem block_eq : w.block u ∘ w.ship.uncom =
    fun x => push (mount x) (w.coords u x) := by
  funext x
  change w.factor • pullTenℂ chart u (w.ship.com (w.ship.uncom x)) = _
  rw [w.ship.com_uncom, mount_pull]
  exact (map_smul (push _) w.factor _).symm

theorem page_eq (y : X 3) :
    w.page u y = push (mount (w.point y)) (Face.coord w.i u (w.loc y)) := by
  have e := congrFun (w.block_eq u) (w.ship.com (X.cons w.t y))
  rw [Function.comp_apply, w.ship.uncom_com, point_eq] at e
  exact e

theorem coords_reg (y : X 3) (h : DifferentiableAt ℝ (u ∘ lab w.ship) (X.cons w.t y)) :
    DifferentiableAt ℝ (w.coords u) (w.point y) := by
  have e : w.coords u = w.factor • ((u ∘ lab w.ship) ∘ w.ship.uncom) := by
    funext x
    change _ = w.factor • u (chart (w.ship.com (w.ship.uncom x)))
    rw [w.ship.com_uncom]
    rfl
  rw [e]
  apply DifferentiableAt.const_smul
  refine DifferentiableAt.comp _ ?_ ((Casting.uncom_reg _ _).diff (by decide))
  rwa [← point_eq, w.ship.uncom_com]

theorem diff_point (y : X 3) (hm : DifferentiableAt ℝ mount (w.point y))
    (hu : DifferentiableAt ℝ (w.coords u) (w.point y)) :
    fderiv ℝ (w.block u ∘ w.ship.uncom) (w.point y) (w.wind y) =
      push (mount (w.point y)) (fderiv ℝ (Face.coord w.i u) (w.loc y) (w.Y (w.loc y))) +
      push (w.dMount y) (Face.coord w.i u (w.loc y)) := by
  have du := Moves.of_diff (v := w.wind y) hu
  have e := ((Moves.const _ _ w.t).cons (Moves.id (w.loc y) (w.Y (w.loc y)))).trans du
  change Moves (Face.coord w.i u) _ _ _ _ at e
  rw [block_eq, e.velocity]
  exact (((Moves.of_diff hm).map push).clm_apply du).velocity

def exactWind (y : X 3) :=
  fderiv ℝ (w.block (baseBeam w.i) ∘ w.ship.uncom) (w.point y) (w.wind y)

theorem wind_eq (y : X 3) :
    w.exactWind y = ∑ i : Fin 3, w.Y (w.loc y) i •
      w.ship.pt i.succ (w.block (baseBeam w.i)) (X.cons w.t y) := by
  rw [exactWind, fderiv_eq_sum, Fin.sum_univ_succ]
  simp only [Axes.coord_pi, show w.wind y = X.cons 0 (w.Y (w.loc y)) from rfl,
    X.cons_zero, X.cons_succ, zero_smul, zero_add, Birth.pt, Function.comp_apply, point_eq]

def iq (i : Fin 3) (z : Z4) := Complex.I * (z.2 i : ℂ)

theorem adv_eq (y : X 3) :
    w.op w.adv w.U y = ∑ i, w.Y (w.loc y) i • w.op (iq i) w.U y := by
  simp only [op, cpOp, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e (a : ℂ) (v : Ten ℂ) : Join.m a v = a • v := rfl
  simp only [e, sl, adv, dotProduct, X.tail_cons, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.coe_smul, smul_comm ((w.Y _ i : ℝ) : ℂ), smul_smul _ (iq ..), mul_comm _ (iq ..),
      ← mul_assoc Complex.I]
  rfl

end

namespace Pass
variable (h : Pass w) (hy : Ev (y ∈ w.ship.parcel.box))
include h hy

theorem loc_near : Near w (w.point y, w.o.2) := by
  suffices K.Bd (-0.4*α*p) (X.cons w.t (w.ship.pos w.t y) - w.x) from
    this.prodMk (by simp only [sub_self]; exact .zero)
  simp only [x, axisEvent, ← X.cons_sub, sub_self]
  exact .cons .zero ((h.sail.air.pos_bd (h.sail.shape.box_size hy)).mono (by price))

theorem Y_bd : K.Bd (2*nine) (w.Y (w.loc y)) :=
  (h.motion (h.loc_near hy).tail).kval

theorem advection :
    K.Bd (-200*nine) (w.op w.adv w.U y - w.exactWind y) := by
  simp only [adv_eq, wind_eq, ← Finset.sum_sub_distrib, ← smul_sub]
  refine .sum _ fun i _ => ?_
  have hh := ((h.roll (Dock.beam h.born)).cp_freq h.sail.shape h.sail.air i hy).negl
    (K.pow_mag _).bd.modt (-300*nine)
  simp only [cp_early] at hh
  exact (((h.Y_bd hy).coord i).smul hh).mono (by price)

theorem mount_gap : K.Bd (-350*nine) (mount (w.point y) - w.A) :=
  (Patch.sym_spread (fun _ _ => mount_sym _) (h.loc_near hy).fst).mono (by price)

theorem dMount_gap : K.Bd (-350*nine) (w.dMount y - w.dA) :=
  (Patch.sym_spread (fun _ ht => h.dMountAt_sym ht) (h.loc_near hy)).mono (by price)

theorem raw_bd : K.Bd (4*nine) (push w.C (w.msg y)) :=
  (push_bd h.marked.panel (h.marked.msg_bd hy)).mono (by price)

theorem U_cmp : K.Bd (-46*nine) (w.U y - push w.col (w.msg y)) := by
  simp only [U, page_eq, col, push_mul]
  exact push_cmp (h.mount_gap hy) (h.A_bd.mono (by price))
    (h.marked.beam hy) (h.raw_bd hy)

theorem wind_data : Ev (w.V y + w.exactWind y =
    push (w.dMount y) (Face.coord w.i (baseBeam w.i) (w.loc y)) +
    push (mount (w.point y)) (Face.deAdvect w.i w.s w.ds w.du (w.loc y))) := by
  have hb := ((Dock.beam h.born _ h.time).loc y hy).diff le_top
  evt [hb, (mount_sym (w.point y)).uc.diff le_top] with hb hm
  rw [V, page_eq, exactWind, diff_point _ _ _ hm (coords_reg _ _ _ hb), Face.deAdvect, map_add,
    ← add_assoc, add_comm]

theorem red_cmp : K.Bd (-46*nine) (w.red y - push w.dCol (w.msg y)) := by
  have ha := push_cmp (h.dMount_gap hy) h.dA_bd (h.marked.beam hy) (h.raw_bd hy)
  have hv : K.Bd (4*nine) (push w.dC (w.msg y)) :=
    (push_bd h.marked.panel' (h.marked.msg_bd hy)).mono (by price)
  have hb := push_cmp (h.mount_gap hy) (h.A_bd.mono (by price)) (h.marked.motion_beam hy) hv
  apply via (q := -46*nine) (y := w.V y + w.exactWind y)
  · simp only [red, Pi.add_apply, add_sub_add_left_eq_sub]
    exact h.advection hy
  · evrw [h.wind_data hy]
    simp only [dCol, map_add, add_apply, push_mul, add_sub_add_comm]
    exact ha.add hb
  · price

end Pass

/-! ## Synthesis

Near a mode we must retain a common frequency factor: different members of
a packet may still have different longitudinal frequencies. -/

section
omit [Ladder] [Tools]
variable [Cur] (w : Blank) (a : Z4 → ℂ) (y : X 3)
variable {ι κ : Type} [Fintype ι] [Fintype κ] (f : X 3 → κ → ℂ)

theorem op_map (L : (κ → ℂ) →L[ℂ] (ι → ℂ)) :
    w.op a (fun x => L (f x)) y = L (w.op a f y) := by
  rw [op, op, cpOp, cpOp, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, PO.hear_map]
  exact congrArg (_ • ·) (map_smul L _ _).symm

theorem push_through (M : Matrix ι κ ℝ) :
    w.op a (fun x => push M (f x)) y = push M (w.op a f y) :=
  op_map w a y f (cxL M).mulVecLin.toContinuousLinearMap

theorem op_push (N : Matrix ι κ ℝ) :
    w.op (fun z => a z • cxL N) f y = push N (w.op a f y) := by
  rw [op, op, cpOp, cpOp, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [sl]
  change _ • (_ • cxL N).mulVec _ = (cxL N).mulVec (_ • _ • _)
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.smul_mulVec]

def sound := w.op (fun z => (w.weight z : ℂ)) w.msg

end

structure Form (w : ℋ Blank) (a : ℋ (Symbol BIndex IdS))
    (N : ℋ (Matrix BIndex IdS ℝ)) : Prop where
  bd : K.Bd (4*nine) N
  diff : ∀ P : Patch pScope, Cut w P →
    K.Bd (-150*nine) (a P.z - w.weight P.z • cxL N)

structure Input (w : ℋ Blank) (f : ℋ (X 3 → Ten ℂ))
    (M : ℋ (Matrix IdS (Fin 2) ℝ)) : Prop where
  bd : K.Bd (5*nine) M
  diff : Margin w.i (-46*nine) (f - fun x => push M (w.msg x))

namespace Pass
variable (h : Pass w)
include h

theorem form_read : Form w w.read w.B :=
  ⟨h.B_bd.mono (by price), fun _ c => (c.base h).mono (by price)⟩

theorem form_sec : Form w w.sec w.medium :=
  ⟨h.medium_bd.mono (by price), fun _ c => c.secant h⟩

theorem form_dRead : Form w w.dRead w.dB :=
  ⟨h.dB_bd, fun _ c => c.dRead h⟩

theorem input_U : Input w w.U w.col :=
  ⟨h.col_bd.mono (by price), fun _ hy => h.U_cmp hy⟩

theorem input_red : Input w w.red w.dCol :=
  ⟨h.dCol_bd, fun _ hy => h.red_cmp hy⟩

variable {a : ℋ (Symbol BIndex IdS)} {N : ℋ (Matrix BIndex IdS ℝ)}

theorem form_bd (ha : Form w a N) (P : Patch pScope) (c : Cut w P) :
    K.Bd (5*nine) (a P.z) := by
  have hb := (ha.diff P c).add_max ((c.cost h).smul (cxL_bd ha.bd))
  simp only [sub_add_cancel] at hb
  exact hb.mono (by price)

/-- Synthesizing one term `Op(a) f`: if `a` agrees on modes with
`weight` times constant matrix `N`, and `f` agrees with `M` applied
to `msg`, get the matrix product applied to `sound = Op(weight) msg`. -/
theorem synth {f : ℋ (X 3 → Ten ℂ)} {M : ℋ (Matrix IdS (Fin 2) ℝ)}
    (ha : Form w a N) (hf : Input w f M) (hy : Ev (y ∈ w.ship.parcel.box)) :
    K.Bd (-40*nine) (w.op a f y - push (N * M) (w.sound y)) := by
  let s : ℋ (Symbol BIndex IdS) := fun z => (w.weight z : ℂ) • cxL N
  have hd (P : Patch pScope) (c : Cut w P) : K.Bd (-150*nine) ((a-s) P.z) := by
    simp only [s, Pi.sub_apply, Complex.coe_smul]
    exact ha.diff P c
  have he := h.act (h.form_bd ha) hf.diff y hy
  have hb := h.act hd (f := fun x => push M (w.msg x))
    (fun _ hx => push_bd hf.bd (h.marked.msg_bd hx)) y hy
  simp only [s, op_sub_left, op_sub_right, Pi.sub_apply, op_push, push_through] at he hb
  simp only [push_mul]
  exact via he hb (by price)

end Pass

/-! ## Product rule for medium change and advection -/

section
omit [Ladder] [Tools]
variable [Cur] (w : Blank)

abbrev nominal := home w.i

def moved :=
  berth w.t (record w.ship (tiny • w.l) (baseBeam w.i + tiny • w.du))

/-- Cross term; has extra smallness. -/
def residual := tiny • w.op w.sec w.V

/-- Difference quotient, expanded (identity in `moved_eq`). -/
def delta := w.op w.sec w.U + w.op w.read w.V + w.residual

/-- Add back advection. -/
def change := w.delta + w.op w.adv w.nominal

theorem berth_eq (σ : ℝ) (u : CLight) :
    berth w.t (record w.ship (σ • w.l) u) = w.op (w.readAt σ) (w.page u) := by
  have e : w.page u = w.factor • (fun y => recast w.ship u (X.cons w.t y)) := rfl
  rw [readAt, e, op_smul_left, op_smul_right, smul_smul, factor,
    ← Real.rpow_add (w.ship.d_pos w.t)]
  funext y
  rw [berth, record, note, tint, X.cons_zero, power, cp_early]
  rw [show 1/2 + -Source.m rates = -(Source.m rates - 0.5) by ring]
  rfl

theorem nominal_eq : w.nominal = w.op w.read w.U := by
  rw [nominal, home_eq, ← zero_smul ℝ w.l]
  exact w.berth_eq 0 _

theorem page_var :
    w.page (baseBeam w.i + tiny • w.du) = w.U + tiny • w.V := by
  funext y
  simp only [U, V, Pi.add_apply, Pi.smul_apply, page_eq, Face.coord,
    smul_add, map_add]
  rw [smul_comm _ tiny, map_smul _ tiny]

theorem moved_eq : w.moved - w.nominal = tiny • w.delta := by
  have ht : tiny ≠ 0 := (Real.rpow_pos_of_pos K.pos _).ne'
  have e : w.readAt tiny = w.read + tiny • w.sec := by
    rw [sec, smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]
  rw [moved, berth_eq, nominal_eq, page_var, e]
  simp only [op_add_left, op_add_right, op_smul_left, op_smul_right, delta, residual, smul_add]
  abel

variable {A B C : Type}

theorem sl_prod [Join A B C] [AddCommMonoid C] [SMul ℂ C]
    (a : Z4 → A) (b : Z4 → B) :
    cpPlan.prod 1 (w.sl a) (w.sl b) = w.sl (cpPlan.prod 1 a b) := by
  funext z
  simp only [Plan.prod, sl]
  have e (v : X 3) : X.cons w.t (z.1 + Dim.lift v) =
      X.cons w.t z.1 + Dim.lift (n := 4) v := by
    simpa only [add_zero] using! X.cons_add w.t 0 z.1 v
  simp only [e]

end

namespace Pass
variable (h : Pass w) (hy : Ev (y ∈ w.ship.parcel.box))
include h hy

theorem residual_bd :
    K.Bd (-100*nine) (w.residual y) :=
  ((K.pow_mag (-b)).bd.smul (h.act (h.form_bd h.form_sec) h.V_bd y hy)).mono (by price)

theorem delta_bd : K.Bd (100*p) (w.delta y) :=
  (((h.act (h.form_bd h.form_sec) h.U_bd y hy).add_max
    (h.act (h.form_bd h.form_read) h.V_bd y hy)).add_max (h.residual_bd hy)).mono (by price)

/-- The effective product rule with `dRead`, by cp composition applied
to `U`. Thus even with fast phase motion present we only need to
approximate `read` acting on *slow-size* data (`U`, `red`). -/
theorem product_rule :
    K.Bd (-100*nine) (w.change y - (w.op w.dRead w.U y + w.op w.read w.red y)) := by
  have ha : SliceOK _ _ (w.sl w.adv) _ := h.adv_ok.slice h.sail.air h.sail.shape
  have hb : SliceOK _ _ (w.sl w.read) _ := h.read_ok.slice h.sail.air h.sail.shape
  have hr := h.packed_U.cp_assoc h.sail.shape h.sail.air ha.sym hb hy (fun u v s =>
    Matrix.smul_mulVec u v s)
  have hl := h.packed_U.cp_assoc h.sail.shape h.sail.air hb.sym ha hy (fun u v s =>
    (Matrix.smul_mulVec v u s).trans (Matrix.mulVec_smul u v s).symm)
  simp only [sl_prod] at hr hl
  have hm := (K.pow_mag nine).bd.modt
  refine (((hr.negl hm _).sub (hl.negl hm _)).add (h.residual_bd hy)).congr (.all ?_)
  intro
  simp only [change, nominal_eq, delta, dRead, comm, red, op_add_left, op_add_right,
    op_sub_left, Pi.add_apply, Pi.sub_apply]
  unfold op
  abel

theorem nominal_panel :
    K.Bd (-40*nine) (w.nominal y - push w.panel (w.sound y)) := by
  simp only [nominal_eq]
  exact h.synth h.form_read h.input_U hy

/-- Combine the product rule with `synth`. -/
theorem change_panel :
    K.Bd (-40*nine) (w.change y - push w.dPanel (w.sound y)) := by
  have hd := (h.synth h.form_dRead h.input_U hy).add (h.synth h.form_read h.input_red hy)
  simp only [← add_sub_add_comm] at hd
  simp only [dPanel, map_add, add_apply]
  exact via (h.product_rule hy) hd (by price)

end Pass

/-! ## Constraint and physical rows -/

section
omit [Epoch] [Ladder] [Tools]
variable {ι : Type} [Fintype ι] (s : ι → BIndex)

def row : Bundle →L[ℂ] (ι → ℂ) :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun v => v ∘ s, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem row_push (M : Matrix BIndex (Fin 2) ℝ) (v : Fin 2 → ℂ) :
    row s (push M v) = push (M.submatrix s id) v := rfl

theorem row_bd {v v' : ℋ Bundle} {a : ℝ} (hv : K.Bd a (v-v')) :
    K.Bd a (row s v - row s v') :=
  .pi fun i => hv.coord (s i)

end

theorem row_change [Cur] (w : Blank) {ι : Type} [Fintype ι]
    (s : ι → BIndex) (y : X 3) :
    row s (w.change y) =
      row s (w.delta y) + w.op w.adv (fun x => row s (w.nominal x)) y := by
  rw [op_map, ← map_add]
  rfl

def msg0 [Cur] (w : Blank) (y : X 3) := row BIndex.y (w.nominal y)

def frm [Cur] (w : Blank) (z : Z4) := frame w.F (spatial z)

namespace Pass
variable (h : Pass w)
include h

theorem pack_msg : Packed w.ship.parcel w.msg0 (K.val ^ (2*nine)) := by
  have hm := h.packed.clm (.const (row BIndex.y))
  simp only [one_mul] at hm
  exact hm

variable (hy : Ev (y ∈ w.ship.parcel.box))
include hy

theorem test_row : K.Bd (-40*nine) (row BIndex.c (w.delta y)) := by
  have ha (P : Patch pScope) (c : Cut w P) : K.Bd (1.1*p) (w.adv P.z) :=
    .of_dom (h.adv_sym c.toLens _ P.box_self).val
  have he := h.act ha (f := fun x => row BIndex.c (w.nominal x)) h.constraint y hy
  refine ((row_bd BIndex.c (h.change_panel hy)).sub (he.mono (by price))).congr ?_
  evt [h.panels] with e
  rw [row_change, row_push, e.2.1, map_zero, zero_apply, sub_zero, add_sub_cancel_right]

theorem confirm :
    K.Bd (-40*nine) (w.op (fun _ => (1 : ℂ)) w.msg0 y - w.sound y) := by
  have he := (h.pack_msg.cp_id h.sail.shape w.t hy).negl (K.pow_mag _).bd.modt (-40*nine)
  refine via he ((row_bd BIndex.y (h.nominal_panel hy)).congr ?_) (by price)
  evt [h.panels] with e
  rw [row_push, e.1, push_one]; rfl

theorem change_row :
    K.Bd (-35*nine) (row BIndex.y (w.delta y) + w.op w.adv w.msg0 y -
      push w.pol (w.op (fun _ => (1 : ℂ)) w.msg0 y)) := by
  have he := row_bd BIndex.y (h.change_panel hy)
  refine ((he.sub_max (push_bd h.pol_bd (h.confirm hy))).mono (by price)).congr ?_
  evt [h.panels] with e
  rw [row_change, row_push, e.2.2, map_sub, sub_sub_sub_cancel_right]
  rfl

theorem phy_row :
    K.Bd (-35*nine) (row BIndex.y (w.delta y) - w.op w.frm w.msg0 y) := by
  let u : ℋ (Z4 → Matrix (Fin 2) (Fin 2) ℂ) := fun _ => (1 : ℂ) • cxL w.pol
  let v : ℋ (Z4 → Matrix (Fin 2) (Fin 2) ℂ) := fun z => w.adv z • cxL 1
  have ha (P : Patch pScope) (c : Cut w P) :
      K.Bd (-200*nine) ((u - v - w.frm) P.z) := by
    simp only [u, v, Pi.sub_apply, cxL_apply, cx_one, one_smul]
    exact c.frame_mode h
  have hm : Margin w.i (2*nine) w.msg0 := fun _ hx => .of_dom (h.pack_msg.val hx)
  refine ((h.change_row hy).add ((h.act ha hm y hy).mono (by price))).congr (.all ?_)
  intro
  simp only [u, v, op_sub_left, Pi.sub_apply, op_push, push_one]
  abel

end Pass

theorem op_frm [Cur] (w : Blank) :
    w.op w.frm w.msg0 = cpOp w.ship w.t (frame w.F) (phy (home w.i)) := by
  have e : w.sl w.frm = frame w.F := by
    funext z
    simp only [sl, frm, spatial, X.tail_cons]
  rw [op, e]; rfl

/-- The two matching statements together with the cruder bound on all rows. -/
theorem finish (h : Pass w) :
    Margin w.i (-b + 100*p) (w.moved - w.nominal) ∧
    Margin w.i (-b - 20*nine) (test (w.moved - w.nominal)) ∧
    Margin w.i (-b - 20*nine)
      (phy (w.moved - w.nominal) - tiny • cpOp w.ship w.t (frame w.F) (phy (home w.i))) := by
  have ht : K.Bd (-b) tiny := (K.pow_mag _).bd
  simp only [moved_eq, ← op_frm]
  refine ⟨fun y hy => ht.smul (h.delta_bd hy),
    fun y hy => (ht.smul (h.test_row hy)).mono (by price), fun y hy => ?_⟩
  have he := ht.smul (h.phy_row hy)
  simp only [smul_sub] at he
  exact he.mono (by price)

end Blank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight
