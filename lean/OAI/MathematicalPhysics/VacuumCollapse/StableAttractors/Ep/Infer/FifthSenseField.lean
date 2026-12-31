module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer.FifthSenseRigidity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer.FifthSenseSplitting
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSenseDisc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhoto
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFaceKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobEndSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Trio.ScreenTrioAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds

/-!
# Geometry in the emission prism

Short ray geometry from Photo. Availability of tests of the required
type around a reference wave covector at any point of the test prism.
Transport and split identities; estimates for the trial discrepancy.
Also the closing step: pointwise estimates of the canonical variation
and of the beam readings suffice for SZ (`Quick.sz`).

Used in `Detection`, `Infer`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer

set_option autoImplicit false

open scoped Dominance Est Price VDom
open scoped Accelerate FastAdditive
open Fifth
open Ray ER Poly
open scoped EstAuto

variable [Epoch]

/-- Geometry, printing and face optics inputs. -/
class Kit : Prop extends Photo, PrintKit, SightKit, FaceKit

/-- Derivative cap. -/
@[expose, price_unfold] def cap := 0.8 * l

/-! ## Metric fields -/

/-- Nominal metric on this patch in print units. -/
@[expose] def g [Cur] := print0 false
/-- Same in physical units (`printScale` times `g`). -/
@[expose] def G [Cur] := phys0 false

/-- Pairing on covectors in print units. -/
@[expose] def m [Cur] (x : X 4) := (g x).inv

/-- Beam covector. -/
@[expose] def A [Cur] (x : X 4) (i : Fin 3) : X 4 :=
  (sight (.early i)).cov x

variable {x : ℋ (X 4)}
variable {ξ : ℋ (X 3)}

private lemma lo_dir (hξ : TestDir ξ) : K.Lo 0 ξ := by
  vdom [hξ.mag]

private lemma cov_sym {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {M : ℋ (E → Mat 4)} {p : ℋ (E → X 3)} {y : ℋ E}
    (h : K.g.Adm (M y)) (hm : K.Sym cap 0 M y) (hp : K.Sym cap 0 p y)
    (hl : K.Lo 0 (p y)) :
    K.Sym cap 0 (fun y => cov (M y) 0 (p y)) y := by
  simp only [Scale.Sym, Real.rpow_zero] at *
  have hr : K.g.Dom (1 : ℋ ℝ) ‖p y‖ := by dominance only [hl]
  exact (hm.twin.cov h h hp.twin hr hr).left

section

variable {M : ℋ (X 4 → Mat 4)}

lemma metric (h : ClearPixel M x) : Ev (Mat.IsMetric (M x)) := by
  evt [h.temporal] with ht
  exact ht.metricAt.isMetric

private lemma adm (h : ClearPixel M x) : K.g.Adm (M x) :=
  ⟨by evt [h.temporal] with ht; exact ht.temporal, by dominance only [h.size]⟩

variable [Ladder]

lemma at_cap (h : ClearPixel M x) : K.Sym cap 0 M x :=
  h.cap.kcost (by price only)

lemma inv_sym (h : ClearPixel M x) : K.Sym cap 0 (fun y => (M y).inv) x := by
  have p := at_cap h
  simp only [Scale.Sym, Real.rpow_zero] at *
  exact p.mat_inv ((metric h).mono fun hg => hg.det) (adm h).inv

end

variable [Kit]

lemma world (hx : Prism x) : Canon.World x :=
  hx.bd.mono (by price only [show 0 < l from Epoch.tiny_pos _])

lemma pixel (hx : Prism x) : ClearPixel g x := (Photo.world false _ (world hx)).1
lemma physical (hx : Prism x) : ClearPixel G x := (Photo.world false _ (world hx)).2.1

lemma site (hx : Prism x) (i : Fin 3) : SightPoint (.early i) x :=
  SightKit.point (Ev.all (early_mem_fibres _)) (world hx)

lemma vel_margin (hx : Prism x) (hξ : TestDir ξ) :
    K.Lo 0 ((m x).mv (cov (g x) 0 ξ) 0) ∧ Ev (0 < (m x).mv (cov (g x) 0 ξ) 0) := by
  constructor
  · change K.Lo 0 (vel (g x) 0 ξ 0)
    dominance only [lo_dir hξ, (adm (pixel hx)).lo_vel ξ]
  · evt [(pixel hx).temporal, (lo_dir hξ).ne_zero] with ht hn
    exact vel_pos ht.temporal ((radicand_zero_pos ht.temporal).mpr hn)

variable [Ladder]

lemma g_sym (hx : Prism x) : K.Sym cap 0 g x := at_cap (pixel hx)
lemma m_sym (hx : Prism x) : K.Sym cap 0 m x := inv_sym (pixel hx)

lemma scale_sym (hx : Prism x) : K.Sym cap 0 printScale x := by
  simpa only [nom_s] using
    ((PrintKit.clean_nom false).regular.s _ (world hx)).kcost
      (show z ≤ cap by price only)

lemma scale_mag (hx : Prism x) : K.Mag 0 (printScale x) := by
  refine ⟨(scale_sym hx).kval, ?_⟩
  simpa only [nom_s] using (PrintKit.clean_nom false).regular.units _ (world hx)

lemma A_sym (hx : Prism x) (i : Fin 3) : K.Sym cap 0 (fun y => A y i) x :=
  (site hx i).cov_sym.kcost (by price only)

lemma cov_bd (hx : Prism x) (hξ : TestDir ξ) : K.Bd 0 (cov (g x) 0 ξ) :=
  (cov_sym (adm (pixel hx)) (g_sym hx) (.kconst hξ.bd) (lo_dir hξ)).kval

/-- All algebraic hypotheses at the event. -/
lemma frame (hx : Prism x) (hξ : TestDir ξ) :
    Frame (m x) (cov (g x) 0 ξ) (A x) where
  bd := (m_sym hx).kval
  symm := by
    evt [metric (pixel hx)] with h
    exact h.symm.inv
  center := by
    refine ⟨cov_bd hx hξ, ?_⟩
    evt [(pixel hx).temporal] with ht
    simpa [m] using inv_bil_cov ht.temporal (radicand_nonneg ht.temporal le_rfl ξ)
  beam i := ⟨(A_sym hx i).kval, (site hx i).null⟩
  gap i := SightKit.outLo (Ev.all (early_mem_fibres i)) (world hx) hξ
  cross {i k} hne := SightKit.cross (Ev.all (early_mem_fibres i)) (Ev.all (early_mem_fibres k))
    (Ev.all rfl) (by evt []; simpa) (world hx)

/-- Reference ray (direction `test 0`). -/
@[expose] def pole [Cur] (x : X 4) := cov (g x) 0 (test 0).2

lemma mainFrame (hx : Prism x) : Frame (m x) (pole x) (A x) :=
  frame hx (test_box .zero).dir

private lemma near_pole (hx : Prism x) {p : ℋ (X 4)} (hp : Patch (m x) (pole x) p) :
    TestDir (X.tail p) ∧ Ev (cov (g x) 0 (X.tail p) = p) := by
  have hd (i : Fin 3) : K.Bd (-2*j) (X.tail p i - (test 0).2 i) := by
    refine (hp.dist.coord i.succ).congr ?_
    evt []; simp [pole, cov, X.tail]
  have he := hd 0
  simp only [test_zero] at he
  constructor
  · refine ⟨by vdom [he], by vdom [he], fun i => ?_⟩
    have h := hd i.succ
    simp only [test_angle, Pi.zero_apply, mul_zero, sub_zero] at h
    exact h.mono (by price only [(PrismWindow.p i).2])
  · obtain ⟨hm, hm'⟩ := vel_margin hx (test_box .zero).dir
    change K.Lo 0 ((m x).mv (pole x) 0) at hm
    change Ev (0 < (m x).mv (pole x) 0) at hm'
    have h := ((m_sym hx).kval.mv hp.dist).coord 0
    simp only [Mat.mv_sub, Pi.sub_apply] at h
    have hr : Ev (0 ≤ (m x).mv p 0) := by vdom [hm, hm', h]
    evt [(pixel hx).temporal, hp.null, hr] with ht hn hr
    exact cov_tail ht.temporal ((neg_zero (G := ℝ)).symm ▸ hn) hr

/-! ## Short rays -/

/-- Arguments for trial ray functions. -/
abbrev Input := ℝ × Phase 3

@[expose] def run [Cur] (w : Input) : Phase 3 :=
  flow g 0 0 w.1 w.2

/-- Trial covector raised in print units. -/
@[expose] def tangent [Cur] (w : Input) : X 4 :=
  (m (trialX w)).mv (trialP w)

/-- Ray parameters: observation time in the prism span; phase data at zero. -/
structure Window (w : ℋ Input) : Prop where
  time : K.Bd (-l) w.1
  box : TestBox w.2

namespace Window
variable {w : ℋ Input} (h : Window w)
include h

section
omit [Ladder]

lemma step : ClearStep g 0 w.1 w.2 :=
  (Photo.short false _ _ _ .zero h.time h.box).1
lemma box' : TestBox (run w) := h.step.stays
lemma loc : Prism (trialX w) := h.box'.event h.time
lemma lo : K.Lo 0 (tangent w 0) := (vel_margin h.loc h.box'.dir).1

omit [Kit] in
private lemma interval {t : ℋ ℝ} (ht : Ev (t ∈ Set.uIcc 0 w.1)) : Window (t, w.2) := by
  simp only [Set.mem_uIcc] at ht
  exact ⟨by vdom [ht, h.time], h.box⟩

end

lemma frame : Frame (m (trialX w)) (trialP w) (A (trialX w)) :=
  Infer.frame h.loc h.box'.dir

attribute [local est] Gauge.Sym.mv

private lemma run_drift :
    K.Wander cap (-cap) run w := by
  have hr := h.step.drift
  let f : Input → ℝ × ℝ × Phase 3 := fun v => (0, v)
  have hf : K.Wander z (-z) f w :=
    (Gauge.Drift.const 0).prodMk (Gauge.Drift.kid w)
  exact (hf.kthenD hr).kpay (by price only) (by price only)

lemma drift : K.Wander cap (-cap) trialX w :=
  ((Gauge.Drift.kid w).fst.prodMk h.run_drift.fst).clm
    (X.consEquiv _).toContinuousLinearEquiv.toContinuousLinearMap

lemma p : K.Sym cap 0 trialP w :=
  cov_sym (adm (pixel h.loc)) (h.drift.kthen (g_sym h.loc))
    ((h.run_drift.snd.kmono (by price only)).ksym h.box'.dir.bd) (lo_dir h.box'.dir)

lemma vel : K.Sym cap 0 tangent w := by
  have hm := h.drift.kthen (m_sym h.loc)
  have hp := h.p
  unfold tangent
  est

end Window

/-- Shoot any nearby null covector from the test box, adjusting frequency. -/
lemma shoot (hx : Prism x) {p : ℋ (X 4)} (hp : Patch (m x) (pole x) p) :
    ∃ (a : ℋ (X 5)) (r : ℋ ℝ), K.Bd 0 a ∧ K.Mag 0 r ∧
      Ev (trialX (x 0, test a) = x) ∧ Ev (r • trialP (x 0, test a) = p) := by
  let w : ℋ (Phase 3) := (X.tail x, X.tail p)
  obtain ⟨hdir, hcov⟩ := near_pole hx hp
  have hw : TestBox w := ⟨hx.pos, hdir⟩
  -- Flow back to time zero and normalize the spatial covector.
  have hb : ClearStep g (x 0) 0 w := (Photo.short false _ _ _ hx.time .zero hw).1
  let Z : ℋ (Phase 3) := flow g 0 (x 0) 0 w
  have hz : TestBox Z := hb.stays
  let r : ℋ ℝ := -(Z.2 0)
  let a : ℋ (X 5) := testInv Z
  have ha : K.Bd 0 a := hz.bd_testInv
  refine ⟨a, r, ha, hz.dir.mag.neg, Ev.and_iff.mp ?_⟩
  have hf : Window (x 0, test a) := ⟨hx.time, test_box ha⟩
  -- Homogeneity of null flow then gives the exact spacetime result.
  evt [hf.step.flows, hb.flows, hz.dir.neg, hcov] with hf hb hn hc
  have hr : 0 < r := neg_pos.mpr hn
  have h := hf.flow_dil hr
  have hZ : dil r (test a) = Z := test_testInv _ hn.ne
  dsimp only at h
  rw [hZ, show flow g 0 0 (x 0) Z = w from hb.flow_symm] at h
  let u := run (x 0, test a)
  have h₁ : u.1 = X.tail x := congrArg Prod.fst h.symm
  have h₂ : r • u.2 = X.tail p := congrArg Prod.snd h.symm
  have hx' : trialX (x 0, test a) = x := by
    change X.cons (x 0) u.1 = _
    rw [h₁, X.cons_tail]
  refine ⟨hx', ?_⟩
  change r • cov (g (trialX (x 0, test a))) 0 u.2 = _
  rw [hx', ← cov_dil _ _ hr.le, mul_zero, h₂, hc]

/-! ## Trial splits -/

@[expose] def trio [Cur] (i : Fin 3) (w : Input) :=
  trialTrio (.early i) (trialX w) (trialP w)

omit [Epoch] [Kit] [Ladder] in
lemma adj (i : Fin 3) : i ≠ i+1 := by revert i; decide

namespace Window
variable {w : ℋ Input} (h : Window w) (i : Fin 3)
include h

lemma trio_sym : K.Sym cap 0 (trio i) w := by
  change K.Sym _ _ (fun v =>
    (g (trialX v), A (trialX v) i, A (trialX v) (i+1), trialP v)) w
  exact (h.drift.kthen (g_sym h.loc)).prodMk
    ((h.drift.kthen (A_sym h.loc i)).prodMk
      ((h.drift.kthen (A_sym h.loc (i+1))).prodMk h.p))

lemma regular : Trio.Regular K (trio i w) := by
  have f := h.frame
  have ht := (adm (pixel h.loc)).temporal
  change Trio.Regular K (g (trialX w), A (trialX w) i, A (trialX w) (i+1), trialP w)
  refine {
    bd := (h.trio_sym i).kval
    det := Scale.Bd.det_lo (m_sym h.loc).kval (ht.mono fun t => t.lorentz.det)
    AB := f.cross (adj i)
    Ak := f.gap i
    Bk := f.gap (i+1)
    good := ?_
  }
  evt [ht, (f.beam i).orth, (f.beam (i+1)).orth, f.center.orth, (f.cross (adj i)).ne_zero,
    (f.gap i).ne_zero, (f.gap (i+1)).ne_zero] with ht hi hj hk h₁ h₂ h₃
  exact ⟨ht.lorentz, hi, hj, hk, h₁, h₂, h₃⟩

lemma part {xy : ℋ (X 2)} (hxy : K.Bd 0 xy) (b : Bool) :
    K.Sym cap 0 (fun v => (trio i v).part xy b) w :=
  (h.regular i).sym_part (h.trio_sym i) (.kconst hxy) b

/-- Realize any tame split when the frequency factor is a unit. -/
lemma invert {r : ℋ ℝ} (hr : K.Mag 0 r) {s t : ℋ (X 4)}
    (hs : Split (m (trialX w)) (A (trialX w)) (r • trialP w) i (i+1) s t) :
    ∃ xy : ℋ (X 2), K.Bd 0 xy ∧
      Ev (r • (trio i w).part xy false = s ∧ r • (trio i w).part xy true = t) := by
  have hi : K.Bd 0 r⁻¹ := by dominance only [hr]
  have hu := hs.fst.smul hi
  have hv := hs.snd.smul hi
  refine ⟨_, (h.regular i).bd_read hu.bd, ?_⟩
  evt [(h.regular i).good, hr.2.ne_zero, hu.orth, hv.orth, hs.sum] with hg hr hu hv he
  have e : r⁻¹ • s + r⁻¹ • t = trialP w := by rw [← smul_add, he, inv_smul_smul₀ hr]
  obtain ⟨hs, ht⟩ := hg.part_read hu hv e
  simp only [hs, ht, smul_inv_smul₀ hr, and_self]

end Window

/-! ## Exact transport identities -/

section Transport
omit [Ladder] [Kit]

variable {V : X 4 → X 4} {t : ℝ}
variable [Cur] {Z : Phase 3}

private lemma null_print (h : Flows g 0 0 t Z) :
    Coord.NullAt g (fun s => trialX (s, Z)) (fun s => trialP (s, Z))
      (tangent (t, Z) 0)⁻¹ Set.univ t := by
  have hn := (h.along (I := Set.univ)).nullAt
  simp only [one_mul, id_eq, h.good.tick_eq] at hn
  exact hn

private lemma transport_phys (h : Flows g 0 0 t Z) (hg : MetricAt 1 g (trialX (t, Z)))
    (hv : DifferentiableAt ℝ V (trialX (t, Z))) :
    let x := trialX (t, Z)
    let v := tangent (t, Z)
    HasDerivAt (fun s => trialP (s, Z) ⬝ᵥ V (trialX (s, Z)))
      ((lie V G x).bil v v / (2*printScale x*v 0)) t := by
  intro x v
  have hs : CAt 1 printScale x := by unfold printScale; est
  have hn : printScale x ≠ 0 := (Real.exp_pos _).ne'
  have hp : Coord.NullAt G (fun s => trialX (s, Z)) (fun s => trialP (s, Z))
      (printScale x * (v 0)⁻¹) Set.univ t :=
    (Coord.nullAt_conf hg hs hn).mpr (null_print h)
  have hG : MetricAt 1 G x := hg.conformal hs hn
  apply (hasDerivWithinAt_univ.mp (hp.toHamAt.pair hG hv)).congr_deriv
  have hw : (G x).inv.mv (trialP (t, Z)) = (printScale x)⁻¹ • v := by
    rw [show G x = printScale x • g x from rfl, Mat.inv_smul, Mat.smul_mv]
    rfl
  rw [hw, Mat.bil_smul_left, Mat.bil_smul_right]
  simp only [smul_eq_mul]
  field_simp
  rfl

end Transport

variable {w : ℋ Input}

omit [Ladder] in
/-- Pair transport using the physical Lie derivative. -/
lemma Window.pair (h : Window w) {V : ℋ (X 4 → X 4)}
    (hv : Ev (DifferentiableAt ℝ V (trialX w))) :
    Ev (HasDerivAt (fun s => trialP (s, w.2) ⬝ᵥ V (trialX (s, w.2)))
      ((lie V G (trialX w)).bil (tangent w) (tangent w) /
        (2*printScale (trialX w)*tangent w 0)) w.1) := by
  evt [h.step.flows, (pixel h.loc).temporal, hv] with hf ht hv
  exact transport_phys hf (ht.metricAt.lower (by decide)) hv

omit [Ladder] in
lemma Window.scalar (h : Window w) {f : ℋ (X 4 → ℝ)}
    (hf : Ev (DifferentiableAt ℝ f (trialX w))) :
    Ev (HasDerivAt (fun s => f (trialX (s, w.2)))
      (((fun i => pd i f (trialX w)) ⬝ᵥ tangent w) / tangent w 0) w.1) := by
  evt [h.step.flows, hf] with h hf
  have hd : HasDerivAt (fun s => trialX (s, w.2)) ((tangent w 0)⁻¹ • tangent w) w.1 :=
    hasDerivWithinAt_univ.mp (null_print h).deriv
  have hu := hf.hasFDerivAt.comp_hasDerivAt w.1 hd
  rw [map_smul, fderiv_eq_sum] at hu
  simpa [div_eq_inv_mul, dotProduct, mul_comm, Function.comp_def] using hu

/-! ## Trial phase and other smoothness -/

/-- The variation is clean (equations and constraints almost hold to first order). -/
structure Low (i : ℋ ℤ) (L : ℋ LF) : Prop where
  dir : PrintDir L
  clean : Canon.Clean (nom false) (dPrint false i L) (printFix i L)

/-- Frequency response in Q units. -/
@[expose] def response [Cur] (i : ℤ) (L : LF) (a : Fin 3) (x : X 4) (ξ : X 3) : ℂ :=
  (printObs i L (.early a)).p (printBias i L) x (K.val ^ q • ξ)

namespace Low
variable {i : ℋ ℤ} {L : ℋ LF} (h : Low i L)
include h

/-! ### Phase smoothness -/

lemma metric (hx : Prism x) : K.Sym cap 0.001 (dCanon i L) x :=
  (PrintKit.metric_sym i h.dir (world hx)).kcost (by price only)

lemma tensor_sym (hx : Prism x) : K.Sym cap 0.001 (tensor (dCanon i L)) x :=
  Gauge.Sym.pi fun _ => Gauge.Sym.pi fun _ => (h.metric hx).apply _

attribute [local est] Gauge.Sym.bil

lemma rate (hw : Window w) : K.Sym cap 2 (phiRate i L) w := by
  have hp := hw.drift.kthen (h.tensor_sym hw.loc)
  have hv := hw.vel
  have hl := hw.lo
  change K.Sym _ _ (fun w =>
    K.val ^ q * (tensor (dCanon i L) (trialX w)).bil (tangent w) (tangent w) /
      (2 * tangent w 0)) w
  est
  vdom [hl]

/-- Symbol bound for the eikonal variation. -/
lemma phase (hw : Window w) : K.Sym cap 2 (rayPhi i L) w := by
  -- Instantiate separately before matching to `rayPhi` (avoid a costly defeq search).
  let f : ℋ (Input × ℝ → ℝ) := fun p => phiRate i L (p.2, p.1.2)
  have hs := Gauge.sym_integral_end (w := K.val ^ (2 : ℝ)) (f := f) (a := 0)
    (Gauge.Drift.kid (K := K) (d := cap) w).fst
    (by dominance only) (by dominance only) (by vdom [hw.time])
  refine hs ?_
  intro t ht
  have hd := Gauge.Drift.kid (K := K) (d := cap) (w, t)
  exact (hd.snd.prodMk hd.fst.snd).kthen (h.rate (hw.interval ht))

lemma phase_d (hw : Window w) :
    Ev (HasDerivAt (fun t => rayPhi i L (t, w.2)) (phiRate i L w) w.1) := by
  let f : ℋ (ℝ → ℝ) := fun t => phiRate i L (t, w.2)
  have hu : Ev (∀ t ∈ Set.uIcc 0 w.1, CAt 1 f t) := by
    refine Ev.forall_imp.mpr fun t he => ?_
    have hp := ((Gauge.Drift.kid (d := cap) t).prodMk (.const w.2)).kthen
      (h.rate (hw.interval he))
    exact hp.uc 1 le_top
  exact hu.mono fun h => integral_hasDerivAt h

/-! ### Beam readings -/

variable (a : Fin 3)

section
omit [Ladder]

lemma obs : Canon.Obs.Ok (printObs i L (.early a)) (sight (.early a)) :=
  FaceKit.obs i h.dir (Ev.all rfl)

lemma label (hx : Prism x) :
    K.Sym cap 0.1 (printObs i L (.early a)).δY x :=
  (h.obs a).δY_reg _ (world hx)

lemma response_poly : Ev (∀ x, Map d0 (response i L a x)) := by
  evt [(h.obs a).poly] with hp
  intro x
  unfold response
  simpa using (hp (printBias i L) x).comp (Map.id.const_smul (K.val ^ q))

lemma zero : Ev (reading i L (.early 0) 0 0 = 0) := by
  evt [(h.obs 0).constant] with hc
  simp [reading, hc, printBias]

end

lemma response_sym (hx : Prism x) (hξ : K.Bd 0 ξ) :
    K.Sym cap 1.1 (fun y => response i L a y ξ) x :=
  (h.obs a).p_reg _ (world hx) _ (FaceKit.bias i h.dir) _ (by est)

lemma read_poly : Ev (∀ x, Map d0 (reading i L (.early a) x)) := by
  evt [h.response_poly a] with hp
  intro x
  let M := labelRows (.early a) x
  let v := (printObs i L (.early a)).δY x
  have hm : Map 1 M.mv := Map.id.linear (Mat.clmEquiv M).toLinearMap
  have hp' : Map d0 (fun s => response i L a x (M.mv s)) := by
    simpa using (hp x).comp hm
  refine hp'.add (g := fun s => Complex.I * Complex.ofReal (K.val ^ q • M.mv s ⬝ᵥ v)) ?_
  have hn : (1 : ℝ) ≤ d0 := by price only
  have hq : Map 1 (fun s => (K.val ^ q • M.mv s) ⬝ᵥ v) :=
    (hm.const_smul _).linear ((dotProductBilin ℝ ℝ).flip v)
  exact (hq.mono (by exact_mod_cast hn)).linear (Complex.I • Complex.ofRealCLM.toLinearMap)

variable {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α]
  {Y : ℋ (E → X 4)} {y : ℋ E}

omit [Kit] [Ladder] h in
private lemma weight_sym {n : ℕ} (z : Fin n → ℝ) {η : ℋ (E → X 3)}
    (hη : K.Sym cap 0 η y) (k : Fin 3 → Fin n) :
    K.Sym cap 0 (fun u => gridWeight z (η u) k) y := by
  simp only [Scale.Sym, Real.rpow_zero] at *
  unfold gridWeight weight
  refine (Gauge.Sym.prod (s := fun _ => 1) _ ?_).mono (by simpa using Gauge.Dom.refl)
  intro i _
  refine Gauge.Sym.sum _ (fun j _ => ?_)
  simpa using ((hη.apply i).pow j.val).mul (Gauge.Sym.fixed (dual z j (k i)))

/-- Response with variable frequency: substitute after interpolation
from a fixed tensor grid. -/
private lemma reply {η : ℋ (E → X 3)} (hd : K.Wander cap (-cap) Y y)
    (hx : Prism (Y y)) (hη : K.Sym cap 0 η y) :
    K.Sym cap 1.1 (fun u => response i L a (Y u) (η u)) y := by
  let z := node d0
  have hk : K.Sym cap 1.1 (fun u =>
      gridInterp z (fun k => response i L a (Y u) (z ∘ k)) (η u)) y := by
    unfold gridInterp
    apply Gauge.Sym.sum
    intro k _
    exact ((weight_sym z hη k).ksmul
      (hd.kthen (h.response_sym a hx (by est)))).kmono (by simp)
  apply hk.congr
  evt [h.response_poly a] with hp
  exact Filter.Eventually.of_forall fun _ => (hp _).sep.interp (node_injective d0) _

attribute [local est] Gauge.Sym.mv

lemma read {s : ℋ (E → X 4)} (hd : K.Wander cap (-cap) Y y)
    (hx : Prism (Y y)) (hs : K.Sym cap 0 s y) :
    K.Sym cap 2 (fun u => reading i L (.early a) (Y u) (s u)) y := by
  let η : ℋ (E → X 3) := fun u => (labelRows (.early a) (Y u)).mv (s u)
  have hr := hd.kthen ((site hx a).rows_sym.kcost (by price only))
  have hη : K.Sym cap 0 η y := by unfold η; est
  have hl := hd.kthen (h.label a hx)
  change K.Sym _ _ (fun u => response i L a (Y u) (η u) +
    Complex.I * Complex.ofReal
      ((K.val ^ q • η u) ⬝ᵥ (printObs i L (.early a)).δY (Y u))) y
  refine ((h.reply a hd hx hη).kmono (by price only)).add ?_
  est

/-- Discrepancy smooth in unscaled parameters. -/
lemma disc (hw : Window w) {xy : ℋ (X 2)} (hxy : K.Bd 0 xy)
    {r : ℋ ℝ} (hr : K.Bd 0 r) :
    K.Sym cap 2 (fun w : Input =>
      trialDisc i L w.2 w.1 r (.early a) xy) w := by
  let part : ℋ (Bool → Input → X 4) :=
    fun b w => r • (trio a w).part xy b
  have hp (b : Bool) : K.Sym cap 0 (part b) w :=
    ((Gauge.Sym.kconst hr).ksmul (hw.part a hxy b)).kmono (by simp)
  have hq : K.Sym cap 2 (fun w => Complex.I * Complex.ofReal (r * rayPhi i L w)) w := by
    have hf := h.phase hw
    est
  exact ((h.read a hw.drift hw.loc (hp false)).add
    (h.read (a+1) hw.drift hw.loc (hp true))).sub hq

end Low

/-! ## Closing to SZ

Pointwise metric and reading bounds suffice. Separate the label
and incident polynomial responses by evaluating at the label foot;
interpolate derivatives and powers. -/

structure Quick (e : ℝ) (i : ℋ ℤ) (L : ℋ LF) : Prop where
  metric {x : ℋ (X 4)} (hx : Prism x) :
    K.Bd (e-q) (tensor (dCanon i L) x)
  read (a : Fin 3) {x s : ℋ (X 4)} (hx : Prism x) (hs : On (m x) (A x a) s) :
    K.Bd e (reading i L (.early a) x s)

namespace Quick
variable {e : ℝ} {i : ℋ ℤ} {L : ℋ LF}
  (h : Quick e i L) (lo : Low i L) (a : Fin 3)
include h

private lemma both (hx : Prism x) (hξ : K.Bd 0 ξ) :
    K.Bd e (response i L a x ξ + Complex.I * Complex.ofReal
      ((K.val ^ q • ξ) ⬝ᵥ (printObs i L (.early a)).δY x)) := by
  let J : ℋ (Mat 3 4) := jac (printY (.early a)) x
  have hs := site hx a
  have hon : On (m x) (A x a) (J.tp.mv ξ) := by
    have hj : K.Bd 0 J := hs.jac_sym.kval
    refine ⟨(hj.tp.mv hξ).mono (by simp), ?_⟩
    have halong : Ev (J.mv ((m x).mv (A x a)) = 0) := hs.along
    evt [(mainFrame hx).symm, halong] with hs h
    rw [hs.bil, Mat.bil_eq_dot, dotProduct_comm, Mat.dot_tp_mv, h, dotProduct_zero]
  apply (h.read a hx hon).congr
  evt [hs.rows_left] with hr
  simp only [reading, response, J, ← Mat.mm_mv, hr, Mat.one_mv]

include lo

private lemma reply (hx : Prism x) (hξ : K.Bd 0 ξ) : K.Bd e (response i L a x ξ) := by
  have hfoot := SightKit.prism_foot (Ev.all (early_mem_fibres a)) hx
  apply (h.both a hfoot hξ).congr
  evt [(lo.obs a).foot _ (world hx)] with hf
  simp [response, hf.1, hf.2]

private lemma label (hx : Prism x) :
    K.Bd (e-q) ((printObs i L (.early a)).δY x) := by
  apply Scale.Bd.pi
  intro b
  let v := axis (X 3) b
  have hv : K.Bd 0 v := by est
  have hg := (h.both a hx hv).sub (h.reply lo a hx hv)
  have hu : K.Bd e (K.val ^ q * (printObs i L (.early a)).δY x b) := by
    refine hg.mono_left (Ev.all ?_)
    intro
    simp [v, dotProduct]
  vdom [hu]

omit [Kit] [Ladder] h lo in
private lemma extrapolate_sym {n : ℕ} {b : ℝ} (hb : 0 ≤ b) {t : ℋ ℝ} (ht : K.Bd b t)
    {f : ℋ (X 4 → ℝ → ℂ)}
    (hg : ∀ s : ℝ, K.Sym j e (fun y => f y s) x) (hp : Ev (∀ y, Uni n (f y))) :
    K.Sym j (e+n*b) (fun y => f y t) x := by
  let z := node n
  have hu : K.Sym j (e+n*b) (fun y => ∑ k, weight z t k • f y (z k)) x := by
    refine Gauge.Sym.sum _ (fun k _ => ?_)
    exact ((Gauge.Sym.kconst (weight_bd ht hb z k)).ksmul (hg (z k))).kmono (by price only)
  apply hu.congr
  evt [hp]
  exact Filter.Eventually.of_forall fun y => (hp y).interp (node_injective n) t

/-- All frequencies: first interpolate derivatives at tame frequencies,
then extrapolate along a line in frequency, losing the total degree
(rather than the larger sum of separate degree bounds). -/
private lemma all_freq (hx : Prism x) {r : ℝ} (hr : q ≤ r) (hξ : K.Bd r ξ) :
    K.Sym j (e + d0*(r-q)) (fun y => (printObs i L (.early a)).p (printBias i L) y ξ) x := by
  let v : ℋ (X 3) := K.val ^ (-r) • ξ
  have hv : K.Bd 0 v := by unfold v; vdom [hξ]
  let t : ℋ ℝ := K.val ^ (r-q)
  have ht : K.Bd (r-q) t := (K.pow_mag _).1
  let f : ℋ (X 4 → ℝ → ℂ) := fun y s => response i L a y (s • v)
  have hg (s : ℝ) : K.Sym j e (fun y => f y s) x := by
    have hs : K.Bd 0 (s • v) := by est
    exact sharpen (fun _ hy => (lo.response_sym a hy hs).kcost (by price only))
      (fun _ hy => h.reply lo a hy hs) hx
  have hp : Ev (∀ y, Uni d0 (f y)) := by
    evt [lo.response_poly a] with hp
    intro y
    unfold f
    simpa using (hp y).line 0 v
  apply (extrapolate_sym (sub_nonneg.mpr hr) ht (f := f) hg hp).congr
  evt []
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [f, response, t, v, smul_smul, ← Real.rpow_add K.pos]
  rw [show q + (r-q + -r) = 0 by ring, Real.rpow_zero, one_smul]

omit [Epoch] [Kit] [Ladder] h lo in
private lemma early {f : ℋ Fibre} (hf : Ev (f ∈ fibres ∧ f.sender = false)) :
    ∃ i, Ev (f = .early i) := by
  refine Ev.exists_finite.mp ?_
  evt [hf]
  cases h : f with
  | early i => exact ⟨i, rfl⟩
  | late => simp [h, Fibre.sender] at hf

lemma sz : SZ e i L where
  metric hx := by
    refine sharpen (fun _ hy => (lo.metric hy).kcost (by price only)) ?_ hx
    intro y hy
    apply Scale.Bd.pi
    intro k
    induction k using Sym2.inductionOn with
    | _ a b => exact ((h.metric hy).coord a).coord b
  label hf _ hx := by
    obtain ⟨a, ha⟩ := early hf
    refine (sharpen (fun _ hy => (lo.label a hy).kcost (by price only))
      (fun _ => h.label lo a) hx).congr ?_
    evt [ha]; rw [ha]
  response hf _ hx _ hr _ hξ := by
    obtain ⟨a, ha⟩ := early hf
    refine (h.all_freq lo a hx hr hξ).congr ?_
    evt [ha]; rw [ha]

omit h in
lemma start : Quick 10 i L where
  metric hx := (lo.tensor_sym hx).kval.mono (by price only)
  read a _ _ hx hs := (lo.read a (Gauge.Drift.kid _) hx (.kconst hs.bd)).kval.mono (by price only)

end Quick

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer
