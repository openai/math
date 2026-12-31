module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPencil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhoto
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFilm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonRay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Energy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineJetSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cushion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

/-!
# Local estimates for changes on the centered print

Affine centered film increment and time primitive, giving physical metric
increment. Gauge change by a bounded linear operator on its jet. Regularity,
arc plots, stability. Compatibility and cleanliness on actual directions.
This file supports PencilAPI and PrintKitAPI.

Through `pencil`, work locally on World, tracking several properties through
a sequence of linear constructions (scale fraction → packed fields → physical
metric → gauge):
* symbol estimates (Ready) and linearity;
* across epochs, stability from *value* comparisons (Near);
* plot preservation (Series).

At the gauge step the linear action is on a whole jet, so for stability
we first interpolate (`Near.phys_sym`); this raises the cost in the final bound.

Through `kit`, build on this for actual data on LF views. In particular, to
get variation cleanliness, renew on a tiny line (`extract`): one-dimensional
interpolation of a test error on that line suffices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stylus

set_option autoImplicit false

-- Keep uniform assumptions through each stage of this internal argument.

set_option linter.unusedSectionVars false

noncomputable section

open scoped Dominance Price VDom

open Fifth Fifth.Canon Packet ER Filter Topology
open scoped Accelerate FastAdditive

variable [Epoch] [Ladder] [Photo] [FilmKit]

section
variable {a : ℋ Bool} {i j : ℋ ℤ} {v w : ℋ LF} {d e r : ℝ} {x : ℋ (X 4)}

/-- Local input hypothesis; d is a growth exponent. -/
def Ready (a : ℋ Bool) (i : ℋ ℤ) (d : ℝ) (v : ℋ LF) : Prop :=
  ∀ x : ℋ (X 4), World x → K.Sym z d v (fromPrint a i x)

def Near (a : ℋ Bool) (i j : ℋ ℤ) (r : ℝ) (v w : ℋ LF) : Prop :=
  ∀ x : ℋ (X 4), World x →
    K.Bd r (v (fromPrint a i x) - w (fromPrint a j x))

structure Series (a : ℋ Bool) (i : ℋ ℤ) (d : ℝ) (f : ℋ (ℝ → LF)) : Prop where
  ready : ∀ t : ℋ ℝ, K.Bd 0 t → Ready a i d (f t)
  plot : ∀ x : ℋ (X 4), World x →
    K.Plot .arc (fun t => f t (fromPrint a i x))

variable {f : ℋ (ℝ → LF)}

-- Shortcuts to keep applications of linear estimates inexpensive.

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {M : ℋ (X 4 → E →L[ℝ] F)}

lemma use_plot (h : K.Sym z 0 M x) {f : ℋ (ℝ → E)} (hf : K.Plot .arc f) :
    K.Plot .arc (fun t => M x (f t)) :=
  hf.clm h.kval.modt

lemma use_diff (h : K.Sym z 0 M x) {v w : ℋ E} (hv : K.Bd d (v - w)) :
    K.Bd d (M x v - M x w) := by
  simpa only [map_sub, zero_add] using h.kval.clm_apply hv

lemma plot_clm (A : E →L[ℝ] F) {f : ℋ (ℝ → E)} (hf : K.Plot .arc f) :
    K.Plot .arc (fun t => A (f t)) :=
  hf.clm (K.const_bd A).modt

lemma bd_clm (A : E →L[ℝ] F) {v : ℋ E} (hv : K.Bd d v) : K.Bd d (A v) := by
  simpa only [zero_add] using (K.const_bd A).clm_apply hv

end

lemma world_cv (hx : World x) : Cv x 0 :=
  hx.bd.cv_of_neg (by price only)

lemma fixed_sym (hx : World x) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X 4 → E} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    K.Sym z 0 g x := by
  simp only [Scale.Sym, Real.rpow_zero]
  apply ((CvJet.fixed hg.contDiffAt (world_cv hx)).sym.of_ordinary).cost
  intro i
  dominance only

lemma scale_reg : ContDiff ℝ (⊤ : ℕ∞) printScale := by
  unfold printScale
  fun_prop

lemma scale_sym (hx : World x) : K.Sym z 0 printScale x :=
  fixed_sym hx scale_reg

lemma scale_ne (x : X 4) : printScale x ≠ 0 := Real.exp_ne_zero _

/-! ## Physical scale increment -/

abbrev axisTime : ℝ →L[ℝ] X 4 :=
  (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ ℝ (X 3))

lemma short (hx : World x) : K.Bd 0 (x 0 - 0) := by
  vdom [hx.bd]

lemma axis_world (hx : World x) {t : ℋ ℝ} (ht : Ev (t ∈ Set.uIcc 0 (x 0))) :
    World (axisTime t) := by
  have h : Ev (‖t‖ ≤ ‖x 0‖) := by
    evt [ht]
    simpa using Set.abs_sub_left_of_mem_uIcc ht
  exact bd_clm axisTime ((hx.coord 0).mono_left h)

def ink [Cur] (a : Bool) (i : ℤ) (v : LF) (t : ℝ) : ℝ :=
  Raw.z (v (fromPrint a i (axisTime t))).2.1 0

lemma Ready.ink_reg (hv : Ready a i d v) (hx : World x)
    (t : ℋ ℝ) (ht : Ev (t ∈ Set.uIcc 0 (x 0))) :
    K.Sym z d (ink a i v) t :=
  let h := (Photo.from_reg a i _).kthen (hv _ (axis_world hx ht))
  (((Gauge.Drift.kid t).clm axisTime).kthen h).snd.fst.apply _

lemma Ready.ink_cAt (hv : Ready a i d v) (hx : World x) :
    Ev (∀ t ∈ Set.uIcc 0 (x 0), CAt 1 (ink a i v) t) :=
  Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht =>
    (hv.ink_reg hx t ht).uc 1 le_top

lemma Ready.integrable (hv : Ready a i d v) (hx : World x) :
    Ev (IntervalIntegrable (ink a i v) MeasureTheory.volume 0 (x 0)) :=
  (hv.ink_cAt hx).mono fun h =>
    ContinuousOn.intervalIntegrable (fun t ht => (h t ht).continuousAt.continuousWithinAt)

lemma Ready.fraction_sym (hv : Ready a i d v) (hx : World x) :
    K.Sym z d (printFraction a i v) x := by
  have H := Ret.int_sym_var (f := fun y => ink a i v y.2)
    (.const 0) ((Gauge.Drift.kid x).apply 0)
    (fun t ht => (Gauge.Drift.kid (x, t)).snd.kthen (hv.ink_reg hx t ht))
    (by price only) (short hx)
  exact ((Gauge.Sym.kfixed (2 : ℝ)).kmul H).kmono (by price only)

lemma Series.fraction (hf : Series a i d f) (hx : World x) :
    K.Plot .arc (fun t => printFraction a i (f t) x) :=
  (Scale.Plot.const (K.const_bd (2 : ℝ)).modt).mul
    (Scale.plot_intervalIntegral (short hx).modt
      (fun t ht => (hf.ready t ht).integrable hx)
      (fun _ ht =>
        plot_clm (ContinuousLinearMap.proj (IdA.z 0))
          (hf.plot _ (axis_world hx (ht.mono fun h => Set.uIoc_subset_uIcc h))).snd.fst))

lemma Near.fraction (hne : Near a i j r v w)
    (hv : Ready a i d v) (hw : Ready a j e w) (hx : World x) :
    K.Bd r (printFraction a i v x - printFraction a j w x) := by
  have h := Ret.int_bd (c := r) (f := fun t => ink a i v t - ink a j w t)
    (fun _ ht => (hne _ (axis_world hx ht)).snd.fst.coord (IdA.z 0))
    (short hx)
  refine (((K.const_bd (2 : ℝ)).mul h).mono (by price only)).congr ?_
  evt [hv.integrable hx, hw.integrable hx] with v' w'
  rw [intervalIntegral.integral_sub v' w', mul_sub]
  rfl

lemma Ready.fraction_add (hv : Ready a i d v) (hw : Ready a i e w) (hx : World x) :
    Ev (printFraction a i (v + w) x = printFraction a i v x + printFraction a i w x) := by
  evt [hv.integrable hx, hw.integrable hx] with v' w'
  change 2 * (∫ t in (0 : ℝ)..x 0, ink a i v t + ink a i w t) = _
  rw [intervalIntegral.integral_add v' w', mul_add]
  rfl

lemma fraction_smul [Cur] (a : Bool) (i : ℤ) (r : ℝ) (v : LF) (x : X 4) :
    printFraction a i (r • v) x = r * printFraction a i v x := by
  change 2 * (∫ t in (0 : ℝ)..x 0, r * ink a i v t) = _
  rw [intervalIntegral.integral_const_mul, mul_left_comm]
  rfl

/-! ## Bundle of base fields -/

lemma d_s [Cur] (a : Bool) (i : ℤ) (v : LF) (x : X 4) :
    (dPrint a i v).s x = printFraction a i v x * printScale x := by
  change (1 + _) * _ - (1 + printFraction _ _ 0 x) * _ = _
  rw [printFraction_zero, Pi.zero_apply, add_zero, add_mul, add_sub_cancel_left]

def spool : Glass.Film × ℝ →L[ℝ] Canon.Bundle where
  toFun := fun p => ((p.1.1.1, p.1.2.1), p.2, p.1.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

/-- Linear synthesis of the variation from value and fraction. -/
lemma pack_eq [Cur] (H : FilmExact) (a : Bool) (i : ℤ) (v : LF) (x : X 4) :
    (dPrint a i v).pack x =
      spool (filmMap a x (v (fromPrint a i x)), printFraction a i v x * printScale x) := by
  have f : (printGlass a i v).film x - (printGlass a i 0).film x =
      filmMap a x (v (fromPrint a i x)) := by
    rw [H.base, H.split _ _ v, add_sub_cancel_left]
  rw [← d_s, ← f]
  rfl

lemma pack_smul [Cur] (H : FilmExact) (a : Bool) (i : ℤ) (r : ℝ) (v : LF) (x : X 4) :
    (dPrint a i (r • v)).pack x = r • (dPrint a i v).pack x := by
  rw [pack_eq H, pack_eq H, fraction_smul, Pi.smul_apply, map_smul,
    mul_assoc, ← map_smul spool]
  rfl

-- Unlike scalar multiplication, this uses integrability (so Ready).

lemma Ready.pack_add (hv : Ready a i d v) (hw : Ready a i e w) (hx : World x) :
    Ev ((dPrint a i (v + w)).pack x =
      (dPrint a i v).pack x + (dPrint a i w).pack x) := by
  evt [FilmKit.data, hv.fraction_add hw hx] with H e
  rw [pack_eq H, pack_eq H, pack_eq H, e, Pi.add_apply, map_add, add_mul, ← map_add spool]
  rfl

lemma Ready.pack_sym (hv : Ready a i d v) (hx : World x) :
    K.Sym z d (dPrint a i v).pack x := by
  have h₁ := (FilmKit.map_sym a x).keval ((Photo.from_reg a i _).kthen (hv _ hx))
  have h₂ := (hv.fraction_sym hx).kmul (scale_sym hx)
  rw [zero_add] at h₁; rw [add_zero] at h₂
  refine ((h₁.prodMk h₂).clm spool).congr ?_
  exact FilmKit.data.mono fun H => Eventually.of_forall fun _ => pack_eq H ..

lemma Series.pack (hf : Series a i d f) (hx : World x) :
    K.Plot .arc (fun t => (dPrint a i (f t)).pack x) :=
  let h₁ := use_plot (FilmKit.map_sym a x) (hf.plot _ hx)
  let h₂ := (hf.fraction hx).mul (.const (scale_sym hx).kval.modt)
  (plot_clm spool (h₁.prodMk h₂)).congr
    fun _ _ => FilmKit.data.mono fun H => (pack_eq H ..).symm

lemma Near.pack (hne : Near a i j r v w)
    (hv : Ready a i d v) (hw : Ready a j e w) (hx : World x) :
    K.Bd r ((dPrint a i v).pack x - (dPrint a j w).pack x) := by
  have h₁ := use_diff (FilmKit.map_sym a x) (hne _ hx)
  have h₂ := (hne.fraction hv hw hx).mul (scale_sym hx).kval
  rw [add_zero] at h₂
  refine (bd_clm spool (h₁.prodMk h₂)).congr ?_
  evt [FilmKit.data] with H
  rw [pack_eq H, pack_eq H, sub_mul, ← map_sub spool]
  rfl

lemma base_zero [Cur] (H : FilmExact) (a : Bool) (i : ℤ) :
    printBase a i 0 = nom a := by
  simp only [nom, printBase, H.base a i, printFraction_zero]

lemma base_eq [Cur] (H : FilmExact) (a : Bool) (i : ℤ) (v : LF) (x : X 4) :
    (printBase a i v).pack x = (nom a).pack x + (dPrint a i v).pack x := by
  change _ = _ + ((printBase a i v).pack x - (printBase a i 0).pack x)
  rw [base_zero H, add_sub_cancel]

/-! ## Physical metric increment -/

lemma nom_s_sym (a : ℋ Bool) (hx : World x) : K.Sym z 0 (nom a).s x := by
  simp only [nom_s]
  exact scale_sym hx

lemma nom_tensor_sym (a : ℋ Bool) (hx : World x) :
    K.Sym z 0 (tensor (nom a).g) x := by
  simp only [nom_tensor]
  exact (Photo.world a _ hx).1.cap

lemma Ready.phys (hv : Ready false i d v) (hx : World x) :
    K.Sym z d (dPhys i v) x :=
  let h := hv.pack_sym hx
  (((nom_s_sym false hx).ksmul (h.fst.fst.clm unpackCLM)).kmono (by price only)).add
    ((h.snd.fst.ksmul (nom_tensor_sym false hx)).kmono (by price only))

lemma Series.phys (hf : Series false i d f) (hx : World x) :
    K.Plot .arc (fun t => dPhys i (f t) x) :=
  let h := hf.pack hx
  ((Scale.Plot.const (nom_s_sym false hx).kval.modt).smul
    (plot_clm unpackCLM h.fst.fst)).add
    (h.snd.fst.smul (.const (nom_tensor_sym false hx).kval.modt))

def transcribe [Cur] (x : X 4) : Canon.Bundle →ₗ[ℝ] Mat 4 where
  toFun p := (nom false).s x • unpackCLM p.1.1 + p.2.1 • tensor (nom false).g x
  map_add' _ _ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, add_smul]
    rw [add_add_add_comm]
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]
    rw [smul_comm, smul_eq_mul, mul_smul]

lemma transcribe_eq [Cur] (i : ℤ) (v : LF) (x : X 4) :
    dPhys i v x = transcribe x ((dPrint false i v).pack x) := rfl

lemma phys_smul [Cur] (H : FilmExact) (i : ℤ) (r : ℝ) (v : LF) :
    dPhys i (r • v) = r • dPhys i v := by
  funext x
  rw [Pi.smul_apply, transcribe_eq, pack_smul H, map_smul, ← transcribe_eq]

lemma Near.phys (hne : Near false i j r v w)
    (hv : Ready false i d v) (hw : Ready false j e w) (hx : World x) :
    K.Bd r (dPhys i v x - dPhys j w x) := by
  simp only [transcribe_eq, ← map_sub]
  have h := hne.pack hv hw hx
  exact (((nom_s_sym false hx).kval.smul
    (bd_clm unpackCLM h.fst.fst)).mono (by price only)).add
    ((h.snd.fst.smul (nom_tensor_sym false hx).kval).mono (by price only))

lemma world_of (hx : World x) {y : ℋ (X 4)}
    (hy : K.Bd (-l) (y - x)) : World y := by
  unfold World
  vdom [hy, hx.bd]

lemma Ready.phys_add (hv : Ready false i d v) (hw : Ready false i e w) (hx : World x) :
    Ev (dPhys i (v + w) =ᶠ[𝓝 x] fun y => dPhys i v y + dPhys i w y) := by
  refine hx.nearby_mem fun y hy => (hv.pack_add hw hy).mono fun h => ?_
  simp only [transcribe_eq, h, map_add]

lemma Near.phys_sym (hne : Near false i j r v w)
    (hv : Ready false i d v) (hw : Ready false j e w) (hx : World x) :
    K.Sym l r (dPhys i v - dPhys j w) x := by
  refine hx.renew (a := max d e) (by price only) (fun y hy => ?_) (fun _ => hne.phys hv hw)
  exact (((hv.phys hy).kmono (le_max_left ..)).sub
    ((hw.phys hy).kmono (le_max_right ..))).kcost (by price only)

/-! ## Gauge increment -/

lemma good (hx : World x) : GaugeGood K z (phys0 false) x :=
  (Photo.world false _ hx).2.2.2

open Fifth.GaugeGood (nozzle)

def gauge [Cur] (i : ℤ) (v : LF) : X 4 → X 5 :=
  witGauge (phys0 false) (dPhys i v)

/-- The witness calculation reduces to a fixed (at x) linear map on jets. -/
lemma gauge_eq (hx : World x) :
    Ev (∀ h, CAt 10 h x → witGauge (phys0 false) h x =
      nozzle (phys0 false) x (tape 10 h x)) :=
  (good hx).nozzle_eval.mono fun h => h.self_of_nhds

lemma Ready.gauge_add (hv : Ready false i d v) (hw : Ready false i e w) (hx : World x) :
    Ev (gauge i (v + w) x = gauge i v x + gauge i w x) := by
  evt [gauge_eq hx, hv.phys_add hw hx, (hv.phys hx).uc 10 le_top,
    (hw.phys hx).uc 10 le_top] with h e' hv hw
  unfold gauge
  rw [h _ ((hv.add hw).congr_of_eventuallyEq e'), h _ hv, h _ hw,
    tape_congr e', tape_add hv hw, map_add]

lemma Ready.gauge_smul (hv : Ready false i d v) (hx : World x) :
    Ev (∀ r : ℝ, gauge i (r • v) x = r • gauge i v x) := by
  evt [gauge_eq hx, FilmKit.data, (hv.phys hx).uc 10 le_top] with h H hv
  intro r
  have h' : CAt 10 (dPhys i (r • v)) x := by
    rw [phys_smul H]; exact (CAt.const r).smul hv
  unfold gauge
  rw [h _ h', h _ hv, phys_smul H]
  change nozzle _ x (tape 10 (fun y => r • dPhys i v y) x) = _
  rw [tape_smul r hv, map_smul]

lemma Series.gauge_plot (hf : Series false i d f) (hx : World x) :
    K.Plot .arc (fun t => gauge i (f t) x) := by
  have hp : K.Plot .arc (fun t => tape 10 (dPhys i (f t)) x) :=
    Scale.Plot.pi (fun w => Scale.plot_local_pds (K := K) (m := .arc)
      (fs := fun t => dPhys i (f t)) (d := l)
      (fun t ht y hy => (hf.ready t ht).phys (world_of hx hy.bd))
      (fun y hy => hf.phys (world_of hx hy.bd))
      w.1)
  refine (hp.clm (good hx).nozzle_sym.kval.modt).congr ?_
  intro t ht
  evt [gauge_eq hx, ((hf.ready t ht).phys hx).uc 10 le_top] with h hv
  exact (h _ hv).symm

lemma Ready.gauge_sym (hv : Ready false i d v) (hx : World x) :
    K.Sym z (d + 10*z) (gauge i v) x :=
  (good hx).gauge (by price only) (hv.phys hx)

lemma Near.gauge_bd (hne : Near false i j r v w)
    (hv : Ready false i d v) (hw : Ready false j e w) (hx : World x) :
    K.Bd (r + 10*l) (gauge i v x - gauge j w x) := by
  have H : GaugeGood K l (phys0 false) x :=
    ⟨(good hx).jet.kcost (by price only), (good hx).safe⟩
  refine (H.gauge (by price only) (hne.phys_sym hv hw hx)).kval.congr ?_
  unfold gauge
  evt [gauge_eq hx, (hv.phys hx).uc 10 le_top, (hw.phys hx).uc 10 le_top] with h hv hw
  rw [h (_ - _) (hv.sub hw), h _ hv, h _ hw, ← map_sub, ← tape_sub hv hw]
  rfl

def fold : X 5 × X 5 × ℝ →L[ℝ] X 4 × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun (a, b, r) => (X.tail a, b 0 + r)
      map_add' := fun _ _ => Prod.ext rfl (add_add_add_comm _ _ _ _)
      map_smul' := fun _ _ => Prod.ext rfl (mul_add _ _ _).symm }

lemma change_eq [Cur] (i : ℤ) (v : LF) (x : X 4) :
    printChange i v x =
      fold (gauge i v x, gauge i v 0, printFraction false i v x) := by
  simp only [printChange, nom_s, d_s, mul_div_cancel_right₀ _ (scale_ne x)]
  rfl

lemma Ready.change_sym (hv : Ready false i d v) (hx : World x) :
    K.Sym z (d + 10*z) (printChange i v) x := by
  refine ((Gauge.Sym.prodMk ?_ ?_).clm fold).congr
    (.all (Eventually.of_forall fun y => change_eq ..))
  · exact hv.gauge_sym hx
  · exact (.prodMk (.kconst (hv.gauge_sym World.zero).kval)
      ((hv.fraction_sym hx).kmono (by price only)))

lemma Ready.change_add (hv : Ready false i d v) (hw : Ready false i e w) (hx : World x) :
    Ev (printChange i (v + w) x = printChange i v x + printChange i w x) := by
  evt [hv.gauge_add hw hx, hv.gauge_add hw World.zero, hv.fraction_add hw hx] with h h' h''
  rw [change_eq, change_eq, change_eq, ← map_add, h, h', h'']
  rfl

lemma Ready.change_smul (hv : Ready false i d v) (hx : World x) :
    Ev (∀ r : ℝ, printChange i (r • v) x = r • printChange i v x) := by
  evt [hv.gauge_smul hx, hv.gauge_smul World.zero] with h h'
  intro r
  rw [change_eq, change_eq, ← map_smul, h, h', fraction_smul]
  rfl

lemma Series.change_plot (hf : Series false i d f) (hx : World x) :
    K.Plot .arc (fun t => printChange i (f t) x) := by
  simp only [change_eq]
  exact plot_clm fold ((hf.gauge_plot hx).prodMk
    ((hf.gauge_plot World.zero).prodMk (hf.fraction hx)))

lemma Near.change_bd (hne : Near false i j r v w)
    (hv : Ready false i d v) (hw : Ready false j e w) (hx : World x) :
    K.Bd (r + 10*l) (printChange i v x - printChange j w x) := by
  simp only [change_eq, ← map_sub]
  exact bd_clm fold ((hne.gauge_bd hv hw hx).prodMk
    ((hne.gauge_bd hv hw World.zero).prodMk ((hne.fraction hv hw hx).mono
      (by price only))))

end

public lemma pencil : Pencil where
  change_sym := fun hv _ hx => Ready.change_sym hv hx
  change_add := fun hv hw _ hx => Ready.change_add hv hw hx
  change_smul := fun hv _ hx => Ready.change_smul hv hx
  change_plot := fun hv h _ hx => Series.change_plot ⟨hv, h⟩ hx
  change_bd := fun hv hw h _ hx => Near.change_bd h hv hw hx
  change_negl := fun hv hw h _ hx r =>
    (Near.change_bd (fun _ hx => h _ hx (r - 10*l)) hv hw hx).mono (by price only)

/-! ## Actual nominal and LF-indexed bases -/

public class Desk : Prop where
  grad_a (a : ℋ Bool) (x : ℋ (X 4)) :
    Ev (fromPrint a 0 x ∈ Cyl.tube 1) → K.Bd 0 (grad4 (nom a).a x)
  window : Ev (∀ a, printTime a ∈ Set.Ioo 0 (Δ - 1))
  clean : CleanKit

variable [Desk]
variable {a : ℋ Bool} {i j : ℋ ℤ} {v w : ℋ LF} {d e r : ℝ} {x : ℋ (X 4)}

lemma works (a : ℋ Bool) (i : ℋ ℤ) (hx : World x) (hr : 1 ≤ r) :
    Ev (fromPrint a i x ∈ work r) := by
  exact (Photo.world a _ hx).2.2.1.mono fun h => mono_work hr (h i)

lemma lf_mem (a : ℋ Bool) (i : ℋ ℤ) (hx : World x) :
    lfView.has (fromPrint a i x) := works a i hx (by norm_num)

lemma nom_sym (a : ℋ Bool) (hx : World x) :
    K.Sym z 0 (nom a).pack x :=
  let h := FilmKit.nominal 0 (works a 0 hx (by norm_num))
  (h.prodMk (nom_s_sym a hx)).clm spool

lemma size_of {b : ℋ Base} (h : ∀ x : ℋ (X 4), World x → K.Sym z d b.pack x) :
    Base.Sized b d where
  g _ hx := (h _ hx).fst.fst
  a _ hx := (h _ hx).fst.snd
  s _ hx := (h _ hx).snd.fst
  lam _ hx := (h _ hx).snd.snd.fst
  f _ hx := (h _ hx).snd.snd.snd

lemma Ready.base_sym (hv : Ready a i (-1.008) v) (hx : World x) :
    K.Sym z 0 (printBase a i v).pack x :=
  ((nom_sym a hx).add ((hv.pack_sym hx).kmono (by price only))).congr
    (FilmKit.data.mono fun H => Eventually.of_forall fun _ => base_eq H ..)

lemma ready (a : ℋ Bool) (i : ℋ ℤ) (hv : LFGood z d v) : Ready a i (-d) v :=
  fun _ hx => hv.set_sym (by price only) _ (lf_mem a i hx)

lemma series (a : ℋ Bool) (i : ℋ ℤ) {f : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.Bd 0 t → LFGood z d (f t)) (hp : lfView.Plot .arc f) :
    Series a i (-d) f :=
  ⟨fun t ht => ready a i (hf t ht), fun _ hx => hp _ (lf_mem a i hx)⟩

lemma Series.base {f : ℋ (ℝ → LF)} (hf : Series a i d f) (hx : World x) :
    K.Plot .arc (fun t => (printBase a i (f t)).pack x) :=
  ((Scale.Plot.const (nom_sym a hx).kval.modt).add (hf.pack hx)).congr
    fun _ _ => FilmKit.data.mono fun H => (base_eq H ..).symm

lemma near (a : ℋ Bool) {τ : RefTime} (h : τ.Agrees lfView v w)
    (hi : τ.has (mark i)) (r : ℝ) :
    Near a i (i + τ.epochs) r v w := by
  intro x hx
  have ht : τ.has (fromPrint a i x 0) := by
    apply hi.of_le Δ
    have he : Ev (x 0 ≤ 1) := by vdom [hx.coord 0]
    evt [Photo.data, Desk.window, he] with P hp he
    rw [P.from_time]
    price only [he, (hp a).2]
  refine (h _ (lf_mem a i hx) ht r).congr ?_
  evt [Photo.data] with P
  rw [P.from_shift]; rfl

lemma Near.base (hne : Near a i j r v w)
    (hv : Ready a i d v) (hw : Ready a j e w) (hx : World x) :
    K.Bd r ((printBase a i v).pack x - (printBase a j w).pack x) := by
  refine (hne.pack hv hw hx).congr ?_
  evt [FilmKit.data] with H
  rw [base_eq H, base_eq H, add_sub_add_left_eq_sub]

lemma gain : K.Mag 10 printGain := K.pow_mag _

lemma line (hv : PrintDir v) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    LFGood z 1.008 (printLine v t) :=
  (hv.const_smul (ht.div gain.lo)).grow (by price only)

lemma line_plot (hv : PrintDir v) : lfView.Plot .arc (printLine v) := by
  intro y hy
  simp only [printLine, div_eq_mul_inv]
  exact ((K.plot_id .arc).mul (.const gain.lo.inv.modt)).smul
    (.const (hv.set_sym (by price only) _ hy).kval.modt)

lemma coeff :
    Ev (∀ a i v x, printVar v (fun f => (printBase a i f).pack x) = (dPrint a i v).pack x) := by
  evt [FilmKit.data] with H
  intro a i v x
  have hn : printGain ≠ 0 := (Real.rpow_pos_of_pos K.pos _).ne'
  simp only [printVar, base_eq H, printLine, pack_smul H, div_eq_mul_inv, mul_smul,
    Scale.pcoeff_add, Scale.pcoeff_const, Scale.pcoeff_arc_smul]
  simp [hn]

/-! ## Metric quality on actual bases -/

lemma Ready.diff_pack (hv : Ready a i d v) (hx : World x) :
    K.Sym z d ((printBase a i v).pack - (nom a).pack) x :=
  (hv.pack_sym hx).congr (FilmKit.data.mono fun H =>
    Eventually.of_forall fun y => by rw [Pi.sub_apply, base_eq H, add_sub_cancel_left])

def Compact (g : ℋ (Ten ℝ)) : Prop :=
  ∃ v, Cv g v ∧ Temporal (unpack v)

lemma Ready.compact (hv : Ready a i (-1.008) v) (hx : World x) :
    Compact ((printBase a i v).g x) := by
  have h : ClearPixel (tensor (nom a).g) x := by
    simp only [nom_tensor]; exact (Photo.world a _ hx).1
  obtain ⟨C, hC⟩ := h.size
  have hs : Ev ((nom a).g x ∈ Fill.temporalShelf C) := by
    evt [h.temporal, hC] with ht hC
    exact ⟨ht.temporal, (le_abs_self _).trans (by simpa using! hC)⟩
  obtain ⟨g, hg, hc⟩ := exists_cv_mem (Fill.shelf_compact C) hs
  exact ⟨g, hc.perturb_bd (hv.diff_pack hx).fst.fst.kval (by price only), hg.1⟩

lemma Compact.temporal {g : ℋ (Ten ℝ)} (h : Compact g) :
    Ev (Temporal (unpack g)) :=
  let ⟨_, hc, ht⟩ := h
  hc.ev (temporal_eventually ht)

lemma nom_jet (a : ℋ Bool) (hx : World x) (w : List (Fin 4)) (hw : w.length ≤ 16) :
    K.Bd 0 (pds w (nom a).g x) := by
  have ht : K.Bd 0 (unpackCLM (pds w (nom a).g x)) := by
    refine (((Photo.world a _ hx).1.jets w hw).kval).congr ?_
    evt [(nom_sym a hx).fst.fst.uc w.length le_top] with h
    rw [← nom_tensor]
    exact pds_clm unpackCLM w h
  exact Scale.Bd.pi (Sym2.ind fun i j => (ht.coord i).coord j)

lemma jet_low {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℋ (X 4 → E)} (hf : K.Sym z (-1.008) (f - g) x)
    (hg : K.Sym z 0 g x)
    (w : List (Fin 4)) (hw : w.length ≤ 2) (h : K.Bd 0 (pds w g x)) :
    K.Bd 0 (pds w f x) := by
  have h' : K.Bd 0 (pds w (f-g) x) :=
    (hf.kword w).mono (by price only [show (w.length : ℝ) ≤ 2 by exact_mod_cast hw])
  refine (h'.add h).congr ?_
  evt [hf.uc w.length le_top, hg.uc w.length le_top] with hf hg
  rw [← pds_add w hf hg]
  simp only [Pi.sub_apply, sub_add_cancel]

lemma Ready.jet (hv : Ready a i (-1.008) v) (hx : World x)
    (w : List (Fin 4)) (hw : w.length ≤ 2) :
    K.Bd 0 (pds w (printBase a i v).g x) :=
  jet_low (hv.diff_pack hx).fst.fst (nom_sym a hx).fst.fst _ hw
    (nom_jet a hx w (hw.trans (by decide)))

lemma grad_low {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℋ (X 4 → E)} (hf : K.Sym z (-1.008) (f - g) x)
    (hg : K.Sym z 0 g x)
    (h : K.Bd 0 (grad4 g x)) :
    K.Bd 0 (grad4 f x) :=
  Scale.Bd.pi fun i => jet_low hf hg [i] (by simp) (h.coord i)

lemma Ready.regular (hv : Ready a i (-1.008) v) :
    Base.Regular (printBase a i v) where
  toSized := size_of fun _ hx => hv.base_sym hx
  metric _ hx := by
    obtain ⟨_, hc, ht⟩ := hv.compact hx
    have hz := (hc.post continuous_unpack.continuousAt).post Mat.continuous_det.continuousAt
    exact (Scale.Mag.of_tendsto hz ht.lorentz.det).lo
  temporal _ hx := by
    obtain ⟨_, hc, ht⟩ := hv.compact hx
    have hi := Mat.continuousAt_inv ht.lorentz.det
    have hz := (hc.post continuous_unpack.continuousAt).post
      (continuousAt_pi.mp (continuousAt_pi.mp hi 0) 0)
    exact (Scale.Mag.of_tendsto hz ht.inv_zero_neg.ne).lo
  units x hx := by
    have h := (hv.diff_pack hx).snd.fst.kval
    change K.Bd _ ((printBase a i v).s x - (nom a).s x) at h
    simp only [nom_s] at h
    have hc := (world_cv hx).post scale_reg.continuous.continuousAt
    exact (Scale.Mag.of_tendsto (hc.perturb_bd h (by price only)) (scale_ne _)).lo
  grad _ hx := Scale.Bd.pi fun i => hv.jet hx [i] (by simp)
  hes _ hx := Scale.Bd.pi fun i => Scale.Bd.pi fun j => hv.jet hx [i, j] (by simp)
  grad_a _ hx := grad_low
    (hv.diff_pack hx).fst.snd (nom_sym a hx).fst.snd
    (Desk.grad_a a _ ((lf_mem a 0 hx).mono fun h => h.1))
  hyp _ hx := (hv.compact hx).temporal.mono fun h => Temporal.wpOf_good h
  lower _ hx ξ hξ := by
    have hq := (hv.compact hx).temporal.mono fun t => Temporal.wpOf_quad_lo t ξ
    obtain ⟨_, hc, ht⟩ := hv.compact hx
    have hb := Scale.Bd.of_tendsto (K := K)
      ((hc.post continuous_unpack.continuousAt).post ht.temporalSize_cont)
    change K.Lo 0 ((Wave.wpOf (unpack _)).quad ξ)
    dominance only [hξ, hb, hq]

/-! ## Exact scale compatibility and covariance -/

def logS (x : X 4) : ℝ := -x 0

lemma shift_z [Cur] (H : FilmExact) (a : Bool) (i : ℤ) (v : LF) (x : X 4) (c : ℝ)
    (h : Raw.z ((frozen v).a (fromPrint a i x)) = X.cons c 0) :
    Raw.z ((printBase a i v).a x) = X.cons c 0 := by
  change Raw.z ((printGlass _ _ _).fr.a x) = _
  rw [H.frozen]
  change (jac (fromPrint a i) x).tp.mv (Raw.z ((frozen v).a (fromPrint a i x))) = _
  rw [h, ← H.jac a i v]
  funext k
  rw [Mat.mv, Fin.sum_univ_succ]
  simp only [X.cons_zero, X.cons_succ, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, Mat.tp, H.row]
  cases k using Fin.cases <;> simp [dtCov]

lemma background_z : Ev (∀ x, Raw.z ((frozen 0).a x) = X.cons (-1) 0) := by
  evt [Desk.clean.nominal.z] with h
  simpa only [scaleZ_zero, Pi.zero_apply, add_zero] using h

lemma nom_z : Ev (∀ a x, Raw.z ((nom a).a x) = X.cons (-1) 0) := by
  evt [FilmKit.data, background_z] with H h
  exact fun a x => shift_z H _ _ _ _ _ (h _)

abbrev timeL : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

lemma time_axis (c : ℝ) (i : Fin 4) :
    c * timeL (axis (X 4) i) = X.cons c 0 i := by
  change _ * (Pi.single i 1 : X 4) 0 = _
  cases i using Fin.cases <;> simp

lemma logS_z (x : X 4) : grad4 logS x = X.cons (-1) 0 := by
  funext i
  refine (pd_of i (timeL.hasFDerivAt (x := x)).neg).trans ?_
  rw [neg_apply, ← time_axis, neg_one_mul]

lemma scale_pd (i : Fin 4) (x : X 4) :
    pd i printScale x = 2 * printScale x * X.cons (-1) 0 i := by
  refine (pd_of i (((timeL.hasFDerivAt (x := x)).const_mul (-2)).exp)).trans ?_
  rw [← time_axis]
  change printScale x * (-2 * timeL _) = _
  ring

lemma scale_exp (x : X 4) : Real.exp (2 * logS x) = printScale x := by
  simp [logS, printScale]

lemma Lie_eq [Cur] (a : Bool) (v : VecF) (x : X 4)
    (hz : Raw.z ((nom a).a x) = X.cons (-1) 0)
    (hg : CAt 1 (nom a).g x) :
    lie v (phys0 a) x =
      printScale x • unpackCLM ((nom a).frozen.J (nom a).g v x) := by
  have hp : tensor (physical logS (nom a).g) = phys0 a := by
    rw [← nom_phys]
    funext x
    rw [Base.phys, nom_s, tensor, physical, scale_exp]
    rfl
  have he : CAt 1 logS x := timeL.contDiff.contDiffAt.neg
  rw [← hp, ← JPhys_eq_lie hg he]
  rw [tensor, physical, scale_exp]
  change unpackCLM (printScale x • Raw.J _ _ (grad4 logS x) _ _) = _
  rw [map_smul, logS_z, ← hz]
  rfl

lemma canon_eq_point [Cur] (i : ℤ) (v : LF) (x : X 4)
    (hz : Raw.z ((nom false).a x) = X.cons (-1) 0)
    (hg : CAt 1 (nom false).g x) :
    canonPhys i v x =
      printScale x • unpackCLM ((printFix i v).metric (nom false) (dPrint false i v) x) := by
  let c := printFix i v
  let b := nom false
  let δ := dPrint false i v
  change b.s x • unpackCLM (δ.g x) + δ.s x • unpackCLM (b.g x) + lie c.v _ x
    + c.d • phys0 false x =
    _ • unpackCLM (δ.g x + (_ + (_ + δ.s x / b.s x) • b.g x))
  rw [Lie_eq false _ x hz hg, ← nom_phys, Base.phys]
  change _ + c.d • (b.s x • unpackCLM (b.g x)) = _
  have hs : b.s = printScale := nom_s false
  rw [hs, map_add, map_add, map_smul, smul_add, smul_add]
  rw [smul_smul (printScale x) (_ + _), mul_add, mul_div_cancel₀ _ (scale_ne x),
    add_smul, mul_comm (printScale x) c.d, mul_smul]
  abel

lemma canon_eq (i : ℋ ℤ) (v : ℋ LF) (hx : World x) :
    Ev (canonPhys i v x =
      printScale x • unpackCLM ((printFix i v).metric (nom false) (dPrint false i v) x)) := by
  evt [nom_z, (nom_sym false hx).fst.fst.uc 1 le_top] with hz hg
  exact canon_eq_point i v x (hz ..) hg

lemma Ready.fix (hv : Ready false i d v) :
    GFix.Sized (printFix i v) (d + 10*z) where
  v _ hx := (good hx).chart (by price only) (hv.phys hx)
  d := (good World.zero).scale (by price only) (hv.phys World.zero)

lemma lie_sym {f : ℋ VecF} {g : ℋ (X 4 → Mat 4)}
    (hf : K.Sym z d f x) (hg : K.Sym z 0 g x) :
    K.Sym z (d + z) (lie f g) x := by
  refine Gauge.Sym.pi fun i => Gauge.Sym.pi fun j =>
    Gauge.Sym.sum Finset.univ (fun k _ => ?_)
  exact ((((hf.apply k).kmul (((hg.kpd k).apply i).apply j)).kmono (by price only)).add
    ((((hf.kpd i).apply k).kmul ((hg.apply k).apply j)).kmono (by price only))).add
    ((((hf.kpd j).apply k).kmul ((hg.apply i).apply k)).kmono (by price only))

lemma Ready.canon_sym (hv : Ready false i d v) (hx : World x) :
    K.Sym z (d + 10*z + z) (canonPhys i v) x :=
  let hg := (Photo.world false _ hx).2.1.cap
  (((hv.phys hx).kmono (by price only)).add (lie_sym (hv.fix.v _ hx) hg)).add
    (((Gauge.Sym.kconst hv.fix.d).ksmul hg).kmono (by price only))

lemma Ready.metric_sym (hv : Ready false i d v) (hx : World x) :
    K.Sym z (d + 10*z + z)
      ((printFix i v).metric (nom false) (dPrint false i v)) x := by
  have h : K.Sym z (d + 10*z + z) (fun y =>
      unpackCLM ((printFix i v).metric (nom false) (dPrint false i v) y)) x := by
    refine (((fixed_sym hx (scale_reg.inv scale_ne)).ksmul (hv.canon_sym hx)).kmono
      (by price only)).congr (hx.nearby_mem fun y hy => ?_)
    evt [canon_eq i v hy] with h
    rw [h, Pi.inv_apply, inv_smul_smul₀ (scale_ne y)]
  exact Gauge.Sym.pi (Sym2.ind (fun i j => (h.apply i).apply j))

lemma nom_scales (a : ℋ Bool) : Base.Scales (nom a) := by
  intro x _
  refine Scale.Negl.zero.congr ?_
  evt [nom_z] with h
  rw [h, nom_s]
  refine (sub_eq_zero.mpr (funext fun i => ?_)).symm
  exact scale_pd i x

-- If Z in Eulerian variables has the time-only form, then so does δZ
-- in centered coordinates, with coefficient the integrand for the fraction.
-- Also suffices to check the latter on a scaled direction (d_z_of).
-- Thus the linearized scale compatibility follows from FTC.

lemma d_z [Cur] (P : PrintExact) (H : FilmExact)
    (h0 : ∀ x, Raw.z ((frozen 0).a x) = X.cons (-1) 0)
    (a : Bool) (i : ℤ) (v : LF) (f : ℝ → ℝ)
    (h : ∀ y, Raw.z ((frozen v).a y) = X.cons (f (y 0)) 0) (x : X 4) :
    Raw.z ((dPrint a i v).a x) = X.cons (ink a i v (x 0)) 0 := by
  have e (y : X 4) : Raw.z ((frozen v).a y) 0 - Raw.z ((frozen 0).a y) 0 =
      Raw.z (v y).2.1 0 := by
    change (_ + Raw.z (v y).2.1 0) - (_ + 0) = _
    rw [add_zero, add_sub_cancel_left]
  change Raw.z ((printBase a i v).a x) - Raw.z ((printBase a i 0).a x) =
    X.cons (Raw.z (v _).2.1 0) 0
  rw [shift_z H a i v x _ (h _), shift_z H a i 0 x _ (h0 _),
    ← e, h, h0, X.cons_zero, X.cons_zero, P.from_time, P.from_time]
  have : axisTime (x 0) 0 = x 0 := X.cons_zero (x 0) (0 : X 3)
  rw [this]
  funext k
  cases k using Fin.cases <;> simp

lemma d_z_of [Cur] (H : FilmExact) (a : Bool) (i : ℤ) (v : LF) (x : X 4)
    {t : ℝ} (ht : t ≠ 0)
    (h : Raw.z ((dPrint a i (t • v)).a x) = X.cons (ink a i (t • v) (x 0)) 0) :
    Raw.z ((dPrint a i v).a x) = X.cons (ink a i v (x 0)) 0 := by
  change Raw.z ((dPrint _ _ _).pack _).1.2 = _ at h
  rw [pack_smul H] at h
  change t • Raw.z ((dPrint a i v).a x) = X.cons (t * ink a i v (x 0)) 0 at h
  apply smul_right_injective _ ht
  refine h.trans ?_
  funext k
  cases k using Fin.cases <;> simp

lemma Ready.fraction_pd (hv : Ready a i d v) (hx : World x) :
    Ev (∀ k, pd k (printFraction a i v) x = 2 * X.cons (ink a i v (x 0)) 0 k) := by
  evt [hv.ink_cAt hx] with h
  intro k
  refine (pd_of k ((Ret.int_deriv h).const_mul 2 |>.comp_hasFDerivAt x timeL.hasFDerivAt)).trans ?_
  rw [← time_axis]
  exact mul_assoc ..

lemma Ready.scales (hv : Ready a i d v)
    (hz : Ev (∀ x, Raw.z ((dPrint a i v).a x) = X.cons (ink a i v (x 0)) 0)) :
    Base.ScalesVar (nom a) (dPrint a i v) := by
  intro x hx
  refine Scale.Negl.zero.congr ?_
  evt [hz, nom_z, hv.fraction_pd hx, (hv.fraction_sym hx).uc.diff le_top] with hz h hp hd
  rw [hz, h, nom_s, show (dPrint a i v).s = (fun y => printFraction a i v y * printScale y) from
    funext (d_s a i v)]
  funext k
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, grad4]
  rw [pd_mul k hd (scale_reg.differentiable (by simp) x), hp, scale_pd]
  ring

/-! ## Cleanliness by renewal on an amplitude line -/

abbrev Test := X 4 × Ten ℝ × ℝ × Ten ℝ

def test (j : Inp ℝ) : Test :=
  (j.C j.u, j.F j.u j.r, j.lam, j.f)

def dtest (j δ : Inp ℝ) : Test :=
  (j.linC j.u δ, j.linF j.u j.r δ, δ.lam, δ.f)

-- Tests by regular expressions on PDE input, with metric denominators
-- well behaved. Only metric slots need compactness; power bounds elsewhere.

lemma test_sym {j : ℋ (ℝ → Inp ℝ)} {t : ℋ ℝ} (hj : K.Sym 0 0 j t)
    (hg : Compact (j t).g) :
    K.Sym 0 0 (test ∘ j) t := by
  have he : Inp.JetSym K.g ⊤ j t 1 1 := by
    simp only [Scale.Sym, Real.rpow_zero] at hj
    exact ⟨.refl, hj, Gauge.Sym.pi (fun i => hj.apply (.g i)), hg⟩
  have hr : Inp.VReg test :=
    Inp.vreg_localC.prodMk (Inp.vreg_localF.prodMk
      ((Inp.Regular.slot (.data .lam)).vReg.prodMk
        (.pi (fun i => (Inp.Regular.slot (.data (.f i))).vReg))))
  obtain ⟨N, h⟩ := hr.sym (E := ℝ)
  simpa only [Scale.Sym, Real.rpow_zero, one_pow] using! h he

lemma d_test (j δ : Inp ℝ) (h : Temporal (unpack j.g)) :
    HasDerivAt (fun t : ℝ => test (j + t • δ)) (dtest j δ) 0 := by
  have hg := Inp.good_of_temporal (j := j) h
  have ha (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
      HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x)
  exact (Frozen.deriv_line (Inp.localC_cAt hg.1) (Inp.fderiv_localC hg.1 δ)).prodMk
    ((Frozen.deriv_line (Inp.localF_cAt hg) (Inp.fderiv_localF hg δ)).prodMk
      ((ha ℝ _ _).prodMk (ha (Ten ℝ) _ _)))

def probe (j δ : Inp ℝ) (k t : ℝ) := j + (t * k) • δ

structure Tested (m : ℝ) (j : ℋ (Inp ℝ)) : Prop where
  compact : Compact j.g
  bd : K.Bd 0 j
  err : K.Bd m (test j)

/-- Test small on an amplitude line ⇒ linearized test on its direction small
(up to paying for the shortness). -/
lemma extract {j δ : ℋ (Inp ℝ)} (k : ℋ ℝ) {m d : ℝ} (hk : K.Lo d k)
    (h : ∀ t : ℋ ℝ, K.Bd 0 t → Tested m (probe j δ k t)) :
    K.Bd (m - d) (dtest j δ) := by
  have h0 : Tested m j := by simpa [probe] using h 0 .zero
  have hδ : K.Bd 0 (k • δ) := by
    simpa [probe] using (h _ (K.const_bd (1 : ℝ))).bd.sub h0.bd
  let j' : ℋ (ℝ → Inp ℝ) := probe j δ k
  have hs (t : ℋ ℝ) (ht : K.Bd 0 t) : K.Sym 0 0 j' t := by
    unfold j' probe
    simp only [mul_smul]
    have hi : K.Sym 0 0 (fun t => t) t :=
      ((Gauge.Drift.kid _).kmono (by simp)).ksym ht
    exact (Gauge.Sym.kconst h0.bd).add
      ((hi.ksmul (.kconst hδ)).kmono (by simp))
  have htest : K.Sym 0 m (test ∘ j') 0 :=
    Ret.renew (fun y hy => test_sym (hs y (by simpa using hy)) (h y (by simpa using hy)).compact)
      (fun y hy => (h y (by simpa using hy)).err)
  have hd : K.Bd m (k • dtest j δ) := by
    refine ((htest.kword [()]).mono (by simp)).congr ?_
    evt [h0.compact.temporal] with hg
    have hd := d_test j δ hg
    have hs : HasDerivAt (test ∘ j') (k • dtest j δ) 0 := by
      exact HasDerivAt.scomp (h := fun t => t*k) 0 (by simpa using hd)
        (by simpa using (hasDerivAt_id' (0 : ℝ)).mul_const k)
    exact pd_of () hs.hasFDerivAt |>.trans (one_smul ℝ _)
  dominance only [hk, hd]

def input (b : Base) : X 4 → Inp ℝ := b.frozen.input b.g

lemma input_affine {x : X 4} {b c e : Base} {t : ℝ}
    (hb : CAt 2 b.g x) (hba : CAt 1 b.a x)
    (hc : CAt 2 c.g x) (hca : CAt 1 c.a x)
    (hp : ∀ y, e.pack y = b.pack y + t • c.pack y) :
    input e x = input b x + t • input c x := by
  have eg : e.g = b.g + t • c.g :=
    funext fun y => congrArg (fun p => p.1.1) (hp y)
  have ea : e.a = b.a + t • c.a :=
    funext fun y => congrArg (fun p => p.1.2) (hp y)
  have el : e.lam x = b.lam x + t • c.lam x :=
    congrArg (fun p => p.2.2.1) (hp x)
  have ef : e.f x = b.f x + t • c.f x :=
    congrArg (fun p => p.2.2.2) (hp x)
  have hc' : CAt 2 (t • c.g) x := (CAt.const _).smul hc
  have hca' : CAt 1 (t • c.a) x := (CAt.const _).smul hca
  simp only [input, Base.frozen, Frozen.input, Frozen.data]
  rw [eg, ea, el, ef, grad4_add hba hca', hes4_add hb hc',
    grad4_add (hb.lower (by decide)) (hc'.lower (by decide)),
    grad4_smul, hes4_smul, grad4_smul]
  funext i
  cases i
  case data j => cases j <;> rfl
  all_goals rfl

open Scale.Bd (coord) in
lemma input_bd {b : ℋ Base} (hb : Base.Regular b) (hx : World x) :
    K.Bd 0 (input b x) := by
  refine Scale.Bd.pi (fun i => ?_)
  cases i with
  | g i => exact coord (hb.g _ hx).kval i
  | p k i => exact coord (coord (hb.grad _ hx) k) i
  | q k l i => exact coord (coord (coord (hb.hes _ hx) k) l) i
  | data j =>
    cases j with
    | a i => exact coord (hb.a _ hx).kval i
    | da k i => exact coord (coord (hb.grad_a _ hx) k) i
    | lam => exact (hb.lam _ hx).kval
    | f i => exact coord (hb.f _ hx).kval i

lemma Tested.congr {j j' : ℋ (Inp ℝ)} (h : Tested d j)
    (he : Ev (j = j')) : Tested d j' := by
  obtain ⟨_, hc, ht⟩ := h.compact
  exact ⟨⟨_, hc.congr_ev (he.mono fun e => by rw [e]), ht⟩,
    h.bd.congr he, h.err.congr (he.mono fun e => by rw [e])⟩

lemma Ready.tested (hv : Ready a i (-1.008) v) (hx : World x)
    (he : EulerClean 20 d v) :
    Tested d (input (printBase a i v) x) :=
  let h := FilmKit.pure (works a i hx (by norm_num)) (hv _ hx) (by price only) he
  ⟨hv.compact hx, input_bd hv.regular hx,
    h.constraint.prodMk (h.residual.prodMk
      ((Scale.Bd.zero.congr (h.lam.mono fun h => h.symm)).prodMk h.stress))⟩

lemma Ready.input_affine (hv : Ready a i d v) (hx : World x) (k t : ℋ ℝ) :
    Ev (input (printBase a i ((t*k) • v)) x =
      probe (input (nom a) x) (input (dPrint a i v) x) k t) := by
  have h := nom_sym a hx
  have h' := hv.pack_sym hx
  evt [FilmKit.data, h.fst.fst.uc 2 le_top, h.fst.snd.uc 1 le_top,
    h'.fst.fst.uc 2 le_top, h'.fst.snd.uc 1 le_top] with H hb hba hc hca
  exact Stylus.input_affine hb hba hc hca (fun y => by rw [base_eq H, pack_smul H])

lemma zero_ready (a : ℋ Bool) (i : ℋ ℤ) : Ready a i (-1.008) 0 :=
  fun _ _ => Gauge.Sym.kconst Scale.Bd.zero

lemma nom_tested (a : ℋ Bool) (hx : World x) :
    Tested (-50*theta) (input (nom a) x) :=
  (zero_ready a 0).tested hx Desk.clean.nominal20.toEulerClean

lemma dtest_zero (j : Inp ℝ) (h : Temporal (unpack j.g)) :
    dtest j 0 = 0 := by
  have dh := d_test j 0 h
  simp only [smul_zero, add_zero] at dh
  exact dh.unique (hasDerivAt_const ..)

lemma clean_nom (a : ℋ Bool) : Canon.Clean (nom a) 0 0 where
  regular := (zero_ready a 0).regular
  scales := nom_scales a
  sized := size_of fun _ _ => by
    change K.Sym z _ (fun _ => (0 : Canon.Bundle)) _
    exact Gauge.Sym.kconst Scale.Bd.zero
  scales_var x _ := by
    change K.Negl (grad4 (0 : ScalF) x - _ • (0 : Four ℝ) - (2*0 : ℝ) • _)
    simp only [grad4_zero, Pi.zero_apply, smul_zero, mul_zero, zero_smul, sub_zero]
    exact Scale.Negl.zero
  chart := ⟨fun _ _ => Gauge.Sym.kconst Scale.Bd.zero, Scale.Bd.zero⟩
  nominal _ hx := (nom_tested a hx).err.mono (by price only)
  variation x hx := by
    change K.Bd _ (dtest (input (nom a) x) ((0 : Frozen).input 0 x))
    simp only [Frozen.input_zero, Pi.zero_apply]
    exact Scale.Bd.zero.congr ((nom_tested a hx).compact.temporal.mono fun h =>
      (dtest_zero _ h).symm)

lemma sized (a : ℋ Bool) (i : ℋ ℤ) (hv : PrintDir v) :
    Base.Sized (dPrint a i v) 0.001 :=
  size_of fun _ hx => ((ready a i hv).pack_sym hx).kmono (by price only)

lemma fix_sized (i : ℋ ℤ) (hv : PrintDir v) :
    GFix.Sized (printFix i v) 0.001 :=
  let h := (ready false i hv).fix
  ⟨fun _ hx => (h.v _ hx).kmono (by price only), h.d.mono (by price only)⟩

variable [LFKit] {h : ℋ TenF}

lemma clean_dir (hh : Clean h) : PrintDir (linLowLF h) :=
  have h' : (workV 20).Band 2 1 0 h :=
    hh.band.weaken .refl (by price only) (by price only) le_rfl
  (LFKit.linLowLF_band h' le_rfl).weaken View.of_sub_all (by decide) le_rfl (by price only)

def rate := -(1.69 * b)
def step [Cur] := K.val ^ rate

lemma step_mag : K.Mag rate step := K.pow_mag _
lemma step_ne [Cur] : step ≠ 0 := (Real.rpow_pos_of_pos K.pos _).ne'

lemma scaled_dir (hh : Clean h) {t : ℋ ℝ} (ht : K.Bd rate t) :
    LFGood z 1.008 (t • linLowLF h) :=
  ((clean_dir hh).const_smul ht).grow (by unfold rate; price only)

lemma line_low (hh : Clean h) {t : ℋ ℝ} (ht : K.Bd rate t) :
    LowClean 20 (-(1.69*b + 0.14*b)) (t • linLowLF h) (t • scaleCoeff h) :=
  Desk.clean.line le_rfl (by price only) ht hh

-- Affine in the line parameter at the level of local PDE input too
-- (uses regularity because of the field derivatives). So apply extraction
-- with j and δ the PDE inputs for base and variation.

lemma clean (i : ℋ ℤ) (hh : Clean h) :
    Canon.Clean (nom false) (dPrint false i (linLowLF h)) (printFix i (linLowLF h)) where
  regular := (clean_nom false).regular
  scales := nom_scales false
  sized := sized false i (clean_dir hh)
  scales_var := by
    apply (ready false i (clean_dir hh)).scales
    evt [FilmKit.data, Photo.data, background_z, (line_low hh step_mag.bd).z] with H P h0 h1
    exact fun x => d_z_of H _ _ _ _ step_ne
      (d_z P H h0 _ _ _ (fun t => -1 + scaleZ _ t) h1 x)
  chart := fix_sized i (clean_dir hh)
  nominal := (clean_nom false).nominal
  variation x hx := by
    change K.Bd _ (dtest (input (nom false) x) (input (dPrint false i (linLowLF h)) x))
    refine (extract step step_mag.lo (m := -(1.69*b + 0.14*b)) ?_).mono ?_
    · intro t ht
      have h' : K.Bd rate (t * step) := (ht.mul step_mag.bd).mono (by simp)
      exact ((ready false i (scaled_dir hh h')).tested hx
        (line_low hh h').toEulerClean).congr
        ((ready false i (clean_dir hh)).input_affine hx step t)
    · unfold rate; price only

public lemma kit : PrintKit where
  clean_nom := clean_nom
  regular a i _ hv := (ready a i hv).regular
  close a i _ hv _ hx := ((ready a i hv).diff_pack hx).fst.fst.kval
  zero := FilmKit.data.mono fun H => base_zero H
  plot a i _ hv hp _ hx := (series a i hv hp).base hx
  agrees a _ _ _ hv hw he i hi _ hx r :=
    (near a he hi r).base (ready _ i hv) (ready _ _ hw) hx
  gain := gain
  line := line
  line_plot := line_plot
  coeff := coeff
  sized a i _ hv := sized a i hv
  fix i _ hv := fix_sized i hv
  change_sym i _ hv _ hx := ((ready false i hv).change_sym hx).kmono (by price only)
  change_sync := fun hv hw he i hi _ hx r =>
    ((near false he hi (r - 10*l)).change_bd (ready _ i hv) (ready _ _ hw) hx).mono (by price only)
  change_add i _ _ hv hw _ hx :=
    (ready false i hv).change_add (ready false i hw) hx
  change_smul i _ hv _ hx := (ready false i hv).change_smul hx
  change_plot i _ hv hp _ hx := (series false i hv hp).change_plot hx
  phys i _ hv _ hx := ((ready false i hv).phys hx).kmono (by price only)
  canon i _ hv _ hx := ((ready false i hv).canon_sym hx).kmono (by price only)
  metric_sym i _ hv _ hx := ((ready false i hv).metric_sym hx).kmono (by price only)
  canon_eq i v _ _ hx := Scale.Negl.zero.congr
    ((canon_eq i v hx).mono fun h => (sub_eq_zero.mpr h).symm)
  clean_dir := clean_dir
  clean i _ hh := clean i hh

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stylus
