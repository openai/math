module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Gap.ThirdPacketGap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRenew -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SpaceMemo -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineResetKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.BracketAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilmAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Gap.ThirdPacketGapAlignment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketMemoryAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.PolarCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.SubDil -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketWeylStep

-- internal

/-!
# Low frame projection from edge estimates

This closes the projection argument at QLine.4. Suppose `Drift`, that is: over
one epoch, a matrix symbol `S` approximately obeys the inhomogeneous commutator
equation, and starts and ends close to the reset symbols of the two epochs.
All conditions local on narrow test boxes, using actual-size frequency. We
show the gap in the low frame dynamics (`frameGap`) is small; see `gap_bound`.
Everything until that final theorem is internal to the proof.

* Obtain leading and Weyl transport laws (`Case.law`).
* Change variables from phase space to an extended contact chart (`field_eq`).
  Isolate phase in the leading equation, and scalar and spin in the Weyl one
  (`signal_law`, `pair_law`).
* Compare to resets at endpoints (`Edge`).
* Propagate scalar structure and homogeneity of the principal symbol (`coherence`).
* Restrict to a section to get bracket evolution (`transport_sym`, `pair_velocity`).
* Project to low jets: just the desired memory law (`memory_ode`); integrate (`bound`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

-- begin internal

section
namespace Gap
open scoped BdRewrite Dominance Entries Est EvRW Price

open Packet PS ER Source Fifth
open Filter Topology
open scoped Matrix.Norms.Elementwise

variable [Epoch]
open scoped Accelerate FastAdditive EstAuto

namespace Quick
open scoped SpaceMemo
memo_space Z4
memo_space Stage
memo_space (Stage × ℝ)
memo_space (ℝ × Stage × ℝ)
memo_space Block
end Quick
open scoped Quick

/-- Coefficient field tests and the two preceding steps in force. -/
class DeskKit : Prop where
  flight : FlightFilm
  prints : PrintKit
  resets : ResetKit
  gears : ∃ C, Ev (Gear C)
  k_eq : rates.κ = κ
  window : Ev (printTime false ∈ Set.Ioo 0 (Δ - 1))
  geom : GeometryStep
  weyl : WeylStep

attribute [local instance] DeskKit.flight DeskKit.prints DeskKit.resets

/-- One case of the bound: a clean variation, current epoch, and candidate symbol. -/
structure Case where
  h : ℋ TenF
  i : ℋ ℤ
  S : ℋ (ℝ → Symb)
  clean : Clean h
  drift : Drift h i S

def Case.plus [Cur] (c : Case) : Glass := plusG c.h c.i

-- Working throughout at an epoch with the preceding steps and hierarchy in force.

set_option linter.unusedSectionVars false
variable [Ladder] [DeskKit]

/-! ## Central frequency boxes -/

def radius (t : ℝ) := Real.exp (-κ*t)

/-- Times in or very near the epoch; see `short`. -/
def Season (t : ℋ ℝ) : Prop :=
  ∃ s : ℋ ℝ, Ev (s ∈ interval) ∧ K.Bd (-2*l) (t - s)

variable {t : ℋ ℝ} {w : ℋ Z4}

lemma cv_perturb {E : Type} [NormedAddCommGroup E] {x y : ℋ E} {x0 : E} {a : ℝ}
    (hx : Cv x x0) (hy : K.Bd a (y - x)) (ha : a < 0) : Cv y x0 := by
  have d : Cv (y - x) 0 := cv_zero_iff.mpr (by dominance only [hy, ha])
  simpa using d.add hx

lemma Season.cv (ht : Season t) : ∃ a ∈ interval, Cv t a := by
  obtain ⟨s, hs, e⟩ := ht
  obtain ⟨a, ha, h⟩ := exists_cv_mem (s := interval) isCompact_Icc hs
  exact ⟨a, ha, cv_perturb h e (by price only)⟩

lemma selfdiff {E : Type} [NormedAddCommGroup E] {a : ℝ} (x : ℋ E) : K.Bd a (x - x) := by
  simp only [sub_self]
  exact .zero

lemma Season.direct (ht : Ev (t ∈ interval)) : Season t :=
  ⟨t, ht, selfdiff t⟩

lemma Season.move (ht : Season t) {u : ℋ ℝ} (h : K.Bd (-2*l) (u - t)) : Season u := by
  obtain ⟨s, hs, e⟩ := ht
  exact ⟨s, hs, by simpa using h.add e⟩

lemma Season.long (ht : Season t) : Ev (t ∈ Set.Icc (-1.1*Δ) (0.05*Δ)) := by
  obtain ⟨a, ⟨ha, hb⟩, h⟩ := ht.cv
  exact h.ev (Icc_mem_nhds (by linarith only [ha, Δ_pos]) (by linarith only [hb, Δ_pos]))

lemma radius_pos (a : ℝ) : 0 < radius a := Real.exp_pos _

lemma radius_smooth (a : ℝ) : CAt ⊤ radius a :=
  (contDiffAt_const.mul contDiffAt_id).exp

lemma front_eq (a : ℝ) : front a = radius a • axisCov := by
  simp [front, axisCov, radius, ← X.cons_smul]

lemma front_smooth (a : ℝ) : CAt ⊤ front a := by
  rw [funext front_eq]
  exact (radius_smooth a).smul contDiffAt_const

lemma short.season (h : short w) : Season (w.1 0) := h.2

lemma short.during (h : short w) : during w := ⟨h.1, h.season.long⟩

lemma box_iff :
    box (2*l) w ↔
    K.Bd (-2*l) (X.tail w.1) ∧
    K.Bd (-2*l) (K.val ^ (-q) • w.2 - front (w.1 0)) := by
  simp only [box, neg_mul]

lemma short.wide (h : short w) {v : ℋ Z4} (hx : K.Bd (-2*l) (v.1 - w.1))
    (hp : K.Bd (q - 2*l) (v.2 - w.2)) : short v := by
  have ht : K.Bd (-2*l) (v.1 0 - w.1 0) :=
    show K.Bd _ ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) (v.1 - w.1)) by est
  have hx' : K.Bd (-2*l) (X.tail v.1 - X.tail w.1) :=
    show K.Bd _ (X.tailL 3 (v.1 - w.1)) by est
  obtain ⟨htail, hrad⟩ := box_iff.mp h.1
  refine ⟨box_iff.mpr ⟨by simpa using hx'.add htail, ?_⟩, h.season.move ht⟩
  have hf : K.Bd (-2*l) (front (v.1 0) - front (w.1 0)) := by
    obtain ⟨a, _, hc⟩ := h.season.cv
    simpa using Patch.sym_spread (fun _ he =>
      Patch.sym_cv (cv_perturb hc he (by price only)) (front_smooth a)) ht
  have hz : K.Bd (-2*l) (K.val ^ (-q) • (v.2 - w.2)) := by dominance only [hp]
  apply ((hz.add hrad).sub hf).congr
  exact Ev.all (by intro; rw [smul_sub]; abel)

lemma axis_norm : ‖axisCov‖ = 1 := by simp [axisCov, X.norm_cons]

lemma cv_mag {E : Type} [NormedAddCommGroup E] {f : ℋ E} {x : E}
    (h : Cv f x) (hx : x ≠ 0) : K.Mag 0 f := by
  have lo : Ev (‖x‖/2 ≤ ‖f‖) :=
    Cv.ev h.norm (eventually_ge_nhds (half_lt_self (norm_pos_iff.mpr hx)))
  dominance only [lo, norm_pos_iff.mpr hx, h.dom]

/-- Carrier center in the chart (event time unrestricted here). -/
structure Center (w : ℋ Z4) : Prop where
  tail : K.Bd (-2*l) (X.tail w.1)
  dir : AxisDirected w.2
  freq : K.Mag q w.2

lemma short.center (h : short w) : Center w := by
  obtain ⟨a, _, hc⟩ := h.season.cv
  obtain ⟨h0, h1⟩ := box_iff.mp h.1
  have hp := radius_pos a
  have hf : ‖front a‖ = radius a := by simp [front_eq, norm_smul, axis_norm, hp.le]
  have nz : front a ≠ 0 := norm_pos_iff.mp (hf ▸ hp)
  have d := cv_perturb (hc.post (front_smooth a).continuousAt) h1 (by price only)
  refine ⟨h0, ?_, by dominance only [cv_mag d nz]⟩
  have hu : ‖front a‖⁻¹ • front a = axisCov := by
    rw [hf, front_eq, inv_smul_smul₀ hp.ne']
  rw [AxisDirected, ← hu]
  apply Cv.congr_ev ((d.norm.inv₀ (norm_ne_zero_iff.mpr nz)).smul d)
  apply Ev.all
  intro
  have hz := Real.rpow_pos_of_pos K.pos (-q)
  rw [norm_smul, Real.norm_of_nonneg hz.le, mul_inv_rev, mul_smul, inv_smul_smul₀ hz.ne']

def Center.patch (h : Center w) : Patch qScope where
  z := w
  ℓ := q
  d := z
  freq := h.freq
  pos := by unfold qScope; dsimp; price only
  lower := by unfold qScope; dsimp; price only
  upper := by unfold qScope; dsimp; price only
  nonneg := by price only
  small := by unfold qScope; dsimp; price only

lemma Center.ready (h : Center w) : PrintPatch 55 false h.patch :=
  FilmKit.widen (FlightFilm.print_axis (r := q) (P := h.patch) le_rfl le_rfl
    (h.tail.mono (by price only)) h.dir false)

-- For operator norms, prefer the matrix topology via normed instances.

attribute [-instance] instTopologicalSpaceMatrix

/-! ## Finite difference source

Move along the printing arc by a fraction `pulse = gain / jump`.
Size on this arc and size of this fraction ensure we can identify
`delta` with a finite difference by first-order expansion.
-/

namespace Case

variable (c : Case)
include c

def film [Cur] (u : ℝ) : Glass :=
  printGlass false c.i (printLine (linLowLF c.h) u)

lemma film_zero : Ev (film c 0 = baseG) := by
  evt [FilmKit.data] with e
  simp [film, printLine, e.base, baseG]

lemma film_arc (h : Center w) : h.patch.Arc c.film := by
  have d := PrintKit.clean_dir c.clean
  exact FilmKit.arc c.i h.ready (fun _ ht => PrintKit.line d ht)
    (by norm_num) (PrintKit.line_plot d)

lemma fit_base (h : Center w) : h.patch.Fits baseG := by
  have l0 := PrintKit.line (t := 0) (PrintKit.clean_dir c.clean) .zero
  simp only [printLine, zero_div, zero_smul] at l0
  exact FilmKit.fits 0 h.ready l0 (by norm_num)

def pulse [Cur] : ℝ := gain / jump

omit c in lemma pulse_mag : K.Mag (-30) pulse := by
  unfold pulse gain jump; dominance only

omit c in lemma pulse_bd : K.Bd 0 pulse := pulse_mag.bd.mono (by norm_num)

lemma film_plus [Cur] : c.film pulse = c.plus := by
  unfold film printLine plus plusG
  have : gain ≠ 0 := (Real.rpow_pos_of_pos K.pos _).ne'
  rw [show pulse / printGain = jump⁻¹ by change (gain / jump) / gain = _; field_simp]

lemma fit_plus (h : Center w) : h.patch.Fits c.plus := by
  simpa only [film_plus] using (c.film_arc h).fits pulse pulse_bd

omit c in lemma step {a : ℋ ℝ} (ha : K.Bd 0 a) : qScope.Small a :=
  ha.mono (show 0 ≤ _ * q by price only)

/-- Approximate the generator variation by a finite difference. -/
lemma approx_delta (h : Center w) (a : ℋ ℝ) (ha : K.Bd 0 a) :
    K.Bd (-2) (delta c.i c.h a w - jump • (gen c.plus a w - gen baseG a w)) := by
  have r := qScope.regular_gen
  let block : Matrix BIndex BIndex ℂ →L[ℝ] Block := LinearMap.toContinuousLinearMap {
    toFun := fun m => m.submatrix BIndex.y BIndex.y
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let f : ℋ (ℝ → Block) := fun u => gen (c.film u) a w
  have p : K.Plot .arc f :=
    (r.plot (c.film_arc h) (h := fun _ => a)
      ⟨.const_bd ha, fun _ _ => step ha⟩).clm (K.const_bd block).modt
  have bd (u : ℋ ℝ) (hu : K.Bd 0 u) : K.Bd q (f u) := by
    have d := (r.sym ((c.film_arc h).fits u hu) (step ha) _ h.patch.box_self).val
    change K.g.Dom (qScope.gen (c.film u) a w) (K.val ^ (1*q)) at d
    have e : K.Bd q (qScope.gen (c.film u) a w) := by dominance only [d]
    simpa only [zero_add] using! (K.const_bd block).clm_apply e
  have d := p.linear bd pulse_mag.bd (by norm_num)
  have hj : K.Mag 40 jump := K.pow_mag _
  apply (((hj.bd.smul d).neg).mono (show _ ≤ -2 by price only)).congr
  evt [c.film_zero] with e
  have jg : jump * pulse = gain := by
    have : jump ≠ 0 := (Real.rpow_pos_of_pos K.pos _).ne'
    unfold pulse
    field_simp
  simp only [delta, Pi.smul_apply, Scale.pcoeff_apply]
  change _ = gain • K.pcoeff .arc f 1 - _
  rw [smul_sub, smul_smul, jg]
  simp only [f, film_plus, e, neg_sub]

lemma current : Current baseG c.plus c.S := by
  refine {
    wide := fun h => h.wide
    patch := fun h => ⟨h.center.patch, rfl, rfl, rfl, c.fit_base h.center, c.fit_plus h.center⟩
    sym := fun h => c.drift.sym h.during
    plot := fun h => c.drift.plot h.during
    evolve := ?_
  }
  intro w h a ha
  bdrew [← c.approx_delta h.center a ha] only [ha]
  exact c.drift.evolve h.during a ha

lemma bearings : Bearings c.h c.i := DeskKit.geom c.clean c.i

/-- Leading term of S. -/
def top [Cur] : Symb := c.S 0

/-- Weyl subprincipal. -/
def sub [Cur] : Symb := weyl c.S

/-- Their transport equations on short boxes. -/
lemma law (h : short w) : WeylEstimate baseG c.plus c.top c.sub w :=
  DeskKit.weyl c.current h

end Case

section Symbols
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (Z4 → E)} {a : ℝ}

lemma coarse (h : K.ASym cap a f w) : K.Sym q a f w :=
  h.cost (by rintro (_|_) <;> simp only [cap, Sum.elim_inl, Sum.elim_inr] <;> dominance only)

lemma Center.coarse (h : Center w) (hf : h.patch.Sym a f) : K.Sym q a f w :=
  (hf _ h.patch.box_self).cost (by
    rintro (i|i)
    · change K.g.Dom (K.val ^ z) (K.val ^ q)
      dominance only
    · change K.g.Dom (K.val ^ (-q)) (K.val ^ q)
      dominance only)

lemma Case.top_sym (c : Case) (h : short w) : K.Sym q 100 c.top w :=
  coarse (c.current.sym h 0 .zero)

lemma Case.sub_sym (c : Case) (h : short w) : K.Sym q 110 c.sub w :=
  coarse (c.law h).sym

end Symbols

/-! ## Following the moving radial frequency -/

/-- Spatial contact model with radial offset measured logarithmically. -/
abbrev Label := Stage × ℝ
abbrev Chart := ℝ × Label

def center : Label := (pole, 0)

def Close (s : ℝ) (p : ℋ Label) : Prop :=
  K.Bd (-s) (p - center)

/-- Working tube, centered at the pole with zero radial offset. -/
def Tube (p : ℋ Chart) : Prop :=
  Ev (p.1 ∈ interval) ∧ Close (2*l) p.2

def scalar (p : Chart) : ℝ :=
  -Real.exp (-κ*p.1 + p.2.2)

/-- Longitudinal frequency. -/
def depth [Cur] (p : Chart) : ℝ :=
  K.val ^ q * scalar p

def rawX (p : Chart) : X 4 :=
  X.cons p.1 (p.2.1.1 - Cyl.focus)

def rawXi (p : Chart) : X 3 :=
  X.cons 1 p.2.1.2

/-- Map χ: from the extended chart to actual phase space-time. -/
def enter [Cur] (p : Chart) : Z4 :=
  (rawX p, depth p • rawXi p)

lemma scalar_neg (p : Chart) : scalar p < 0 := neg_neg_of_pos (Real.exp_pos _)
lemma depth_neg [Cur] (p : Chart) : depth p < 0 :=
  mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos K.pos _) (scalar_neg p)

lemma scalar_smooth (p : Chart) : CAt ⊤ scalar p := by
  unfold scalar; est

lemma x_smooth (p : Chart) : CAt ⊤ rawX p := by unfold rawX; est
lemma xi_smooth (p : Chart) : CAt ⊤ rawXi p := by unfold rawXi; est

lemma enter_smooth [Cur] (p : Chart) : CAt ⊤ enter p := by
  unfold enter depth
  est [x_smooth p, scalar_smooth p, xi_smooth p]

lemma Close.zero (s : ℝ) : Close s center := selfdiff center

lemma Close.weaken {s s' : ℝ} {u : ℋ Label} (h : Close s u) (he : s' ≤ s) : Close s' u :=
  Scale.Bd.mono h (neg_le_neg he)

variable {p : ℋ Chart}

lemma Tube.cv (h : Tube p) : ∃ a, Cv p a := by
  obtain ⟨a, _, ht⟩ := exists_cv_mem (s := interval) isCompact_Icc h.1
  have hw : Cv p.2 center := cv_perturb cv_const h.2 (by price only)
  exact ⟨_, ht.prodMk_nhds hw⟩

lemma Tube.enter_box (h : Tube p) {s : ℝ} (hs : 2*l ≤ s) (hc : Close s p.2) :
    box s (enter p) := by
  let err : Chart → X 3 × X 3 := fun p =>
    (p.2.1.1 - Cyl.focus, scalar p • rawXi p - front p.1)
  have ec (b : Chart) : CAt ⊤ err b := by
    unfold err
    est [scalar_smooth, xi_smooth, front_smooth]
  have ez (a : ℝ) : err (a, center) = 0 := by
    simp [err, center, pole, scalar, rawXi, front, ← X.cons_smul, -neg_smul]
  obtain ⟨a, ha⟩ := h.cv
  have hd : K.Bd (-s) ((p.1, center) - p) :=
    show K.Bd _ (p.1 - p.1, center - p.2) from .prodMk
      (selfdiff _) (by simpa using Scale.Bd.neg hc)
  have hb := Patch.sym_spread (fun _ e =>
    Patch.sym_cv (cv_perturb ha e (by price only [hs])) (ec a)) hd
  have hb' : K.Bd (-s) (err p) := by simpa [ez] using hb.neg
  refine ⟨hb'.fst, hb'.snd.congr ?_⟩
  apply Ev.all
  intro
  change scalar p • rawXi p - _ = K.val ^ (-q) • (depth p • rawXi p) - front p.1
  rw [smul_smul, depth, ← mul_assoc, ← Real.rpow_add K.pos, neg_add_cancel, Real.rpow_zero, one_mul]

lemma Tube.short (h : Tube p) : short (enter p) :=
  ⟨h.enter_box le_rfl h.2, Season.direct h.1⟩

lemma Tube.scalar_sym (h : Tube p) : K.Sym 0 0 scalar p := by
  obtain ⟨a, ha⟩ := h.cv
  exact Patch.sym_cv ha (scalar_smooth a)

lemma Tube.depth_sym (h : Tube p) : K.Sym 0 q depth p :=
  ((Gauge.Sym.kconst (K.pow_mag q).bd).kmul h.scalar_sym).kmono (by price only)

lemma Tube.depth_mag (h : Tube p) : K.Mag q (depth p) := by
  obtain ⟨a, ha⟩ := h.cv
  have hs := cv_mag (ha.post (scalar_smooth a).continuousAt) (scalar_neg a).ne
  unfold depth; dominance only [hs]

lemma Tube.enter_sym (h : Tube p) : K.Sym 0 q enter p := by
  obtain ⟨a, ha⟩ := h.cv
  exact ((Patch.sym_cv ha (x_smooth a)).kmono (by price only)).prodMk
    ((h.depth_sym.ksmul (Patch.sym_cv ha (xi_smooth a))).kmono (by price only))

lemma Tube.depth_inv (h : Tube p) : K.Sym 0 (-q) (fun p => (depth p)⁻¹) p :=
  (h.depth_sym.inv (by dominance only [h.depth_mag])
    (Ev.all (depth_neg p).ne)).mono (by dominance only)

section Scaling
variable [Cur]

/-- Representative on the `ξ_v = −1` section. -/
def sectionAt (p : Chart) := FVec.testAt (X.cons p.1 0) p.2.1

lemma section_eq (p : Chart) :
    sectionAt p = ((enter p).1, (-(depth p)⁻¹) • (enter p).2) := by
  simp [sectionAt, FVec.testAt, Source.lift, enter, rawX, rawXi,
    inv_smul_smul₀ (depth_neg p).ne, ← X.cons_add]

/-- `phase` (minus the Hamiltonian on section) is also the Hamiltonian divided by depth. -/
lemma phase_eq (G : Glass) (p : Chart) :
    phase G p.1 p.2.1 = (depth p)⁻¹ • G.ham (enter p) := by
  change -G.ham (sectionAt p) = _
  rw [section_eq, G.ham_dil _ (by simpa using depth_neg p)]
  simp

/-- `angle` (spin on section) is spin at actual frequency. -/
lemma angle_eq {G : Glass} {p : Chart} (hg : G.Reg (enter p)) :
    angle G p.1 p.2.1 = G.spin (enter p) := by
  change G.spin (sectionAt p) = _
  rw [section_eq]
  exact Glass.spin_ofJet.dil₀ hg (by simpa using depth_neg p)

lemma angle_near {G : Glass} {p : Chart} (hg : G.Reg (enter p)) :
    (fun v => G.spin (enter v)) =ᶠ[𝓝 p] (fun v => angle G v.1 v.2.1) :=
  ((enter_smooth p).continuousAt.eventually hg.eventually).mono fun _ h => (angle_eq h).symm

end Scaling

/-- A single coarse derivative cost after sampling `enter`. -/
@[price_unfold] def fare := 2*q

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Tube.read (h : Tube p) {a : ℝ} {f : ℋ (Z4 → E)} (hf : K.Sym q a f (enter p)) :
    K.Sym fare a (fun p => f (enter p)) p := by
  have he : K.Wander fare (-q) enter p :=
    h.enter_sym.drift.kpay (by unfold fare; price only) (by unfold fare; price only)
  exact he.kthen hf

/-- Pull back along χ and divide by depth. -/
def leading [Cur] (f : Z4 → E) (p : Chart) : E :=
  (depth p)⁻¹ • f (enter p)

lemma Tube.leading_sym (h : Tube p) {a : ℝ} {f : ℋ (Z4 → E)} (hf : K.Sym q a f (enter p)) :
    K.Sym fare a (leading f) p :=
  ((h.depth_inv.kcost (by unfold fare; price only)).ksmul (h.read hf)).kmono (by price only)

end

lemma Tube.phase_sym (h : Tube p) {G : ℋ Glass}
    (hg : h.short.center.patch.Fits G) :
    K.Sym fare q (fun p => phase G p.1 p.2.1) p := by
  simp_rw [phase_eq]
  exact h.leading_sym (h.short.center.coarse hg.sym_ham)

/-! ## Hamiltonian change of variables -/

section
variable [Cur]

lemma moveDepth (p v : Chart) :
    Moves depth p v (depth p) (depth p * (-κ * v.1 + v.2.2)) := by
  unfold depth scalar
  have e (a w : ℝ) : Moves Real.exp a w (Real.exp a) (w * Real.exp a) :=
    (Moves.id a w).deriv (Real.hasDerivAt_exp a)
  est
  · rfl
  · ring

/-- Push a chart velocity forward by χ. -/
def lifted (p v : Chart) : Z4 :=
  (X.cons v.1 v.2.1.1,
    depth p • X.cons 0 v.2.1.2 +
    (depth p * (-κ * v.1 + v.2.2)) • rawXi p)

lemma moveEnter (p v : Chart) : Moves enter p v (enter p) (lifted p v) := by
  unfold enter lifted rawX rawXi
  est [moveDepth]
  · rfl
  · simp

/-- Spatial Hamiltonian field with a prescribed time velocity. -/
def field (τ : ℝ) (f : Z4 → ℝ) (w : Z4) : Z4 :=
  (X.cons τ (fun i => pd (.inr i) f w), fun i => -pd (.inl i.succ) f w)

/-- Vary the Stage variable at fixed time and radial offset. -/
def slice {E : Type} (f : Chart → E) (p : Chart) (u : Stage) :=
  f (p.1, u, p.2.2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma slice_pd {f : Chart → E} {p : Chart} (hf : DifferentiableAt ℝ f p) (i) :
    pd i (slice f p) p.2.1 = fderiv ℝ f p (0, axis Stage i, 0) := by
  unfold pd slice
  apply Moves.velocity
  exact ((Moves.const _ _ _).pair ((Moves.id _ _).pair (Moves.const _ _ _))).trans
    (Moves.of_diff hf)

/-- Radial derivative. -/
def radial (f : Chart → E) (p : Chart) : E :=
  fderiv ℝ f p (0, 0, 1)

/-- Derivative in the longitudinal spatial direction. -/
def lon (h : Stage → ℝ) (u : Stage) : ℝ :=
  pd (.inl 0) h u

/-- Mapped field. No homogeneity requirement on the input. -/
def direction (τ : ℝ) (g : Chart → ℝ) (p : Chart) : Chart :=
  (τ,
    drift (slice g p) p.2.1 + radial g p • axis Stage (.inl 0),
    κ * τ - lon (slice g p) p.2.1)

lemma leading_diff {f : Z4 → E} {p : Chart} (hf : DifferentiableAt ℝ f (enter p)) :
    DifferentiableAt ℝ (leading f) p :=
  ((moveDepth p 0).diff.inv (depth_neg p).ne).smul
    (hf.comp p (moveEnter p 0).diff)

lemma depth_leading (f : Z4 → E) (p : Chart) : depth p • leading f p = f (enter p) :=
  smul_inv_smul₀ (depth_neg p).ne _

lemma leading_velocity {f : Z4 → E} {p : Chart} (hf : DifferentiableAt ℝ f (enter p))
    (v : Chart) :
    fderiv ℝ f (enter p) (lifted p v) =
      depth p • (fderiv ℝ (leading f) p v + (-κ * v.1 + v.2.2) • leading f p) := by
  rw [smul_add, smul_smul]
  exact ((moveEnter p v).trans (Moves.of_diff hf)).eq
    ((moveDepth p v).smul (Moves.of_diff (leading_diff hf)))
    (.of_forall fun _ => (depth_leading _ _).symm)

/-- The χ change of coordinates carries the extended contact drift
into the Hamiltonian drift. -/
lemma field_eq {f : Z4 → ℝ} {p : Chart} (hf : DifferentiableAt ℝ f (enter p))
    (τ : ℝ) :
    lifted p (direction τ (leading f) p) = field τ f (enter p) := by
  -- We have the full gradient of the leading pullback by the chain rule
  -- (`leading_velocity`). Substitute into the definition of direction;
  -- the rest is coordinate algebra, with depth nonzero.
  have d (v : Chart) :
      fderiv ℝ (leading f) p v =
        (depth p)⁻¹ • fderiv ℝ f (enter p) (lifted p v) -
          (-κ * v.1 + v.2.2) • leading f p := by
    rw [leading_velocity hf, inv_smul_smul₀ (depth_neg p).ne, add_sub_cancel_right]
  simp only [direction, drift, lon, slice_pd (leading_diff hf), radial, d]
  rw [show slice (leading f) p p.2.1 = leading f p from rfl]
  simp only [fderiv_eq_sum, Fintype.sum_sum_type, axis_inl, axis_inr, axis_pi,
    Axes.coord_inl, Axes.coord_inr, Axes.coord_pi]
  rw [Prod.ext_iff]
  entries (defs := [lifted, field, rawXi]) [(depth_neg p).ne]

def pb (f g : Z4 → ℝ) (w : Z4) :=
  ∑ i : Fin 3, (pd (.inr i) f w * pd (.inl i.succ) g w -
    pd (.inl i.succ) f w * pd (.inr i) g w)

lemma pb_eq (f g : Z4 → ℝ) (w : Z4) :
    pb f g w = fderiv ℝ g w (field 0 f w) := by
  rw [fderiv_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_succ]
  simp [pb, field, sub_eq_add_neg, Finset.sum_add_distrib]

lemma along_eq (f : Z4 → ℝ) (x : Symb) (w : Z4) :
    along f x w = fderiv ℝ x w (field 1 f w) := by
  erw [fderiv_eq_sum x w, Fintype.sum_sum_type, Fin.sum_univ_succ]
  simp [along, field, sub_eq_add_neg, Finset.sum_add_distrib, add_assoc]

/-- Angular characteristic velocity and lifted radial velocity at time `t`. -/
def wind (t : ℝ) (v : Label) : Label :=
  (drift (phase baseG t) v.1, κ - lon (phase baseG t) v.1)

def run (p : Chart) : Chart := (1, wind p.1 p.2)

def travel (F : Chart → E) (p : Chart) : E :=
  fderiv ℝ F p (run p)

lemma run_direction {p : Chart} (dh : DifferentiableAt ℝ baseG.ham (enter p)) :
    direction 1 (leading baseG.ham) p = run p := by
  have a : Moves (fun r => (p.1, p.2.1, r)) p.2.2 1 p (0, 0, 1) := by
    est
  have hz : radial (leading baseG.ham) p = 0 :=
    (a.trans (.of_diff (leading_diff dh))).eq
      (.const _ _ (phase baseG p.1 p.2.1))
      (.of_forall fun r => (phase_eq baseG (p.1, p.2.1, r)).symm)
  rw [direction, hz, zero_smul, add_zero, mul_one,
    show slice (leading baseG.ham) p = phase baseG p.1 from
      funext fun u => (phase_eq baseG (p.1, u, p.2.2)).symm]
  rfl

lemma run_lift {p : Chart} (dh : DifferentiableAt ℝ baseG.ham (enter p)) :
    lifted p (run p) = field 1 baseG.ham (enter p) := by
  rw [← run_direction dh, field_eq dh]

lemma along_travel {p : Chart} (dh : DifferentiableAt ℝ baseG.ham (enter p)) {x : Symb}
    (dx : DifferentiableAt ℝ x (enter p)) :
    along baseG.ham x (enter p) = travel (fun p => x (enter p)) p := by
  rw [along_eq, ← run_lift dh]
  exact ((moveEnter p _).trans (.of_diff dx)).velocity.symm

lemma along_leading {p : Chart} (dh : DifferentiableAt ℝ baseG.ham (enter p)) {x : Symb}
    (dx : DifferentiableAt ℝ x (enter p)) :
    (depth p)⁻¹ • along baseG.ham x (enter p) =
      travel (leading x) p - lon (phase baseG p.1) p.2.1 • leading x p := by
  erw [along_eq, ← run_lift dh, leading_velocity dx, inv_smul_smul₀ (depth_neg p).ne]
  simp [run, wind, travel, sub_eq_add_neg]

/-- The spin Poisson term, in section variables. -/
lemma spin_field {p : Chart} (hg : baseG.Reg (enter p))
    (ds : DifferentiableAt ℝ baseG.spin (enter p))
    (da : DifferentiableAt ℝ (angle baseG p.1) p.2.1)
    {f : Z4 → ℝ} (hf : DifferentiableAt ℝ f (enter p)) :
    pb f baseG.spin (enter p) =
      fderiv ℝ (angle baseG p.1) p.2.1 (direction 0 (leading f) p).2.1 := by
  rw [pb_eq, ← field_eq hf]
  let v := direction 0 (leading f) p
  have d := ((moveEnter p v).trans (.of_diff ds)).congr (angle_near hg).symm
  have a : Moves (fun y : Label => (p.1, y)) p.2 v.2 p v :=
    (.pair (.const _ _ _) (.id _ _))
  exact (a.trans d).eq
    (((Moves.id p.2 v.2).fst).trans (.of_diff da)) (.of_forall fun _ => rfl)

end

/-! ## Traces of the transport-bracket equations

Project the leading equation to the scalar channel by the normalized trace,
taking minus imaginary part. Project the Weyl equation to scalar and spin
channels (extract scalar and skew parts), taking real parts.

This kills bare commutators with `spinBlock`. The Weyl differential
commutator `firstW` couples in derivatives of the leading term via
`real_jordan`. The spin equation will receive a kick from the scalar
leading signal, the scalar equation only from a ghost channel (negligible
once we show scalar structure).
-/

/-- Scalar and spin projections, taking real parts. -/
def realPair : Block →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => (((A 0 0).re + (A 1 1).re)/2, ((A 1 0).re - (A 0 1).re)/4)
    map_add' := fun a b => by simp [Prod.ext_iff]; entries
    map_smul' := fun a b => by simp [Prod.ext_iff]; entries }

/-- Scalar projection, taking minus imaginary part. -/
def phaseRead : Block →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => -((A 0 0).im + (A 1 1).im)/2
    map_add' := fun a b => by simp; ring
    map_smul' := fun a b => by simp; ring }

/-- Spin projection, taking minus imaginary part. -/
def ghostRead : Block →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => -((A 1 0).im - (A 0 1).im)/4
    map_add' := fun a b => by simp; ring
    map_smul' := fun a b => by simp; ring }

/-- Pure phase term, the `−i` scalar identity times the parameter. -/
def scalarRoot : ℝ →L[ℝ] Block :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => (-Complex.I * (a : ℂ)) • 1
    map_add' := fun a b => by simp [mul_add, add_smul]
    map_smul' := fun a b => by
      simp only [smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, ← smul_assoc,
        Complex.real_smul]
      congr 1
      ring }

/-- Polarization block in terms of scalar and spin. -/
def spinBlock : (ℝ × ℝ) →L[ℝ] Block :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => cx (Glass.pol a.1 a.2)
    map_add' := by intros; ext; simp [PolarCalc.pol_add, cx]
    map_smul' := by intros; ext; simp [PolarCalc.pol_smul, cx, Complex.real_smul] }

lemma read_root (x : ℝ) :
    phaseRead (scalarRoot x) = x ∧ ghostRead (scalarRoot x) = 0 := by
  simp [scalarRoot, phaseRead, ghostRead]

lemma comm_scalarRoot (b : Block) (x : ℝ) : comm b (scalarRoot x) = 0 := by
  simp [scalarRoot, comm]

lemma real_spinBlock (x) : realPair (spinBlock x) = x := by
  simp [realPair, spinBlock, cx, PolarCalc.pol_form, Prod.ext_iff]
  entries

lemma read_comm (x) (b : Block) :
    phaseRead (comm (spinBlock x) b) = 0 ∧ realPair (comm (spinBlock x) b) = 0 := by
  simp [phaseRead, realPair, spinBlock, cx, PolarCalc.pol_form, comm,
    Matrix.mul_apply, Fin.sum_univ_two, Prod.ext_iff]
  entries

/-- Scalar-spin coupling for the symmetrized product. -/
lemma real_jordan (a) (b : Block) :
    realPair ((-Complex.I / 2) • (spinBlock (0, a) * b + b * spinBlock (0, a))) =
      (4*a*ghostRead b, -a*phaseRead b) := by
  simp [realPair, spinBlock, ghostRead, phaseRead, cx, PolarCalc.pol_form,
    Matrix.mul_apply, Fin.sum_univ_two, Prod.ext_iff]
  entries

lemma real_first {G : Glass} {w : Z4} {x : Symb}
    (hg : ∀ w, G.gain w = 1) (ds : DifferentiableAt ℝ G.spin w)
    (dx : DifferentiableAt ℝ x w) :
    realPair (firstW (spinor G) x w) =
      (-4 * pb (fun w => ghostRead (x w)) G.spin w, pb (fun w => phaseRead (x w)) G.spin w) := by
  have hs (k) : pd k (spinor G) w = spinBlock (0, pd k G.spin w) := by
    rw [show spinor G = fun w => spinBlock (1, G.spin w) from
      funext fun w => by rw [← hg w]; rfl]
    exact (((Moves.const _ _ _).pair (Moves.of_diff ds)).map spinBlock).velocity
  have ht (P : Block →L[ℝ] ℝ) (k) :
      pd k (fun w => P (x w)) w = P (pd k x w) :=
    ((Moves.of_diff dx).map P).velocity
  simp only [firstW, Pi.smul_apply, Pi.sub_apply, poisson, hs,
    ← Finset.sum_sub_distrib, Finset.smul_sum, map_sum, pb, ht]
  rw [Finset.mul_sum, prod_mk_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have swap (a b c d : Block) : a-b-(c-d) = (a+d)-(b+c) := by abel
  rw [swap, smul_sub, map_sub, real_jordan, real_jordan]
  simp [Prod.ext_iff]
  entries

namespace Case
variable (c : Case)
section
variable [Cur]

/-- Leading unknown on Chart. -/
def principal : Chart → Block := leading c.top

/-- Scalar phase signal we'd like `principal` to correspond to. -/
def signal : Chart → ℝ := fun p => phaseRead (c.principal p)

/-- Leakage channel for `principal`. -/
def ghost : Chart → ℝ := fun p => ghostRead (c.principal p)

/-- Scalar and spin projected Weyl terms. -/
def pair : Chart → ℝ × ℝ := fun p => realPair (c.sub (enter p))

-- Source terms (finite differences of phase, spin, gain respectively).

def send (t : ℝ) : Stage → ℝ := jump • (phase c.plus t - phase baseG t)

def turn (t : ℝ) : Stage → ℝ := jump • (angle c.plus t - angle baseG t)

def sound (t : ℝ) : ℝ := -scaleZ (scaleCoeff c.h) (t + earlyTime c.i)

end

variable {p : ℋ Chart}

lemma principal_sym (h : Tube p) : K.Sym fare 100 c.principal p :=
  h.leading_sym (c.top_sym h.short)

lemma signal_sym (h : Tube p) : K.Sym fare 100 c.signal p :=
  (c.principal_sym h).clm phaseRead

lemma ghost_sym (h : Tube p) : K.Sym fare 100 c.ghost p :=
  (c.principal_sym h).clm ghostRead

lemma pair_sym (h : Tube p) : K.Sym fare 110 c.pair p :=
  (h.read (c.sub_sym h.short)).clm realPair

/-- Generator term in the leading equation. -/
def oscillate (a b : ℝ) (x : Block) : Block :=
  a • x + comm (spinBlock (1, b)) x

def slope [Cur] (t : ℝ) (u : Stage) := lon (phase baseG t) u

lemma leading_law (h : Tube p) : K.Bd (-1.9)
    (travel c.principal p -
      (oscillate (slope p.1 p.2.1) (angle baseG p.1 p.2.1) (c.principal p) +
        scalarRoot (c.send p.1 p.2.1))) := by
  have w := (c.law h.short).phase
  have e := ((h.depth_mag.inv).bd.smul w).mono (show _ ≤ -1.9 by price only)
  have hc := c.fit_base h.short.center
  apply e.congr
  evt [hc.reg, c.bearings.gain, (c.top_sym h.short).uc.diff le_top] with reg gain dx
  change baseG.Reg (enter p) at reg
  have ds : spinor baseG (enter p) = spinBlock (1, angle baseG p.1 p.2.1) := by
    rw [angle_eq reg, ← (gain (enter p)).1]
    rfl
  have dp :
      (depth p)⁻¹ • Packet.root (Fin 2) (jump • (c.plus.ham - baseG.ham)) (enter p) =
      scalarRoot (c.send p.1 p.2.1) := by
    change (depth p)⁻¹ • scalarRoot (jump • (c.plus.ham (enter p) - baseG.ham (enter p))) = _
    simp only [send, Pi.smul_apply, Pi.sub_apply, phase_eq]
    rw [← map_smul, smul_comm, smul_sub]
  rw [smul_sub, along_leading reg.clear.ham_diff dx, smul_add, dp, ds,
    sub_sub, ← add_assoc, oscillate]
  congr 3
  simp [comm, principal, leading, smul_sub]

end Case

lemma write {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a : ℝ} {f : ℋ E} (h : K.Bd a f) (L : E →L[ℝ] F) :
    K.Bd a (L f) :=
  ((K.const_bd L).clm_apply h).mono (zero_add a).le

lemma travel_clm [Cur] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : Chart → E} {p : Chart}
    (hf : DifferentiableAt ℝ f p) :
    L (travel f p) = travel (fun p => L (f p)) p :=
  ((Moves.of_diff hf).map L).velocity.symm

namespace Case
variable (c : Case)

lemma signal_law (h : Tube p) :
    K.Bd (-1.9) (travel c.signal p - (slope p.1 p.2.1 * c.signal p + c.send p.1 p.2.1)) := by
  apply (write (c.leading_law h) phaseRead).congr
  evt [(c.principal_sym h).uc.diff le_top] with hd
  rw [map_sub, travel_clm _ hd, map_add, (read_root _).1, oscillate, map_add, map_smul,
    (read_comm ..).1, add_zero]
  rfl

/-- Poisson coupling with spin, written in extended coordinates. -/
def exchange [Cur] (F : Chart → ℝ) (t : ℝ) : ℝ :=
  fderiv ℝ (angle baseG t) pole (direction 0 F (t, center)).2.1

lemma pole_tube {t : ℋ ℝ} (ht : Ev (t ∈ interval)) : Tube (t, center) :=
  ⟨ht, Close.zero _⟩

/-- Weyl projections at chart center. A commutator with the leading term
still remains, as does ghost leakage; both will become negligible. -/
lemma pair_law (ht : Ev (t ∈ interval)) :
    ∃ b : ℋ Block, K.Bd 0.1 b ∧
      K.Bd (-1.9) (travel c.pair (t, center) -
        (realPair (comm b (c.top (enter (t, center)))) +
          (-4 * exchange c.ghost t, exchange c.signal t) +
          (c.sound t, c.turn t pole))) := by
  let p : ℋ Chart := (t, center)
  have h : Tube p := pole_tube ht
  have w := h.short
  have hc := c.fit_base w.center
  obtain ⟨b, hb, sub⟩ := (c.law w).sub
  refine ⟨b, hb, (write sub realPair).congr ?_⟩
  have ds := (w.center.coarse hc.sym_spin).uc.diff le_top
  have da := (c.bearings.bounded ht (selfdiff pole)).2.uc.diff le_rfl
  evt [hc.reg, (c.fit_plus w.center).reg, (c.top_sym w).uc.diff le_top,
    (c.sub_sym w).uc.diff le_top, c.bearings.gain, ds, da] with reg rp dx dy gain ds da
  change baseG.Reg (enter p) at reg
  change c.plus.Reg (enter p) at rp
  have dy' : DifferentiableAt ℝ (fun p => c.sub (enter p)) p := dy.comp p (moveEnter p 0).diff
  rw [along_travel reg.clear.ham_diff dy, map_sub, travel_clm _ dy', map_add,
    map_add, map_add, real_first (fun w => (gain w).1) ds dx]
  -- Poisson terms in extended variables.
  have ex (P : Block →L[ℝ] ℝ) :
      pb (fun w => P (c.top w)) baseG.spin (enter p) =
      exchange (fun p => P (c.principal p)) t := by
    have df : DifferentiableAt ℝ (fun w => P (c.top w)) (enter p) :=
      P.differentiableAt.comp _ dx
    rw [spin_field reg ds da df,
      show leading (fun w => P (c.top w)) = fun p => P (c.principal p) from
        funext fun p => (map_smul P _ _).symm]
    rfl
  -- Finite difference source agrees in projections.
  have sb (G : Glass) :
      spinor G (enter p) = spinBlock (G.gain (enter p), G.spin (enter p)) := rfl
  have v :
      realPair (jump • (spinor c.plus (enter p) - spinor baseG (enter p))) =
        (c.sound t, c.turn t pole) := by
    rw [sb, sb, ← map_sub, ← map_smul, real_spinBlock,
      ← angle_eq reg, ← angle_eq rp, (gain (enter p)).1]
    exact Prod.ext (gain (enter p)).2 rfl
  rw [ex, ex, v, sb, (read_comm ..).2, zero_add]
  rfl

end Case

/-! ## Reading the two resets on the time faces

Renew (= upgrade the derivative estimates using a good value bound)
on each face, comparing leading terms. To compare Weyl terms we'll use
that this allows applying two derivatives and computing the correction
from left to Weyl.
-/

def freeze (a : ℝ) (w : Z4) : Z4 :=
  (X.cons a (X.tail w.1), w.2)

lemma frozen {a : ℝ} {w : Z4} (h : w.1 0 = a) : freeze a w = w := by
  simp [freeze, ← h]

lemma Center.freeze (h : Center w) (t : ℋ ℝ) : Center (freeze t w) :=
  ⟨h.tail, h.dir, h.freq⟩

/-- One time face. At time `t`, in a box of width exponent `d`, we can
compare with the reset at epoch `k` to exponent `m`. -/
structure Edge (c : Case) where
  t : ℝ
  mem : t ∈ interval
  d : ℝ
  narrow : 2*l ≤ d
  wide : d ≤ q
  k : ℋ ℤ
  m : ℝ
  test {w : ℋ Z4} : box d w → Ev (w.1 0 = t) → ∀ a : ℋ ℝ, K.Bd 0 a →
    K.Bd m (c.S a w - reset q k (linLowLF c.h) a (freeze 0 w))

lemma left_mem : -Δ ∈ interval := ⟨le_rfl, neg_nonpos.mpr Δ_pos.le⟩
lemma right_mem : 0 ∈ interval := ⟨left_mem.2, le_rfl⟩

def Case.left (c : Case) : Edge c where
  t := -Δ
  mem := left_mem
  d := 2*l
  narrow := le_rfl
  wide := by price only
  k := c.i - 1
  m := -2
  test := c.drift.start

def Case.right (c : Case) : Edge c where
  t := 0
  mem := right_mem
  d := j
  narrow := by price only
  wide := by price only
  k := c.i
  m := -0.432
  test hw ht a ha := (c.drift.finish hw ht a ha).congr (ht.mono fun he => by rw [frozen he])

namespace Edge
variable {c : Case} (e : Edge c)

section
variable [Cur]

def change := printChange e.k (linLowLF c.h)

def bias := 4 * printBias e.k (linLowLF c.h)

/-- Phase symbol in the reset; see `Cell.lead`. -/
def phi := baseG.phase e.change

/-- Left subprincipal in the reset, including the bias. -/
def left (w : Z4) : Block :=
  cx (baseG.subLeft e.change w + e.bias • 1)

/-- Section phase in the reset. -/
def signal (u : Stage) : ℝ :=
  -e.phi (FVec.testAt 0 u)

end

/-- Physical frequency face (time input ignored). -/
def Cell (w : ℋ Z4) : Prop :=
  box e.d (freeze e.t w)

variable {e}

lemma Cell.short (h : e.Cell w) : short (freeze e.t w) :=
  ⟨⟨h.1.mono (neg_le_neg e.narrow), h.2.mono (neg_le_neg e.narrow)⟩,
    Season.direct (Ev.all e.mem)⟩

lemma Cell.center (h : e.Cell w) : Center (freeze 0 w) :=
  h.short.center.freeze 0

lemma Cell.near (h : e.Cell w) {y : ℋ Z4} (hy : K.Bd (-q) (y - w)) : e.Cell y := by
  have hx := write hy.fst (X.tailL 3)
  have hx' : K.Bd (-e.d) (X.tail y.1 - X.tail w.1) := hx.mono (neg_le_neg e.wide)
  have hf : K.Bd (-e.d) (K.val ^ (-q) • (y.2 - w.2)) :=
    ((K.pow_mag _).bd.smul hy.snd).mono (by price only [e.wide])
  change K.Bd _ (X.tail y.1) ∧ K.Bd _ (K.val ^ (-q) • y.2 - front e.t)
  obtain ⟨h0, h1⟩ : K.Bd (-e.d) (X.tail w.1) ∧
    K.Bd (-e.d) (K.val ^ (-q) • w.2 - front e.t) := h
  exact ⟨by simpa using hx'.add h0, by simpa [smul_sub] using hf.add h1⟩

lemma Cell.est (h : e.Cell w) : ResetEst q h.center.patch := by
  apply ResetKit.est (.inr rfl) _ le_rfl (c.fit_base _)
  change K.Bd _ (X.cons 0 (X.tail w.1))
  est [show K.Bd (-2*l) (X.tail w.1) from h.center.tail,
    show K.Bd (-2*l) (show ℝ from 0) from .zero]

lemma Cell.lead (h : e.Cell w) :
    h.center.patch.TwoTerm 2 (reset q e.k (linLowLF c.h))
      (fun w => scalarRoot (e.phi w)) e.left :=
  h.est.lead _ (PrintKit.clean_dir c.clean)

lemma Cell.phi_sym (h : e.Cell w) : K.Sym q 2 e.phi (freeze 0 w) := by
  have a := h.center.coarse (h.est.sym e.k (PrintKit.clean_dir c.clean) (Case.step .zero))
  have b := h.center.coarse (h.lead.error .zero)
  have c : K.Sym q 2 (fun w => scalarRoot (e.phi w)) (freeze 0 w) := by
    have b := b.kmono (show 2 - 0.79*q ≤ 2 by price only)
    simpa only [Pi.sub_apply, sub_sub_cancel] using a.sub b
  simpa only [read_root] using c.clm phaseRead

lemma Cell.left_bd (h : e.Cell w) :
    K.Bd e.m (K.pcoeff .arc c.S 1 (freeze e.t w) - e.left (freeze 0 w)) := by
  have hr := (h.lead.one _ h.center.patch.box_self) e.m
  simp only [Scale.pcoeff_apply]
  have hd : K.Bd e.m
      (K.pcoeff .arc (fun a => c.S a (freeze e.t w)) 1 -
        K.pcoeff .arc (fun a => reset q e.k (linLowLF c.h) a (freeze 0 w)) 1) := by
    apply Scale.pcoeff_sub_bd
    exact fun a ha => e.test h (Ev.all rfl) a ha
  exact (hd.add hr).congr (Ev.all (sub_add_sub_cancel _ _ _))

/-- Time-frozen discrepancy of leading terms. -/
def error [Cur] (e : Edge c) (y : Z4) :=
  c.top (freeze e.t y) - scalarRoot (e.phi (freeze 0 y))

open scoped SymbolEst.Linear in
/-- Still small with derivatives. -/
lemma Cell.renewed (h : e.Cell w) : K.Sym q e.m e.error w := by
  have go (a : ℝ) (y : ℋ Z4) : K.Wander q (-q) (freeze a) y := by
    unfold freeze
    est
  refine K.renew_ball (a := 100) fun y hy => ?_
  have j := h.near hy
  refine ⟨((go _ _).kthen (c.top_sym j.short)).sub ?_, ?_⟩
  · exact (((go _ _).kthen j.phi_sym).clm scalarRoot).kmono (by norm_num)
  · exact ((e.test j (Ev.all rfl) 0 .zero).add
      (j.lead.zero _ j.center.patch.box_self e.m)).congr (Ev.all (sub_add_sub_cancel _ _ _))

variable {v : ℋ Label}

lemma tube (hv : Close e.d v) : Tube (e.t, v) :=
  ⟨Ev.all e.mem, hv.weaken e.narrow⟩

lemma cell (hv : Close e.d v) : e.Cell (enter (e.t, v)) :=
  (tube hv).enter_box e.narrow hv

lemma reset_at [Cur] (p : Chart) :
    FVec.testAt 0 p.2.1 =
      ((freeze 0 (enter p)).1, (-(depth p)⁻¹) • (freeze 0 (enter p)).2) := by
  simp [FVec.testAt, Source.lift, freeze, enter, rawX, rawXi,
    inv_smul_smul₀ (depth_neg p).ne]

open scoped SymbolEst.Linear in
/-- Principal versus reset on this face, after pulling to chart and dividing by depth.
The corresponding reset term is constant in radial offset, by homogeneity. -/
lemma principal (hv : Close e.d v) :
    K.Sym fare e.m (fun v : Label => c.principal (e.t, v) - scalarRoot (e.signal v.1)) v := by
  have lead := (tube hv).leading_sym (cell hv).renewed
  have h0 : K.Wander fare (-fare) (fun v => (e.t, v)) v := by est
  apply (h0.kthen lead).congr
  apply Ev.all
  intro
  refine .of_forall fun v => ?_
  have p : 0 < -(depth (e.t, v))⁻¹ := by simpa using depth_neg (e.t, v)
  dsimp only
  rw [leading, error, smul_sub, ← map_smul, signal,
    reset_at (e.t, v), phi, Glass.phase_dil _ _ _ p, neg_mul, neg_neg]
  rfl

lemma signal_sym (hv : Close e.d v) :
    K.Sym fare e.m (fun v : Label => c.signal (e.t, v) - e.signal v.1) v := by
  simpa only [map_sub, read_root] using! (principal hv).clm phaseRead

lemma freeze_move (a : ℝ) (y v : Z4) (h : v.1 0 = 0) :
    Moves (freeze a) y v (freeze a y) v := by
  unfold freeze
  est
  · rfl
  · exact frozen h

lemma freeze_sub {f : Symb} {g : Z4 → ℝ} {a : ℝ} {y v : Z4}
    (hf : DifferentiableAt ℝ f (freeze a y)) (hg : DifferentiableAt ℝ g (freeze 0 y))
    (h : v.1 0 = 0) :
    Moves (fun y => f (freeze a y) - scalarRoot (g (freeze 0 y))) y v
      (f (freeze a y) - scalarRoot (g (freeze 0 y)))
      (fderiv ℝ f (freeze a y) v - scalarRoot (fderiv ℝ g (freeze 0 y) v)) :=
  ((freeze_move _ _ _ h).trans (.of_diff hf)).sub
    (((freeze_move _ _ _ h).trans (.of_diff hg)).map scalarRoot)

lemma freeze_mixed {f : Symb} {g : Z4 → ℝ} {a : ℝ} {y : Z4}
    (hf : CAt 2 f (freeze a y)) (hg : CAt 2 g (freeze 0 y))
    (i : Fin 3) :
    pd (.inl i.succ) (pd (.inr i) (fun y => f (freeze a y) - scalarRoot (g (freeze 0 y)))) y =
      pd (.inl i.succ) (pd (.inr i) f) (freeze a y) -
        scalarRoot (pd (.inl i.succ) (pd (.inr i) g) (freeze 0 y)) := by
  have a := freeze_sub ((hf.pd (.inr i) le_rfl).diff le_rfl)
    ((hg.pd (.inr i) le_rfl).diff le_rfl) (v := axis Z4 (.inl i.succ)) (by simp [Ne.symm])
  refine (a.congr ?_).velocity
  have c (b : ℝ) := (freeze_move b y 0 rfl).diff.continuousAt
  have h : ((2 : ℕ∞) : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := by simp
  filter_upwards [(c _).eventually (hf.eventually h), (c _).eventually (hg.eventually h)]
    with y hf hg
  exact (freeze_sub (CAt.diff hf (by norm_num)) (CAt.diff hg (by norm_num)) rfl).velocity

/-- Cross term of transport candidate versus cross term of reset.
A mixed derivative is tangential, so we can use `Cell.renewed`. -/
lemma Cell.cross_bd (h : e.Cell w) :
    K.Bd (e.m + fare)
      (crossTerm c.top (freeze e.t w) -
        ((cross e.phi (freeze 0 w)) / 2) • (1 : Block)) := by
  have b : K.Bd (e.m + fare) (crossTerm e.error w) := by
    have f (i : Fin 3) :=
      ((h.renewed.kpd (.inr i)).kpd (.inl i.succ)).kval
    unfold crossTerm
    est
    norm_num
  apply b.congr
  evt [(c.top_sym h.short).uc 2 le_top, h.phi_sym.uc 2 le_top] with hf hg
  unfold error
  simp only [crossTerm, freeze_mixed hf hg,
    Finset.sum_sub_distrib, ← map_sum, smul_sub, cross]
  congr 1
  suffices ∀ b : ℝ, (Complex.I / 2) • scalarRoot b = (b / 2) • 1 from this _
  intro b
  change (Complex.I / 2) • ((-Complex.I * (b : ℂ)) • (1 : Block)) = _
  rw [smul_smul, ← Complex.coe_smul]
  congr 1
  push_cast
  linear_combination -(b : ℂ) / 2 * Complex.I_sq

lemma Cell.weyl_bd (h : e.Cell w) :
    K.Bd (e.m + fare)
      (c.sub (freeze e.t w) - cx (baseG.sub e.change (freeze 0 w) + e.bias • 1)) := by
  apply ((h.left_bd.mono (by price only)).add h.cross_bd).congr
  apply Ev.all
  intro
  rw [sub_add_sub_comm]
  congr 1
  rw [Glass.sub, add_right_comm]
  suffices ∀ m : Matrix (Fin 2) (Fin 2) ℝ, ∀ a : ℝ, cx m + a • 1 = cx (m + a • 1) from this _ _
  intro m a
  ext i j
  by_cases h : i = j <;> simp [cx, Matrix.one_apply, h, Complex.real_smul]

variable (e)

/-- Scalar and spin in the reset. -/
def pair [Cur] : ℝ × ℝ :=
  let z := baseG.sub e.change (FVec.testAt 0 pole)
  (z 0 0 + e.bias, z 1 0 / 2)

/-- Compare Weyl projections. Here we also use homogeneity of the Weyl reset,
and its polarization structure. -/
lemma pair_bd : K.Bd (e.m + fare) (c.pair (e.t, center) - e.pair) := by
  have h := cell (Close.zero e.d)
  apply (write h.weyl_bd realPair).congr
  evt [(c.fit_base h.center).reg] with reg
  change baseG.Reg (freeze 0 (enter (e.t, center))) at reg
  have d := reg.sub_dil e.change (show 0 < -(depth (e.t, center))⁻¹ by
    simpa using depth_neg (e.t, center))
  obtain ⟨a, b, hp⟩ := reg.sub_pol e.change
  have at_pole : FVec.testAt 0 pole = _ := reset_at (e.t, center)
  rw [map_sub]
  congr 1
  simp [-neg_smul, pair, at_pole, d, hp, cx, realPair, PolarCalc.pol_form, Prod.ext_iff]
  entries

end Edge

/-! ## Value propagation for the principal part

For the projection argument we need the principal symbol to remain in
the scalar channel throughout the flight, not just at its endpoints,
to the precision of interest. We also need it to have the right degree
of homogeneity. Neither is automatic for a solution given by estimates
in a small tube.

We propagate both facts at the value level. Then we use renewal before
projecting to low jets. The following elementary maximum principle avoids
discussing existence domains for the characteristics. Only differing radial
offsets are coupled; the same velocity works at both offsets.
-/

namespace Barrier

/-- We maximize the norm multiplied by this factor, on balls shrinking
at the same exponential rate. -/
def weight (L t : ℝ) := Real.exp (-L*t)

def cone (L r : ℝ) : Set Chart :=
  {p | p.1 ∈ interval ∧ ‖p.2 - center‖ ≤ r * weight L p.1}

lemma compact {L r : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ r) : IsCompact (cone L r) := by
  have h : IsCompact interval := isCompact_Icc
  apply (h.prod (isCompact_closedBall center (r * weight L (-Δ)))).of_isClosed_subset
  · exact (h.isClosed.preimage continuous_fst).inter (isClosed_le
      ((continuous_snd.sub continuous_const).norm)
      (continuous_const.mul (continuous_const.mul continuous_fst).rexp))
  · intro p hp
    exact ⟨hp.1, Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm]
      exact hp.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hp.1.1 (by simpa))) hr))⟩

lemma growth (L t s : ℝ) : weight L t * (L*s + 1) ≤ weight L (t-s) := by
  unfold weight
  rw [show -L*(t-s) = -L*t + L*s by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le

lemma earlier {L r : ℝ} {p : Chart} (hr : 0 ≤ r) (hp : p ∈ cone L r) (ht : -Δ < p.1)
    {v : Label} (hv : ‖v‖ ≤ L * (r * weight L p.1)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), p - s • ((1, v) : Chart) ∈ cone L r := by
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr ht)] with s hs
  have hs0 := hs.1
  simp only [cone, Set.mem_ofPred_eq, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_one,
    Prod.snd_sub, Prod.smul_snd]
  refine ⟨⟨by linarith only [hs.2], (sub_le_self _ hs0.le).trans hp.1.2⟩, ?_⟩
  rw [sub_right_comm]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg hs0.le]
  calc
    _ ≤ r * weight L p.1 + s * (L * (r * weight L p.1)) :=
      add_le_add hp.2 (mul_le_mul_of_nonneg_left hv hs0.le)
    _ = r * (weight L p.1 * (L*s + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (growth ..) hr

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a weighted peak is after the initial time, the travel derivative is large there.
A one-sided argument since the peak could be on the cone boundary. -/
lemma peak [Cur] {L r : ℝ} {f : Chart → E} {p : Chart}
    (hm : IsMaxOn (fun p => ‖f p‖ * weight L p.1) (cone L r) p)
    (hr : 0 ≤ r) (hp : p ∈ cone L r) (ht : -Δ < p.1)
    (hv : ‖wind p.1 p.2‖ ≤ L * (r * weight L p.1))
    (df : DifferentiableAt ℝ f p) :
    L * ‖f p‖ ≤ ‖travel f p‖ := by
  let q (s : ℝ) := p - s • run p
  have qlim : Tendsto q (𝓝[>] 0) (𝓝 p) := by
    have t : Tendsto (fun s => s) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := p)).sub (t.smul_const (run p))
  have lim : Tendsto (fun s => s⁻¹ • (f (q s) - f p)) (𝓝[>] 0) (𝓝 (-travel f p)) := by
    simpa only [inv_inv, smul_neg, ← sub_eq_add_neg, map_neg] using!
      df.hasFDerivAt.lim (-run p) (tendsto_norm_atTop_atTop.comp tendsto_inv_nhdsGT_zero)
  rw [← norm_neg (travel _ _)]
  apply le_of_tendsto_of_tendsto
    ((df.continuousAt.tendsto.comp qlim).norm.const_mul L) lim.norm
  -- Back up to q(s) inside the cone. Then
  -- s L ‖f (q s)‖ ≤ ‖f p‖ - ‖f (q s)‖ ≤ ‖f (q s) - f p‖.
  filter_upwards [earlier hr hp ht hv, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
  have hm : ‖f (q s)‖ * weight L (p.1 - s) ≤ ‖f p‖ * weight L p.1 := by
    simpa only [Set.mem_ofPred_eq, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_one] using! hm hs
  have hc : ‖f (q s)‖ * (L*s + 1) ≤ ‖f p‖ := by
    apply le_of_mul_le_mul_right _ (show 0 < weight L p.1 from Real.exp_pos _)
    rw [mul_assoc, mul_comm (L*s + 1)]
    exact (mul_le_mul_of_nonneg_left (growth ..) (norm_nonneg _)).trans hm
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le), le_inv_mul_iff₀ hs0, norm_sub_rev]
  apply le_trans _ (norm_sub_norm_le (f p) (f (q s)))
  rw [Function.comp_apply]
  linarith only [hc]

/-- A diverging rate still giving weights of subpower size. -/
def rate [Cur] : ℝ := Real.log (Real.log K.val) / Δ

lemma rate_inf : Tendsto (@rate _) curU atTop :=
  (Real.tendsto_log_atTop.comp K.log_tendsto).atTop_div_const Δ_pos

lemma rate_nonneg : Ev (0 ≤ rate) := rate_inf.eventually (eventually_ge_atTop _)

lemma weight_one {t : ℋ ℝ} (ht : Ev (t ∈ interval)) : Ev (1 ≤ weight rate t) := by
  evt [ht, rate_nonneg] with h hn
  exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hn) h.2)

lemma weight_mag {t : ℋ ℝ} (ht : Ev (t ∈ interval)) : K.Mag 0 (weight rate t) := by
  have hi : Ev (weight rate t ≤ Real.log K.val) := by
    evt [ht, rate_nonneg] with h hn
    have e := mul_le_mul_of_nonpos_left h.1 (neg_nonpos.mpr hn)
    rw [neg_mul_neg, rate, div_mul_cancel₀ _ Δ_pos.ne'] at e
    exact (Real.exp_le_exp.mpr e).trans (Real.exp_log (Real.log_pos K.one_lt)).le
  have h0 : Ev (0 ≤ weight rate t) := Ev.all (Real.exp_pos _).le
  dominance only [weight_one ht, h0, hi, K.log_mag]

lemma rate_large : ¬ ordinary.Dom rate 1 := by
  rintro ⟨c, hc⟩
  have hlo : Ev (c < rate) := rate_inf.eventually (eventually_gt_atTop _)
  simpa using Ev.const_iff.mp (show Ev False by
    evt [hc, hlo] with hh hl
    simpa using not_le.mpr hl ((le_abs_self _).trans (by simpa using hh)))

/-- Propagation by maximum principle: wind nearly fixes the center, leading ODE
coefficient bounded, source and initial data bounded in powers ⇒ same power bound
throughout the tube. -/
lemma propagate {f : ℋ (Chart → E)} {a : ℝ}
    (hw : ∀ p : ℋ Chart, Tube p →
      ordinary.Dom (wind p.1 p.2) (K.val ^ (-(2*l)) + ‖p.2 - center‖))
    (hf : ∀ p : ℋ Chart, Tube p → Ev (DifferentiableAt ℝ f p))
    (hf' : ∀ p : ℋ Chart, Tube p →
      ∃ g : ℋ E, ordinary.Dom g ‖f p‖ ∧ K.Bd a (travel f p - g))
    (left : ∀ v : ℋ Label, Close (2*l) v → K.Bd a (f (-Δ, v)))
    (hp : Tube p) :
    K.Bd a (f p) := by
  -- Choose an internal cone containing p and lying in the tube.
  let r : ℋ ℝ := K.val ^ (-(2*l)) + ‖p.2 - center‖
  have rbd : K.Bd (-(2*l)) r := (K.pow_mag _).bd.add (Scale.Bd.norm hp.2)
  have big : Ev (K.val ^ (-(2*l)) ≤ r) :=
    Ev.all (le_add_of_nonneg_right (norm_nonneg _))
  have hr : Ev (0 ≤ r) := big.mono fun h => (Real.rpow_pos_of_pos K.pos _).le.trans h
  have self : Ev (p ∈ cone rate r) := by
    evt [hp.1, weight_one hp.1, hr] with h w r0
    exact ⟨h, le_trans (le_add_of_nonneg_left (Real.rpow_pos_of_pos K.pos _).le)
      (le_mul_of_one_le_right r0 w)⟩
  have inside (x : ℋ Chart) (hx : Ev (x ∈ cone rate r)) : Tube x := by
    have ht : Ev (x.1 ∈ interval) := hx.mono fun h => h.1
    have hy : Ev (‖x.2 - center‖ ≤ r * weight rate x.1) := hx.mono fun h => h.2
    refine ⟨ht, ?_⟩
    unfold Close
    dominance only [hy, rbd, weight_mag ht]
  -- Take a weighted peak there. As weight is subpower and ≥ 1 it suffices to
  -- estimate f at this peak.
  have hc : Ev (ContinuousOn (fun x => ‖f x‖ * weight rate x.1) (cone rate r)) := by
    unfold ContinuousOn; rw [Ev.forall_iff]
    intro x
    rw [Ev.imp_iff]
    intro hx
    evt [hf x (inside x hx)] with hd
    exact (hd.continuousAt.norm.mul
      (continuousAt_const.mul continuous_fst.continuousAt).rexp).continuousWithinAt
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp
    (show Ev (∃ x ∈ cone rate r, IsMaxOn (fun x => ‖f x‖ * weight rate x.1) (cone rate r) x) by
      evt [self, hr, hc, rate_nonneg] with self hr hc hl
      exact (compact hl hr).exists_isMaxOn ⟨_, self⟩ hc)
  obtain ⟨hx, max⟩ := Ev.and_iff.mp hx
  have tx := inside x hx
  suffices peakBd : K.Bd a (f x) by
    have hi : Ev (‖f p‖ * weight rate p.1 ≤ ‖f x‖ * weight rate x.1) := by
      evt [max, self]
      exact max self
    have h0 : Ev (0 ≤ weight rate p.1) := Ev.all (Real.exp_pos _).le
    dominance only [hi, h0, weight_mag hp.1, peakBd, weight_mag tx.1]
  by_cases ht : Ev (x.1 = -Δ)
  · exact (left _ tx.2).congr (ht.mono fun h => by rw [← h])
  -- If peak after initial time, travel rate there beats bounded ODE coefficients;
  -- thus the source controls the peak.
  have hyl : Ev (‖x.2 - center‖ ≤ r * weight rate x.1) := hx.mono fun h => h.2
  have hv : Ev (‖wind x.1 x.2‖ ≤ rate * (r * weight rate x.1)) := by
    have h0 : Ev (0 ≤ weight rate x.1) := Ev.all (Real.exp_pos _).le
    dominance only [rate_large, rate_nonneg, hw x tx, big, hr, weight_one tx.1, h0, hyl]
  have hl : Ev (rate * ‖f x‖ ≤ ‖travel f x‖) := by
    evt [hr, hx, max, hv, hf x tx, Ev.not_iff.mpr ht] with hr hx max hv df ne
    exact peak max hr hx (lt_of_le_of_ne hx.1.1 (Ne.symm ne)) hv df
  obtain ⟨g, hg, e⟩ := hf' x tx
  dominance only [hl, hg, e, rate_nonneg, rate_large]

end Barrier

/-! ### Applying the principle -/

/-- The two components of the wind that are linear in phase. -/
def both (g : Stage → ℝ) (u : Stage) : Label :=
  (drift g u, -lon g u)

lemma both_sub {g h : Stage → ℝ} {u : Stage}
    (dg : DifferentiableAt ℝ g u) (dh : DifferentiableAt ℝ h u) :
    both (g - h) u = both g u - both h u := by
  have he (i) : pd i (g - h) u = pd i g u - pd i h u :=
    ((Moves.of_diff dg).sub (Moves.of_diff dh)).velocity
  simp only [both, drift, lon, Pi.sub_apply, he, Prod.ext_iff]
  entries

lemma both_sym {u : ℋ Stage} {G : Gauge} {d b : ℋ ℝ} {n : ℕ∞} {g : ℋ (Stage → ℝ)}
    (hu : G.Dom u 1) (hd : G.Dom (show ℝ from 1) d)
    (hg : G.Sym (n+1) g u (fun _ => d) b) :
    G.Sym n (both g) u (fun _ => d) (b*d) := by
  unfold both
  dsimp only [drift, lon]
  have hy : G.Sym n (fun y => y.2) u (fun _ => d) 1 :=
    (show G.Sym n (fun y => y.2) u (fun _ => 1) 1 by clear hd; est).cost fun _ => hd
  est

namespace Case
open scoped EO
variable (c : Case)
include c

variable {u : ℋ Stage}

/-- The wind almost vanishes at center, by alignment. -/
lemma pole_wind (ht : Ev (t ∈ interval)) : K.Bd (-200) (wind t center) := by
  obtain ⟨H, σ, e, _, align⟩ := c.bearings.host ht
  have dg := (c.bearings.bounded ht (selfdiff pole)).1.uc.diff (by decide)
  have a := (both_sym (n := 0) (.const pole) .refl (e.lower (by enat_omega))).val
  simp only [mul_one] at a
  apply (Scale.Bd.of_dom a).congr
  evt [align, dg]
  rw [both_sub dg (align.1.reg.diff (by enat_omega))]
  simp only [both, wind, center, lon, align.1.drift_zero, align.1.vert, DeskKit.k_eq, Prod.ext_iff]
  entries

omit c in
lemma core (h : Tube p) : K.Bd (-2*l) (p.2.1 - pole) := by
  rw [neg_mul]
  exact Scale.Bd.fst h.2

lemma wind_dom (p : ℋ Chart) (h : Tube p) :
    ordinary.Dom (wind p.1 p.2) (K.val ^ (-(2*l)) + ‖p.2 - center‖) := by
  let windy : ℋ (Stage → Label) := both (phase baseG p.1)
  have hd : ordinary.Dom (windy p.2.1 - windy pole) (1 * ‖p.2.1 - pole‖) := by
    refine Gauge.dom_segment fun u hu => ?_
    have d : Ev (‖u-pole‖ ≤ ‖p.2.1-pole‖) := by
      evt [hu]
      simpa only [Metric.mem_closedBall, dist_comm pole, dist_eq_norm]
        using segment_subset_closedBall_left pole p.2.1 hu
    have b : K.Bd (-2*l) (u-pole) := by dominance only [d, core h]
    have s := both_sym (n := 1) (cv_perturb cv_const b (by price only)).dom .refl
      (c.bearings.bounded h.1 b).1
    exact ⟨s.uc.diff le_rfl, fun i => by simpa using (s.pd (l := 0) i le_rfl).val⟩
  have dn : Ev (‖p.2.1 - pole‖ ≤ ‖p.2 - center‖) :=
    Ev.all (norm_fst_le (p.2 - center))
  have ex : Ev (wind p.1 p.2 = windy p.2.1 - windy pole + wind p.1 center) := Ev.all (by
    intro
    simp only [windy, wind, both, center, Prod.ext_iff]
    entries)
  dominance only [ex, hd, dn, c.pole_wind h.1]

open scoped MatrixEst in
lemma osc_dom (h : Tube p) (x : ℋ Block) :
    ordinary.Dom (oscillate (slope p.1 p.2.1) (angle baseG p.1 p.2.1) x) ‖x‖ := by
  obtain ⟨ds, db⟩ := c.bearings.bounded h.1 (core h)
  have ds : ordinary.Dom (slope p.1 p.2.1) 1 := by
    simpa using! (ds.pd (l := 1) (.inl 0) le_rfl).val
  unfold oscillate comm
  est [db.val]

/-- Difference across a radial offset. -/
def split [Cur] (r : ℝ) (p : Chart) :=
  c.principal p - scalarRoot (c.signal (p + (0, 0, r)))

/-- Principal structure propagated. For fixed radial separation `r`, compare the
principal block to the pure phase term built from the signal at offset `r`. Both
travel with the same wind; subtract their transport laws and the source drops out.
The difference `split` evolves by `oscillate` (ordinary bounded rate), up to small
error; and is initially small by the comparison to the reset. -/
lemma split_bd (hp : Tube p) {r : ℋ ℝ} (hr : K.Bd (-(2*l)) r) :
    K.Bd (-1.9) (c.split r p) := by
  let plus : ℋ (Chart → Chart) := fun p => p + (0, 0, r)
  have hp' (p : ℋ Chart) (h : Tube p) : Tube (plus p) := by
    simp only [Tube, plus, Prod.fst_add, add_zero, Prod.snd_add]
    refine ⟨h.1, ?_⟩
    simpa [Close, add_sub_right_comm] using (Scale.Bd.add h.2 (.prodMk .zero hr))
  have d (p : ℋ Chart) (h : Tube p) :
      Ev (Moves (c.split r) p (run p) (c.split r p)
        (travel c.principal p - scalarRoot (travel c.signal (plus p)))) := by
    evt [(c.principal_sym h).uc.diff le_top, (c.signal_sym (hp' p h)).uc.diff le_top] with a b
    have add : Moves plus p (run p) (plus p) (run (plus p)) := by
      unfold plus
      est
      · rfl
      · simp [run, wind]
    exact (.sub (.of_diff a) ((add.trans (.of_diff b)).map scalarRoot))
  refine Barrier.propagate c.wind_dom (fun p h => (d p h).mono fun m => m.diff) ?_ ?_ hp
  · intro p h
    -- Evolution of the difference.
    refine ⟨_, c.osc_dom h _, ?_⟩
    apply ((c.leading_law h).sub (write (c.signal_law (hp' p h)) scalarRoot)).congr
    evt [d p h] with m
    rw [show travel (c.split r) p = _ from m.velocity]
    rw [map_sub, map_add, ← smul_eq_mul, map_smul]
    have osc (a b) (x) (y) :
        oscillate a b (x - scalarRoot y) = oscillate a b x - a • scalarRoot y := by
      have eq (B : Block) : comm B (x - scalarRoot y) = comm B x := by
        unfold comm; rw [mul_sub, sub_mul, sub_sub_sub_comm,
          show B * scalarRoot y - scalarRoot y * B = 0 from comm_scalarRoot B y, sub_zero]
      unfold oscillate
      rw [eq, smul_sub]; abel
    simp only [split, osc, plus, Prod.fst_add, add_zero, Prod.snd_add]
    abel
  · intro v hv
    -- Initial data.
    have hpv := hp' (-Δ, v) ⟨Ev.all left_mem, hv⟩
    have a := (Edge.principal (e := c.left) hv).kval
    have b := write (Edge.signal_sym (e := c.left) hpv.2).kval scalarRoot
    apply ((a.sub b).mono (show c.left.m ≤ _ by change -2 ≤ _; norm_num)).congr
    apply Ev.all
    intro
    simp only [Prod.mk_add_mk, add_zero, Prod.fst_add, map_sub, sub_sub_sub_cancel_right,
      split, plus]
    rfl

open scoped SymbolEst.Linear in
/-- Renewed principal comparison on a fixed time slice.
Hence principal is essentially scalar, radius-independent: the pure phase
term built from the signal at zero offset. -/
lemma coherence (ht : Ev (t ∈ interval)) {y : ℋ Label} (hy : Close (2*l) y) :
    K.Sym fare (-1.9)
      (fun v : Label => c.principal (t, v) - scalarRoot (c.signal (t, v.1, 0))) y := by
  refine K.renew_ball (a := 100) fun v hv => ?_
  have hc : Close (2*l) v := by simpa [Close] using (hv.mono (by price only)).add hy
  have h : Tube (t, v) := ⟨ht, hc⟩
  have h0 : Tube (t, v.1, 0) :=
    ⟨ht, Scale.Bd.prodMk (Scale.Bd.fst hc) (selfdiff 0)⟩
  constructor
  · have d : K.Wander fare (-fare) (fun v => (t, v)) v := by est
    have d0 : K.Wander fare (-fare) (fun v => (t, v.1, (0 : ℝ))) v := by est
    exact (d.kthen (c.principal_sym h)).sub ((d0.kthen (c.signal_sym h0)).clm scalarRoot)
  · have hr : K.Bd (-(2*l)) v.2 := by simpa [center] using Scale.Bd.snd hc
    apply (c.split_bd h hr.neg).congr
    apply Ev.all
    intro
    simp [split, show v + (0, -v.2) = (v.1, 0) by simp [Prod.ext_iff]]

end Case

/-! ## Bounds for working in Stage variables -/

variable {u : ℋ Stage}

section

/-- Work on the fixed radial section throughout. -/
def zeroAt (t : ℝ) (u : Stage) : Chart := (t, u, 0)

def here (t : ℋ ℝ) (u : ℋ Stage) : Prop := Tube (zeroAt t u)

lemma here_pole (ht : Ev (t ∈ interval)) : here t pole := Case.pole_tube ht

lemma here.near (ht : Ev (t ∈ interval)) (hu : K.Bd (-fare) (u-pole)) : here t u :=
  ⟨ht, Scale.Bd.prodMk (hu.mono (by price only)) (selfdiff 0)⟩

lemma here.unit (h : here t u) : K.g.Dom u 1 := by
  have hu : K.Bd (-2*l) (u-pole) := Case.core (p := zeroAt t u) h
  dominance only [(cv_perturb cv_const hu (by price only)).dom]

open scoped SymbolEst.Linear in
lemma slice_wander : K.Wander fare (-fare) (zeroAt t) u := by
  unfold zeroAt
  est

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Axes E ι] [Fintype ι] {x : ℋ E} {f : ℋ (E → F)}
    {n : ℕ∞} {a : ℝ}

/-- Coarse estimate also used when a finite cutoff on derivatives is needed. -/
abbrev Bounds (n : ℕ∞) (a : ℝ) (f : ℋ (E → F)) (x : ℋ E) :=
  K.g.Sym n f x (fun _ => K.val ^ fare) (K.val ^ a)

lemma fd_bound (hf : Bounds (n+1) a f x) :
    Bounds n (a+fare) (fderiv ℝ f) x := by
  let make (i : ι) := ContinuousLinearMap.smulRightL ℝ E F (Axes.coord i)
  have fd [Cur] : fderiv ℝ f = fun x => ∑ i, make i (pd i f x) := by
    funext x; ext v
    rw [fderiv_eq_sum, sum_apply]
    rfl
  simp only [fd]
  exact Gauge.Sym.sum _ fun i _ =>
    ((hf.pd i le_rfl).clm (make i)).mono (by dominance only)

lemma fd_sym (hf : K.Sym fare a f x) :
    K.Sym fare (a+fare) (fderiv ℝ f) x :=
  fd_bound (hf.lower le_top)

lemma val {n} (hf : Bounds n a f x) : K.Bd a (f x) := .of_dom hf.val

end

section

variable {H h R : ℋ (Stage → ℝ)} {a b : ℝ} {n : ℕ∞}

lemma unit_pole : K.g.Dom pole 1 := .const _

lemma drift_bound (hu : K.g.Dom u 1) (hh : Bounds (n+1) a h u) :
    Bounds n (a+fare) (drift h) u :=
  ((both_sym hu (by dominance only) hh).fst).mono (by dominance only)

lemma bracket_bound (hu : K.g.Dom u 1)
    (hh : Bounds (n+1) a h u) (hr : Bounds (n+1) b R u) :
    Bounds n (a+b+2*fare) (bracket h R) u := by
  have d := drift_bound hu hh
  have df := fd_bound hr
  unfold Bounds at *
  unfold bracket
  est

/-- The bracket estimate also transfers a variation of the Hamiltonian. -/
lemma bracket_shift (hu : K.g.Dom u 1)
    (hh : Bounds (n+1) a (h - H) u) (hr : Bounds (n+1) b R u)
    (dh : Ev (CAt 1 h u)) (dH : Ev (CAt 1 H u)) :
    Bounds n (a+b+2*fare) (bracket h R - bracket H R) u := by
  apply (bracket_bound hu hh hr).congr
  evt [dh, dH]
  filter_upwards [dh.ev (by simp), dH.ev (by simp)] with v g f
  have d : drift (h-H) v = drift h v - drift H v :=
    congrArg Prod.fst (both_sub g.diff1 f.diff1)
  simp only [Pi.sub_apply, bracket, d, pd, fderiv_sub g.diff1 f.diff1, map_sub, sub_apply]
  ring

end

/-! ## The scalar transport equation as a bracket equation -/

namespace Case

variable (c : Case)

/-- Signal on the zero radial slice. -/
def pilot [Cur] (t : ℝ) (u : Stage) := c.signal (zeroAt t u)

def timeDir : Chart := (1, 0, 0)

/-- Partial time derivative. -/
def velocity [Cur] (t : ℝ) (u : Stage) := fderiv ℝ c.signal (zeroAt t u) timeDir

lemma pilot_sym (h : here t u) : K.Sym fare 100 (c.pilot t) u :=
  slice_wander.kthen (c.signal_sym h)

lemma velocity_sym (h : here t u) :
    K.Sym fare (100+fare) (c.velocity t) u :=
  (slice_wander.kthen (fd_sym (c.signal_sym h))).clm (ContinuousLinearMap.apply ℝ ℝ timeDir)

include c

lemma base_sym (h : here t u) : K.Sym fare q (phase baseG t) u :=
  slice_wander.kthen (Tube.phase_sym h (c.fit_base _))

lemma send_sym (h : here t u) : K.Sym fare 41 (c.send t) u := by
  have sp : K.Sym fare q (phase c.plus t) u :=
    slice_wander.kthen (Tube.phase_sym h (c.fit_plus _))
  have j : K.Bd 40 jump := (K.pow_mag _).bd
  exact ((Gauge.Sym.kconst j).ksmul (sp.sub (c.base_sym h))).kmono (by price only)

lemma radial_small (h : here t u) : K.Bd (-1.89) (radial c.signal (zeroAt t u)) := by
  have hz := fd_sym ((c.coherence h.1 h.2).clm phaseRead)
  simp only [map_sub, read_root] at hz
  have a := write hz.kval (ContinuousLinearMap.apply ℝ ℝ (0, 1))
  apply (a.mono (by price only)).congr
  evt [(c.signal_sym h).uc.diff le_top] with df
  have s : Moves (fun v => c.signal (t, v)) (u, 0) (0, 1)
      (c.signal (zeroAt t u)) (radial c.signal (zeroAt t u)) :=
    ((Moves.const _ _ _).pair (Moves.id ..)).trans (.of_diff df)
  have dy : Moves (fun v : Label => (t, v.1, (0 : ℝ))) (u, 0) (0, 1) (zeroAt t u) 0 := by est <;> rfl
  simpa using! (s.sub (dy.trans (.of_diff df))).velocity

/-- The phase signal, on the radial section `r = 0`, satisfies the contact bracket
evolution with source, up to a small spatial jet discrepancy. Prove the value
bound on a Stage neighborhood by `signal_law` and `radial_small`; renew. -/
lemma transport_sym (ht : Ev (t ∈ interval)) :
    K.Sym fare (-1.8)
      (c.velocity t - bracket (phase baseG t) (c.pilot t) - c.send t) pole := by
  refine K.renew_ball (a := 105) fun u hu => ?_
  have h := here.near ht hu
  have p := c.pilot_sym h
  have g := c.base_sym h
  constructor
  · have b := bracket_bound (n := ⊤) h.unit (g.lower le_top) (p.lower le_top)
    exact (((c.velocity_sym h).kmono (by price only)).sub (b.kmono (by price only))).sub
      ((c.send_sym h).kmono (by norm_num))
  have s : K.Bd 0.01 (κ - slope t u) :=
    ((K.const_bd κ).mono (by norm_num)).sub
      ((g.kpd _).kval.mono (by price only))
  apply (((c.signal_law h).mono (by norm_num)).sub
    ((s.mul (c.radial_small h)).mono (by norm_num))).congr
  evt [(c.signal_sym h).uc.diff le_top] with df
  have dx (v) : fderiv ℝ (c.pilot t) u v = fderiv ℝ c.signal (zeroAt t u) (0, v, 0) :=
    (((Moves.const _ _ _).pair ((Moves.id ..).pair (.const ..))).trans (.of_diff df)).velocity
  have e : run (zeroAt t u) = timeDir + (0, Source.drift (phase baseG t) u, 0)
      + (κ - slope t u) • ((0, 0, 1) : Chart) := by
    simp [run, wind, zeroAt, timeDir, slope]
  rw [travel, e, map_add, map_add, map_smul]
  simp only [Pi.sub_apply, bracket, dx, radial, velocity, slope, pilot, lon, zeroAt, smul_eq_mul]
  ring

/-! ## Spin-scalar transport at the pole -/

lemma angle_bound (ht : Ev (t ∈ interval)) : Bounds 1 0 (angle baseG t) pole := by
  have b := (c.bearings.bounded ht (selfdiff pole)).2.of_ordinary (P := K.g)
  exact (b.cost (fun _ => by dominance only)).mono (by dominance only)

lemma angle_fd (ht : Ev (t ∈ interval)) :
    K.Bd 0.01 (fderiv ℝ (angle baseG t) pole) :=
  (val (fd_bound (n := 0) (c.angle_bound ht))).mono (by price only)

open scoped SymbolEst.Linear in
lemma ghost_small (ht : Ev (t ∈ interval)) : K.Bd (-1.8) (exchange c.ghost t) := by
  have g : K.Sym fare (-1.9) (fun v : Label => c.ghost (t, v)) center := by
    simpa only [map_sub, read_root, sub_zero] using!
      (c.coherence ht (Close.zero _)).clm ghostRead
  have r : K.Bd (-1.89) (radial c.ghost (t, center)) := by
    apply ((write (fd_sym g).kval
      (ContinuousLinearMap.apply ℝ ℝ (0, 1))).mono (by price only)).congr
    evt [(c.ghost_sym (pole_tube ht)).uc.diff le_top] with d
    exact (((Moves.const _ _ _).pair (Moves.id center (0, 1))).trans (.of_diff d)).velocity
  have inner : K.Wander fare (-fare) (fun u => (u, (0 : ℝ))) pole := by est
  have dd : K.Bd (-1.89) (Source.drift (slice c.ghost (t, center)) center.1) :=
    (val (drift_bound (n := 0) unit_pole ((inner.kthen g).lower le_top))).mono (by price only)
  dsimp only [exchange, direction]
  est [c.angle_fd ht]

open scoped MatrixEst in
lemma comm_small (ht : Ev (t ∈ interval)) (b : ℋ Block) (hb : K.Bd 0.1 b) :
    K.Bd (-1.7) (realPair (comm b (c.top (enter (t, center))))) := by
  have d : K.Bd (-1.89) (c.top (enter (t, center)) -
      scalarRoot (depth (t, center) • c.signal (t, center))) := by
    have dm := (pole_tube ht).depth_mag
    apply ((dm.bd.smul (c.coherence ht (Close.zero _)).kval).mono (by price only)).congr
    exact Ev.all (by intro; rw [smul_sub, principal, depth_leading, map_smul]; rfl)
  unfold comm
  bdrew [d] only [hb]
  simp only [← comm.eq_def, comm_scalarRoot, map_zero]
  exact .zero

/-- Spin kick in the action. -/
def kick [Cur] (t : ℝ) (σ : Stage → ℝ) :=
  fderiv ℝ σ pole (Source.drift (c.pilot t) pole)

lemma exchange_diff (ht : Ev (t ∈ interval)) :
    K.Bd (-1.8) (exchange c.signal t - c.kick t (angle baseG t)) := by
  change K.Bd _ (fderiv ℝ (angle baseG t) pole
      (Source.drift (c.pilot t) pole + radial c.signal (zeroAt t pole) • axis Stage (.inl 0)) -
      fderiv ℝ (angle baseG t) pole (Source.drift (c.pilot t) pole))
  simp only [map_add, add_sub_cancel_left]
  est [c.angle_fd ht, c.radial_small (here_pole ht)]

/-- Partial time derivative for projected Weyl terms. -/
def twirl [Cur] (t : ℝ) := fderiv ℝ c.pair (t, center) timeDir

/-- Weyl projection evolves by spin kick plus scalar-spin source, modulo small error.
Use `pair_law`; null out commutator, ghost and radial errors. Travel derivative
is essentially time derivative here because wind is tiny. -/
lemma pair_velocity (ht : Ev (t ∈ interval)) :
    K.Bd (-1.7)
      (c.twirl t - ((0, c.kick t (angle baseG t)) + (c.sound t, c.turn t pole))) := by
  have z : K.Bd (-1.7) (travel c.pair (t, center) - c.twirl t) := by
    simp only [travel, twirl, ← map_sub]
    have d : K.Bd (-200) (run (t, center) - timeDir) := by
      simpa [run, show timeDir = (1, 0) from rfl] using
        Scale.Bd.prodMk (show K.Bd (-200) (show ℝ from 0) from .zero) (c.pole_wind ht)
    exact ((fd_sym (c.pair_sym (pole_tube ht))).kval.clm_apply d).mono (by price only)
  obtain ⟨b, hb, k⟩ := c.pair_law ht
  have k := k.mono (show _ ≤ -1.7 by norm_num)
  bdrew [z, c.comm_small ht b hb, c.ghost_small ht, c.exchange_diff ht] only at k
  simpa using k

end Case

/-! ## Low projection and its cutoff -/

lemma n2 : 2 ≤ cfg.N := by dsimp only [cfg]; price only
lemma charge : (cfg.N+1 : ℝ)*fare ≤ 0.0001 := by dsimp only [cfg]; price only

abbrev height : ℕ∞ := cfg.N+1

abbrev Record := Low cfg × ℝ

/-- Load a phase (around the pole), scalar and spin (at the pole) onto the frame. -/
def load (g : Stage → ℝ) (x : ℝ × ℝ) : Record :=
  (project (Source.read cfg g, x.2), x.1)

lemma load_sub {g h : Stage → ℝ} (hg : CAt height g pole) (hh : CAt height h pole)
    (x y : ℝ × ℝ) :
    load (g-h) (x-y) = load g x - load h y := by
  rw [load, read_sub cfg hg hh]
  rfl

abbrev Ready (g : ℋ (Stage → ℝ)) := Ev (CAt height g pole)

section

variable {a : ℝ} {g : ℋ (Stage → ℝ)} {x : ℋ (ℝ × ℝ)}

lemma ready (hg : Bounds height a g pole) : Ready g := by
  simpa [Ready, height] using hg.uc (cfg.N+1) (by simp [height])

/-- The price for loading is small because we only need a limited jet. -/
lemma load_bd (hg : Bounds height a g pole) (hx : K.Bd a x) :
    K.Bd (a + 0.0001) (load g x) := by
  have gbd : K.Bd (a + 0.0001) (Source.read cfg g) := by
    apply Scale.Bd.pi
    intro i
    have b := hg.bound i.word (by unfold height; exact_mod_cast i.word_len)
    evrw [(ready hg).mono fun h => read_pds cfg h i]
    simp only [List.map_const', List.prod_replicate] at b
    have d : fare * i.word.length ≤ 0.0001 :=
      le_trans (show _ ≤ fare * (cfg.N+1) by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast i.word_len) (by price only))
        (by rw [mul_comm]; exact charge)
    apply Scale.Bd.mono _ (add_le_add_right d a)
    apply Scale.Bd.of_dom (b.congr_right ?_)
    exact Ev.all (by intro; rw [← Real.rpow_mul_natCast K.pos.le, ← Real.rpow_add K.pos])
  have xbd := hx.mono (show a ≤ a + 0.0001 by price only)
  exact .prodMk (write (gbd.prodMk xbd.snd) projectL) xbd.fst

end

namespace Case

/-- The memory path: phase signal on radial section, scalar and spin from Weyl terms. -/
def path [Cur] (c : Case) (t : ℝ) := load (c.pilot t) (c.pair (t, center))

def pathDot [Cur] (c : Case) (t : ℝ) := load (c.velocity t) (c.twirl t)

end Case

open scoped SymbolEst.Linear in
/-- Agreement with reset to high accuracy at an edge. -/
lemma Edge.record {c : Case} (e : Edge c) :
    K.Bd (e.m + 0.0002)
      (c.path e.t - FVec.coords (rFrame c.h e.k)) := by
  have sliceMap : K.Wander fare (-fare) (fun u => (u, (0 : ℝ))) pole := by est
  have z : Bounds height e.m (c.pilot e.t - e.signal) pole :=
    (sliceMap.kthen (Edge.signal_sym (Close.zero e.d))).lower le_top
  have gp : Ready (c.pilot e.t) :=
    ready ((c.pilot_sym (here_pole (Ev.all e.mem))).lower le_top)
  have d : Bounds height (e.m + fare) (c.pilot e.t - e.signal) pole := z.mono (by dominance only)
  apply ((load_bd d e.pair_bd).mono (by price only)).congr
  evt [ready z, gp] with h g
  have k : CAt height e.signal pole := by simpa only [Pi.sub_apply, sub_sub_cancel] using g.sub h
  rw [load_sub g k]
  rfl

namespace Case

variable (c : Case)

lemma path_deriv (ht : Ev (t ∈ interval)) : Ev (HasDerivAt c.path (c.pathDot t) t) := by
  evt [(c.signal_sym (here_pole ht)).uc (cfg.N + 2) le_top,
    (c.pair_sym (pole_tube ht)).uc.diff le_top] with gs dp
  have dpair : HasDerivAt (fun t => c.pair (t, center)) (c.twirl t) t :=
    dp.hasFDerivAt.comp_hasDerivAt t (f := fun t => (t, center))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t center))
  have gj : CAt ((cfg.N : ℕ∞)+2) (Function.uncurry c.pilot) (t, pole) := by
    push_cast at gs
    exact gs.comp (t, pole) (f := fun p => zeroAt p.1 p.2)
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  have rd := hasDerivAt_read cfg gj
  have e : (fun u => deriv (fun s => c.pilot s u) t) =ᶠ[𝓝 pole] c.velocity t := by
    have dc : ContinuousAt (zeroAt t) pole :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    refine (dc.eventually (gs.ev (by simp))).mono fun u h => ?_
    exact ((h.diff (by exact_mod_cast (show 1 ≤ cfg.N+2 by omega))).hasFDerivAt.comp_hasDerivAt t
      (f := fun t => (t, u, (0 : ℝ)))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (u, (0 : ℝ))))).deriv
  rw [read_congr cfg e] at rd
  exact (projectL.hasFDerivAt.comp_hasDerivAt t (rd.prodMk dpair.snd)).prodMk dpair.fst

section
variable [Cur]

/-- Load the action of the Hamiltonian and spin on the pilot signal. -/
def action (t : ℝ) (H σ : Stage → ℝ) :=
  load (bracket H (c.pilot t)) (0, c.kick t σ)

def baseAction (t : ℝ) :=
  c.action t (phase baseG t) (angle baseG t)

/-- Load the sources from the signal and pair laws. -/
def impulse (t : ℝ) :=
  load (c.send t) (c.sound t, c.turn t pole)

end

lemma bracket_ready (ht : Ev (t ∈ interval)) : Ready (bracket (phase baseG t) (c.pilot t)) :=
  ready (bracket_bound unit_pole ((c.base_sym (here_pole ht)).lower le_top)
    ((c.pilot_sym (here_pole ht)).lower le_top))

/-- The transport law in terms of action and impulse. -/
lemma transport_load (ht : Ev (t ∈ interval)) :
    K.Bd (-1.6) (c.pathDot t - c.baseAction t - c.impulse t) := by
  have x := c.pair_velocity ht
  simp only [← sub_sub] at x
  apply ((load_bd (((c.transport_sym ht).kmono (show _ ≤ -1.7 by norm_num)).lower le_top)
    x).mono (by norm_num)).congr
  evt [c.bracket_ready ht,
    ready ((c.velocity_sym (here_pole ht)).lower le_top),
    ready ((c.send_sym (here_pole ht)).lower le_top)] with b v s
  have vb : CAt height (c.velocity t - bracket (phase baseG t) (c.pilot t)) pole := v.sub b
  rw [load_sub vb s, load_sub v b]
  rfl

lemma kick_shift (ht : Ev (t ∈ interval)) {σ : ℋ (Stage → ℝ)}
    (he : Bounds 1 (-200) (angle baseG t - σ) pole)
    (dσ : Ev (CAt 1 σ pole)) :
    K.Bd (-90) (c.kick t (angle baseG t) - c.kick t σ) := by
  have v := val (drift_bound (n := 0) unit_pole ((c.pilot_sym (here_pole ht)).lower le_top))
  have e := (val (fd_bound (n := 0) he)).clm_apply v
  apply (e.mono (by price only)).congr
  evt [(c.angle_bound ht).uc.diff le_rfl, dσ] with dh dh'
  rw [fderiv_sub dh dh'.diff1]
  rfl

lemma action_shift (ht : Ev (t ∈ interval)) {H σ : ℋ (Stage → ℝ)}
    (eH : Bounds (height+1) (-200) (phase baseG t - H) pole)
    (eσ : Bounds 1 (-200) (angle baseG t - σ) pole)
    (dH : Ev (CAt 1 H pole)) (dσ : Ev (CAt 1 σ pole)) :
    K.Bd (-89) (c.baseAction t - c.action t H σ) := by
  have h := here_pole ht
  have dh : Ev (CAt 1 (phase baseG t) pole) := (c.base_sym h).uc 1 le_top
  have d := bracket_shift unit_pole eH ((c.pilot_sym h).lower le_top) dh dH
  have v : K.Bd (-90) (((0 : ℝ), c.kick t (angle baseG t)) - (0, c.kick t σ)) :=
    .prodMk (selfdiff 0) (c.kick_shift ht eσ dσ)
  apply ((load_bd (d.mono (by dominance only)) v).mono (by norm_num)).congr
  evt [c.bracket_ready ht, ready d] with g b
  exact load_sub g (by simpa only [Pi.sub_apply, sub_sub_cancel] using g.sub b) _ _

section
variable [Cur]

def force (t : ℝ) : Record :=
  (torque (packetRead c.h) (t + earlyTime c.i), c.sound t)

lemma ad_image {t : ℝ} {H σ : Stage → ℝ}
    (h : Aligned cfg rates H σ)
    (adEq : ad cfg H σ = gear (t + earlyTime c.i))
    (d : CAt ((cfg.N : ℕ∞)+2) (c.pilot t) pole)
    {C : ℝ} (g : Gear C) :
    c.action t H σ = (lowGear (t + earlyTime c.i) (c.path t).1, 0) := by
  let spin (_ : Stage) := (c.pair (t, center)).2
  refine Prod.ext ?_ rfl
  change _ = lowGear _ (project (extract cfg (c.pilot t) spin))
  rw [← g.intertwine, ← adEq, h.ad_extract n2 d contDiffAt_const]
  simp [extract, bracketSpin, action, load, kick]

end

/-- Action identifies with the low generator acting on our frame:
switch to aligned jets, use `ad_image`. -/
lemma action_hit (ht : Ev (t ∈ interval)) :
    K.Bd (-89)
      (c.baseAction t - (lowGear (t + earlyTime c.i) (c.path t).1, 0)) := by
  obtain ⟨C, g⟩ := DeskKit.gears
  obtain ⟨H, σ, h, s, e⟩ := c.bearings.host ht
  have d : Ev (CAt 1 H pole) := e.mono fun a =>
    a.1.reg.lower (by exact_mod_cast (show 1 ≤ cfg.N+2 by omega))
  have d' : Ev (CAt 1 σ pole) := e.mono fun a => a.1.spin
  have fare_dom : K.g.Dom (show ℝ from 1) (K.val ^ fare) := by dominance only
  apply (c.action_shift ht (h.cost (fun _ => fare_dom)) (s.cost (fun _ => fare_dom)) d d').congr
  evt [g, e, (c.pilot_sym (here_pole ht)).uc (cfg.N+2) le_top] with g e v
  push_cast at v
  rw [c.ad_image e.1 e.2 v g]

/-- The memory ODE up to small error. Action is the low generator, impulse
is approximately `force` by the geometry (torque) step. -/
lemma memory_ode (ht : Ev (t ∈ interval)) :
    K.Bd (-1)
      (c.pathDot t - (lowGear (t + earlyTime c.i) (c.path t).1, 0) - c.force t) := by
  have e : K.Bd (-1) (c.impulse t - c.force t) :=
    .prodMk (c.bearings.torque ht)
      (selfdiff (c.sound t))
  bdrew [← c.action_hit ht, ← e] only
  exact (c.transport_load ht).mono (by norm_num)

/-! ## End-of-epoch comparison -/

open Set MeasureTheory

lemma early [Cur] : -Δ + earlyTime c.i = earlyTime (c.i - 1) := by
  unfold earlyTime mark
  push_cast
  ring

section
open Ode

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f g : ℋ (ℝ → E)} {x y : ℋ E} {a : ℝ}

/-- Integrate with errors throughout the epoch and at its edges.
`f` on relative time, `g` on absolute time. -/
lemma approx_ftc (hx : K.Bd a (f (-Δ) - x)) (hy : K.Bd a (f 0 - y))
    (hg : ∀ t : ℋ ℝ, Ev (t ∈ interval) → Ev (ContinuousAt g (t + earlyTime c.i)))
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ interval) →
      ∃ d : ℋ E, Ev (HasDerivAt f d t) ∧ K.Bd a (d - g (t + earlyTime c.i))) :
    K.Bd a (y - x - ∫ t in earlyTime (c.i - 1)..earlyTime c.i, g t) := by
  have le : -Δ ≤ 0 := left_mem.2
  -- Subtract integrated force (with constant continuation).
  let clamp := projIcc _ _ le
  let G : ℋ (ℝ → E) := fun t => g (clamp t + earlyTime c.i)
  let F : ℋ (ℝ → E) := fun t => f t - ∫ s in -Δ..t, G s
  have cont : Ev (Continuous G) := by
    simp only [continuous_iff_continuousAt]
    rw [Ev.forall_iff]
    intro t
    evt [hg (clamp t) (Ev.all (clamp t).2)] with h
    exact h.comp (f := fun s => clamp s + earlyTime c.i)
      (((continuous_subtype_val.comp continuous_projIcc).add_const _).continuousAt)
  suffices m : K.Bd a (F 0 - F (-Δ)) by
    apply ((m.add hx).sub hy).congr
    apply Ev.all
    intro
    have cg : (∫ s in -Δ..0, G s) = ∫ s in -Δ..0, g (s + earlyTime c.i) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le le]
      exact fun s h => by simp [G, clamp, projIcc_of_mem le h]
    simp only [F, cg, intervalIntegral.integral_comp_add_right, c.early, zero_add,
      intervalIntegral.integral_same]
    abel
  -- The derivative of the remainder gives the bound.
  apply Scale.Bd.of_dom
  refine Gauge.dom_segment' fun t ht => ?_
  rw [segment_eq_Icc le] at ht
  obtain ⟨d, h, hd⟩ := hf t ht
  have e : Ev (HasDerivAt F (d - g (t + earlyTime c.i)) t) := by
    evt [cont, h, ht]
    simpa only [G, clamp, projIcc_of_mem le ht] using!
      h.sub (cont.integral_hasStrictDerivAt (-Δ) t).hasDerivAt
  refine ⟨e.mono (fun a => a.differentiableAt), ?_⟩
  have cg : Ev (fderiv ℝ F t (0 - -Δ) = Δ • (d - g (t + earlyTime c.i))) := by
    evt [e]
    simp [e.hasFDerivAt.fderiv]
  evrw [cg]
  simpa only [zero_add] using ((K.const_bd Δ).smul hd).dom

/-- Also with a bounded linear propagator (Duhamel form). -/
lemma approx_duhamel {A : ℋ (ℝ → E →L[ℝ] E)} (hA : Ev (Continuous A))
    {C : ℝ} (hC : Ev (∀ s t, ‖prop A s t‖ ≤ C * Real.exp (2 * κ * |t - s|)))
    (hx : K.Bd a (f (-Δ) - x)) (hy : K.Bd a (f 0 - y))
    (hg : ∀ t : ℋ ℝ, Ev (t ∈ interval) → Ev (ContinuousAt g (t + earlyTime c.i)))
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ interval) → ∃ d : ℋ E, Ev (HasDerivAt f d t) ∧
      K.Bd a (d - A (t + earlyTime c.i) (f t) - g (t + earlyTime c.i))) :
    K.Bd a (y - prop A (earlyTime (c.i-1)) (earlyTime c.i) x -
      ∫ t in earlyTime (c.i-1)..earlyTime c.i, prop A t (earlyTime c.i) (g t)) := by
  let n : ℋ (ℝ → ℝ) := fun t => t + earlyTime c.i
  let T : ℋ (ℝ → E →L[ℝ] E) := fun s => prop A s (earlyTime c.i)
  have dt (s : ℋ ℝ) : Ev (HasDerivAt T (-((T s).comp (A s))) s) := by
    evt [hA]
    have h : Coeff A s (earlyTime c.i) := fun _ _ => (contDiff_zero.mpr hA).contDiffAt
    exact h.hasDerivAt_left
  have bound {t : ℋ ℝ} {v : ℋ E} (ht : Ev (t ∈ interval)) (hv : K.Bd a v) :
      K.Bd a (T (n t) v) := by
    have d : Ev (‖T (n t)‖ ≤ C * Real.exp (2 * κ * |t|)) := by
      evt [hC]
      simpa [n] using hC (n t) (earlyTime c.i)
    obtain ⟨b, _, cv⟩ := (Season.direct ht).cv
    have e : Cv (C * Real.exp (2 * κ * |t|)) (C * Real.exp (2 * κ * |b|)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul cv.abs).rexp)
    have h : K.Bd 0 (T (n t)) := by dominance only [d, e.dom]
    simpa using h.clm_apply hv

  apply c.approx_ftc (f := fun t => T (n t) (f t))
  · simpa only [n, T, map_sub, early] using bound (Ev.all left_mem) hx
  · simpa [n, T]
  · intro t ht
    evt [dt (n t), hg t ht] with h₁ h₂
    exact h₁.continuousAt.clm_apply h₂
  · intro t ht
    obtain ⟨d, hd, he⟩ := hf t ht
    refine ⟨T (n t) (d - A (n t) (f t)), ?_, ?_⟩
    · evt [hd, dt (n t)] with hd h
      have dn : HasDerivAt n 1 t := (hasDerivAt_id' t).add_const _
      rw [map_sub, sub_eq_neg_add]
      simpa only [one_smul] using! (h.scomp t dn).clm_apply hd
    · exact (bound ht he).congr (Ev.all (map_sub (T (n t)) _ _))

end

/-- Put it together. By `Edge.record`, the `path` approximately joins the two resets.
By `memory_ode`, it approximately transports the frame across this epoch.
Thus the transported reset approximately matches the next one, as desired. -/
lemma bound : K.Bd (-0.431) (frameGap c.h c.i) := by
  let x : ℋ FVec := rFrame c.h (c.i-1)
  let y : ℋ FVec := rFrame c.h c.i
  have a : K.Bd (-0.431) (c.path (-Δ) - FVec.coords x) :=
    c.left.record.mono (by change -2 + _ ≤ _; norm_num)
  have b : K.Bd (-0.431) (c.path 0 - FVec.coords y) :=
    c.right.record.mono (by change -0.432 + _ ≤ _; norm_num)
  have le : (-1 : ℝ) ≤ -0.431 := by norm_num
  -- Minus gap = frameJump on resets. Estimate its coordinates.
  suffices r : K.Bd (-0.431) (FVec.coords (frameJump c.h (rFrame c.h) (scaleCoeff c.h) c.i)) from
    (write r FVec.coords.symm.toLinearMap.toContinuousLinearMap).neg.congr
      (Ev.all (congrArg Neg.neg (FVec.coords.symm_apply_apply _)))
  refine Scale.Bd.prodMk ?_ ?_
  · -- Low component: belt + torque.
    change K.Bd _ (y.low - (carry 1 x).low - sendTorque (torque (packetRead c.h)) c.i)
    obtain ⟨C, g⟩ := DeskKit.gears
    evrw [show Ev ((carry 1 x).low = belt (earlyTime (c.i-1)) (earlyTime c.i) x.low) from
      g.mono fun G => by simpa using G.carry_coord (c.i - 1) c.i x]
    exact c.approx_duhamel (A := lowGear) (f := fun t => (c.path t).1)
      (g.mono fun h => h.lowReg) (g.mono fun h => h.belt_bound) a.fst b.fst
      (fun _ h => c.bearings.cont h) fun t h =>
        ⟨(c.pathDot t).1, (c.path_deriv h).mono fun p => p.fst, (c.memory_ode h).fst.mono le⟩
  · -- Scalar component: the drive integrates to exactly the scale coefficient.
    change K.Bd _ (y .scalar - x .scalar - scaleCoeff c.h (c.i-1))
    have e : Ev ((∫ t in earlyTime (c.i - 1)..earlyTime c.i, -scaleZ (scaleCoeff c.h) t) =
        scaleCoeff c.h (c.i-1)) := by
      evt [DeskKit.window] with w
      rw [intervalIntegral.integral_neg, scaleZ_integral _ (c.i - 1), neg_neg] <;>
        constructor <;> unfold earlyTime mark <;> push_cast <;> linarith only [w.1, w.2]
    evrw [← e]
    apply c.approx_ftc (f := fun t => (c.path t).2) a.snd b.snd
    · intro t _
      apply Ev.all; intro
      exact (scaleZ_smooth _).continuous.continuousAt.neg
    · intro t ht
      refine ⟨(c.pathDot t).2, (c.path_deriv ht).mono fun p => p.snd, ?_⟩
      simpa only [Prod.snd_sub, sub_zero] using! (c.memory_ode ht).snd.mono le

end Case

end Gap
end

-- end internal

public section

open scoped Tactic.Generic

open ER

/-- Low frame gap bound. If an approximate transport running from the previous
reset comes close enough to this epoch's reset as in `Gap.Drift`, then the resulting
frame gap is small. -/
theorem gap_bound : Usually
    (∀ (h : ℋ TenF) (i : ℋ ℤ) (S : ℋ (ℝ → Gap.Symb)),
      Clean h → Gap.Drift h i S → K.Bd (-0.431) (frameGap h i)) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    obtain ⟨_, _, ink⟩ := demand% ink_good
    have geom := demand% Gap.geometryStep
    have weyl := demand% Gap.weylStep
    have : Gap.DeskKit :=
      ⟨demand% flightFilm, demand% printKit, demand% resetKit, demand% gears,
        demand% rates_κ, ink.mono fun h => h.window false,
        @geom, @weyl⟩
    intro h i S hc hd
    exact Gap.Case.bound ⟨h, i, S, hc, hd⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
