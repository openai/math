module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineBandTaylor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthViewWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthMacroParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Weather
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cushion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Nominal and low jet estimates after tuning

Internal implementation shared by JetBand/LowBand and the feedback
Taylor calculus. See especially Lab.star
and Lab.low: `Ready` through root. Also:

* geometry and common views w20 (work 20), w55, patchV (read patch),
  allV (all spacetime);
* sharper estimates on clear interior;
* through root/8, accuracy of low jet and smallness of residuals;
* rates setup (Lab.rF etc.) for using generic Taylor estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
open scoped Epoch

open ER
open ER.Inp hiding p q r

local notation "soft" => Region.interior.soft

@[expose] public section

/-- Jet at low metric (nominal settings). -/
def lowJet [Epoch] [Cur] : X 4 → Inp ℝ := frozenStar.input g0

abbrev w20 [Epoch] := workV 20
abbrev w55 [Epoch] := workV 55
abbrev patchV [Epoch] := View.of K readPatch
abbrev allV := View.all K (X 4)

end

/-! ## Working context

Package typical assumptions in Lab (also work with typical Ladder). Keep supporting
geometry/fill dependencies as private resources, to also hide imports.
-/

epoch_bundle Book where
  fill := Fill.nominal
  cut := lowBook
  sky := Fill.localForecast
  geo := Ep.wedges
  sensors := clear_readPatch

public def Resources [Epoch] : Prop := Book
public theorem resources : Usually Resources := Book.usually

public section

section
open scoped Tactic.Generic
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Expression costs through two jet-space derivatives. -/
structure Rated [Epoch] (f : Inp ℝ → F) : Prop where
  expr : Rate f
  grad : Rate (fderiv ℝ f)
  hess : Rate (fderiv ℝ (fderiv ℝ f))

theorem rated [FiniteDimensional ℝ F] {f : Inp ℝ → F} (hf : VReg f) : Usually (Rated f) := by
  generic e =>
    exact ⟨demand% rate hf, demand% rate hf.fderiv, demand% rate hf.fderiv.fderiv⟩

end

epoch_bundle Lab where
  book := resources
  tf := tunedFIR
  rF := rated vreg_localF
  rC := rated vreg_localC
  rEin := rated vreg_localEin

namespace Lab
open scoped Dominance Price

open Fourth Filter Topology Book

variable [Epoch] [Lab]
private local instance : Book := book

/-! ## Geometry -/

lemma reg20 : w20.Reg 0 := geo.toRims.work_reg (levEv 20)

lemma patch (x : ℋ (X 4)) : Ev (x ∈ readPatch) → ClearIn x :=
  sensors x

lemma workEcho : Ev (shift Δ (fun x => x ∈ work 20) = (fun x => x ∈ work 20)) := by
  obtain ⟨_, h⟩ := geo.point
  exact h.mono fun he => funext (he.work 20 (levN 20)).echo

lemma nest : w20.Sub w55 :=
  geo.toRims.work_sub (by norm_num)

private lemma to60 : w55.Sub (workV 60) :=
  geo.toRims.work_sub (by norm_num)

omit [Lab] in
private lemma tube : w55.Sub (View.of K (Cyl.tube 1)) :=
  View.of_sub (Ev.all fun hx => hx.1)

private lemma reg : w55.Reg 0 := geo.toRims.work_reg (levEv 55)

lemma inside : W20Inside := geo.ev_punct_subset_work (levEv 20)

lemma wedge20 : (View.of K (wedge 20)).Sub w20 :=
  View.of_sub (geo.ev_subset_work (levEv 20))

lemma wide : (View.of K (wedge 20)).Sub (View.of K (wedge 50)) ∧
    (View.of K (wedge 50)).Sub w55 :=
  ⟨View.of_sub (geo.ev_mono (levEv 20) (levEv 50) (.all (by norm_num))),
    (View.of_sub (geo.ev_subset_work (levEv 50))).trans (geo.toRims.work_sub (by norm_num))⟩

lemma patchWed : patchV.Sub (View.of K (wedge 20)) :=
  fun _ hx => ⟨(patch _ hx).mem_wedge, .refl⟩

lemma patch20 : patchV.Sub w20 :=
  patchWed.trans wedge20

/-! ## Soft cap -/

private lemma cv (x : ℋ (X 4)) : ∃ u, Cv (gStar x) u ∧ Temporal (unpack u) :=
  Fill.shelf_cv fill.actual.temporal fill.actual.size x

/-- On the clear interior the nominal metric has only host frequencies. -/
private lemma weather_clear {x : ℋ (X 4)} (h : ClearIn x) :
    Weather Region.interior K x ∧ Ev (gStar =ᶠ[𝓝 x] Region.interior.host) := by
  obtain ⟨⟨r, hr, hrl, ha⟩, s, hs, hsl, hm⟩ := h
  let δ : ℋ ℝ := min s 1
  have hd : Margin δ :=
    ⟨hs.mono fun h => ⟨lt_min h zero_lt_one, min_le_right ..⟩,
      by unfold δ; dominance only [hs, hsl]⟩
  have safe : Ev (Region.interior.safeAt δ x) := by
    evt [hm, geo.ev_mono_punct (levEv 20) (levEv 58) (.all (by norm_num))] with hm hw
    exact (Metric.closedBall_subset_closedBall (min_le_left ..)).trans (hm.trans hw)
  have w := sky _ δ hd x safe
  refine ⟨w.weather, ?_⟩
  have tiny : Ev (shutter ^ (0.8 : ℝ) ≤ r) := by
    dominance only [hr, hrl, shutter_mag, Ev.all shutter_pos, toll_pos]
  evt [tiny, ha, w.away] with tiny ha eq
  exact eq fun l hl t ht => tiny.trans (ha _ (.inr ⟨l, hl, t, ht, rfl⟩))

lemma softJet {x : ℋ (X 4)} (hx : ClearIn x) :
    JetSym K.g ⊤ jetStar x (fun _ => K.val ^ soft) 1 := by
  obtain ⟨hw, he⟩ := weather_clear hx
  have hg (w : List (Fin 4)) (hl : w.length ≤ 3) :
      K.g.Sym ⊤ (pds w gStar) x (fun _ => K.val ^ soft) 1 := by
    have h := (hw.host.high w hl).sym
    simp only [Real.rpow_zero] at h
    apply h.congr
    evt [he]
    exact (eventually_eventually_nhds.mpr he).mono fun _ hy => pds_congr w hy
  refine ⟨.refl, ?_, hg [] (by simp), cv x⟩
  refine Frozen.input_sym4 (hg [] (by simp)) (.pi fun i => hg [i] (by simp))
    (.pi fun i => .pi fun j => hg [i, j] (by simp)) ?_
  have hs := Region.interior.soft_pos.le
  have ht : Ev (x ∈ Cyl.tube 1) := (wedge20.trans (nest.trans tube) x hx.mem_wedge).1
  simpa only [Real.rpow_zero] using (tf.data.widen hs).set_sym hs x ht

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Inp ℝ → F}

/-- Soft cap on clear interior sets. -/
lemma clearBand [FiniteDimensional ℝ F] (hf : VReg f)
    {D : ℋ (Set (X 4))} (h : ∀ x : ℋ (X 4), Ev (x ∈ D) → ClearIn x) :
    (View.of K D).Band 0 soft 0 (fun x => f (jetStar x)) := by
  obtain ⟨_, hs⟩ := hf.sym (E := X 4)
  refine View.Band.of_sym (fun x hx => ?_)
  simpa only [View.of, Real.rpow_zero, mul_one, one_pow] using hs (softJet (h x hx))

lemma patchBand [FiniteDimensional ℝ F] (hf : VReg f) :
    patchV.Band 0 soft 0 (fun x => f (jetStar x)) :=
  clearBand hf patch

/-! ## Through-reserve estimates -/

private lemma data {r : ℝ} : w55.Band root r inLoss frozenStar.data :=
  (tf.data.restrict tube).of_slow.grow inLoss_pos.le

lemma aux : w55.Band 0 0 0 frozenStar.a := tf.a.restrict tube

lemma starF : w55.Low (root/8) (-80*theta) (frozenStar.F gStar) :=
  (fill.f.restrict to60).congr (tf.now.mono fun h => by rw [h.frozen]; rfl)

lemma starC : w55.Low (root/8) (-80*theta) (frozenStar.C gStar) :=
  (fill.c.restrict to60).congr (tf.now.mono fun h => by rw [h.frozen]; rfl)

lemma starEin : w55.Low (root/8) (-80*theta) (frozenStar.ein gStar) :=
  (fill.ein.restrict to60).congr (tf.now.mono fun h => by rw [h.frozen])

lemma good : Ev (∀ x, (jetStar x).Good) :=
  fill.actual.temporal.mono fun h x => good_of_temporal (h x)

variable [Ladder]

omit [Lab] in
private lemma diffN : (root+2) - (root-120) = 122 := by
  have h : 120 ≤ root := by price only
  omega

lemma g : w55.Band (root+2) (2*p) inLoss gStar :=
  ((fill.band.trade _).grow (by rw [diffN]; price only)).restrict View.of_sub_all

lemma gLow : w55.Band (root+2) z inLoss g0 :=
  ((cut.band.trade _).grow (by rw [diffN]; price only)).restrict View.of_sub_all

lemma star : Ready (work 55) root (2*p) jetStar :=
  ⟨reg, g.input data, fun y _ => cv y⟩

private lemma bandLow : w55.Band root z inLoss lowJet :=
  gLow.input data

lemma gap : w55.Band (root/8) (2*p) (-70*theta) (lowJet - jetStar) := by
  refine (reg.mono (by price only)).renew
    (((bandLow.widen (by price only)).sub star.band).cap) ?_
  have hg : w55.Low (root/8+2) (-70*theta) (g0 - gStar) := by
    exact ((cut.gap.neg.restrict View.of_sub_all).mono (by price only) (by price only)).congr
      (Ev.all (neg_sub _ _))
  apply (hg.withData (r := frozenStar.data - frozenStar.data)
    (by simp only [sub_self]; exact .zero)).congr
  evt [fill.actual.smooth, cut.smooth] with hs hl
  funext x
  exact (withData_sub ((hl x trivial).lower le_top) ((hs x trivial).lower le_top)
    _ _).self_of_nhds

lemma low : Ready (work 55) root z lowJet :=
  ⟨reg, bandLow, fun y hy =>
    ((star.at_point y hy).step (gap.bd.of_val y hy) (by price only)).cv⟩

lemma star20 : Ready (work 20) root (2*p) jetStar :=
  star.restrict nest reg20

lemma low20 : Ready (work 20) root z lowJet :=
  low.restrict nest reg20

/-! ## Low residuals -/

private lemma transfer (hf : Rate f)
    (h : w55.Low (root/8) (-80*theta) (fun x => f (jetStar x))) :
    w55.Low (root/8) (-50*theta) (fun x => f (lowJet x)) := by
  have hd := hf.diff (star.mono (Nat.div_le_self _ _) le_rfl) gap (by price only)
  exact ((h.grow (by price only)).add (hd.low.grow (by price only))).congr
    (Ev.all (funext fun _ => add_sub_cancel ..))

lemma lowF : w55.Low (root/8) (-50*theta) (frozenStar.F g0) :=
  transfer rF.expr starF

lemma lowC : w55.Low (root/8) (-50*theta) (frozenStar.C g0) :=
  transfer rC.expr starC

lemma lowEin : w55.Low (root/8) (-50*theta) (frozenStar.ein g0) :=
  transfer rEin.expr starEin

end Lab
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst
