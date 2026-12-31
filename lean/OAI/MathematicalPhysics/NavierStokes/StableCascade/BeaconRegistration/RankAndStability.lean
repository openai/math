module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.BeaconRegistration.Tuning.BeaconPulse
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.BeaconRegistration.Trill
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Strings.TransportOnSealStrip
import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Interval


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.BeaconRegistration.Tuning

open Analysis.AsymptoticField StableCascade FrameRegistration NominalLaunch VJet Set
open scoped FastCol FastVJet

variable [Scale]

/-! ## Signatures -/

namespace Probe

variable (p : Probe)

variable [par : Params]

/-- Express at radius `r` and promote to full jet depth. At `rm`, this is `nick`. -/
def imprint (r : 𝓡) : Col (VJet 2) →L[𝓡] FieldsAt :=
  (ccut (par.K 1070)).comp (cscale r)

/-- Read in narrow units. -/
def stamp : FieldsAt →L[𝓡] CFrame3 :=
  level⁻¹ • p.test.comp ((cscale rm⁻¹).comp (ccut 2))

section
variable [FarApart]

omit [Scale] in
lemma ample : 2 ≤ par.K 1070 := (Nat.cast_le (α := ℝ)).mp (by push_cast; tfast)

lemma stamp_imprint [HarmColShift] [HarmColAlgebra] (j) :
    p.stamp (imprint rm j) = level⁻¹ • p.test j := by
  change level⁻¹ • p.test (cscale _ (ccut 2 (ccut (par.K 1070) (cscale rm j)))) = _
  rw [ccut_ccut _ ((min_le_left ..).trans ample), ccut_self,
    cscale_cscale, mul_inv_cancel₀ (cpowN_pos _).ne', cscale_one]

lemma imprint_gen [HarmColShift] [HarmColRecovery] [HarmGauge] (j) (l w T) :
    cgen (l, w, rm⁻¹ • T) (imprint rm j) = imprint rm (cgen (l, w, T) j) := by
  conv_rhs => rw [← smul_inv_smul₀ (show rm ≠ 0 by tfast) T]
  simp only [imprint, ContinuousLinearMap.comp_apply, cscale_cgen]
  apply ceval_injective
  funext x
  simp only [ceval_ccut _ ample, ceval_cgen]

lemma imprint_boost [HarmCol] [HarmColShift] [HarmColRecovery] (v) :
    imprint rm (cconstant 2 v) = cconstant (par.K 1070) v := by
  apply ceval_injective
  funext x
  rw [imprint, ContinuousLinearMap.comp_apply, ceval_ccut _ ample,
    ceval_cscale, ceval_cconstant, ceval_cconstant]

end

variable {T T' : 𝓡 → AsymptoticVector3}

abbrev dial : CFrame3 := (1, 0, 0)

/-- Three signatures (time/dilation, rotation, translation). -/
def row (θ : Θ) (T : 𝓡 → AsymptoticVector3) (t : 𝓡) : CFrame3 :=
  tone t • (θ.ell, θ.spin, T t) +
  (θ.q t * deriv tone t + 2 * θ.lam * tone t) • dial

omit [Params] in
lemma regular_row (θ) (h : Regular T) : Regular (row θ T) :=
  (tone_note.reg.smul ((RegularOn.const _).prod ((RegularOn.const _).prod h))).add
    (((((RegularOn.const _).mul .id).add (.const _)).mul tone_note.dot.reg |>.add
      ((RegularOn.const _).mul tone_note.reg)).smul (.const _))

/-- Spatial signature at narrow units. -/
def send : CFrame3 →L[𝓡] FieldsAt :=
  (imprint rm).comp (cgen.flip p.motif)

lemma send_dial : p.send dial = -(imprint rm p.motif) := by
  change imprint rm (cgen dial p.motif) = _
  simp only [dial, motif, map_smul, p.dilate, map_neg, smul_neg]

/-- Perturbation of pulse by the frame (`image`), expressed as
instantaneous spatial generator at the parameters given by `row`, plus boost. -/
def column (θ : Θ) (T T' : 𝓡 → AsymptoticVector3) (t : 𝓡) :=
  p.send (row θ T t) + imprint rm (cconstant 2 (T' t))

lemma regular_column (θ) (h : Regular T) (h' : Regular T') : Regular (p.column θ T T') :=
  ((regular_row θ h).clm p.send).add ((h'.clm _).clm (imprint rm))

/-- Spatial test extracts the parameters, ignoring boost. -/
lemma signature [FarApart] [HarmColShift] [HarmColAlgebra] (θ T T' t) :
    p.stamp (p.column θ T T' t) = row θ T t := by
  change p.stamp (imprint rm (cgen _ p.motif) + _) = _
  rw [← map_add, stamp_imprint, ← map_smul]
  simp only [motif, smul_add, ← map_smul, inv_smul_smul₀ (show level ≠ 0 from (cpowN_pos _).ne'),
    p.read]

/-- At narrow radius, the ambiguity takes precisely this form. `row` incorporates
the two extra terms from the time gauge as a spatial dilation. -/
lemma image_eq [FarApart] [HarmCol] [HarmColShift] [HarmColRecovery] [HarmGauge]
    (θ T T' t) :
    letI := p.flag
    BeaconRegistration.image θ (T t) (T' t) t (song t) (song' t) = p.column θ T T' t := by
  let := p.flag
  have s : song = fun u => tone u • imprint rm p.motif :=
    funext fun _ => map_smul (imprint rm) _ _
  have s' : song' t = deriv tone t • imprint rm p.motif := by
    rw [song', s, ← deriv_as_dirDerivWithin]
    exact ((velocity tone_note.reg t).smul_const _).deriv
  have g : cgen (θ.ell, θ.spin, rm⁻¹ • T t) (imprint rm p.motif)
      = p.send (θ.ell, θ.spin, T t) := imprint_gen ..
  simp only [image, s', s, map_smul, g, column, imprint_boost, row, map_add, p.send_dial,
    smul_neg, ← add_smul, smul_smul, sub_sub]
  rw [sub_eq_add_neg]
  exact add_right_comm ..

/-- Pure spatial dilation, later used for calibrating. -/
abbrev key : Θ := ((0, 0), (1, 0), 0)

lemma solo (t) : p.column key 0 0 t = -(tone t • imprint rm p.motif) := by
  have s : row key 0 t = tone t • dial := by
    simp [row, Θ.ell, Θ.q, dial, Θ.lam, Θ.spin, Θ.beta, Θ.sigma]
  simp only [column, s, map_smul, p.send_dial, Pi.zero_apply, map_zero, add_zero, smul_neg]

end Probe

/-!
## Triangular system for reading frame parameters
-/

section
open Probe

abbrev solveLam (x z : 𝓡) := (2⁻¹ : 𝓡) * (-z - x)

abbrev Readings := CFrame3 × CFrame3 × CFrame3

/-- Formula for the linear reading rule at the moment level. -/
def answer (x y z : CFrame3) : Θ :=
  let l := solveLam x.1 z.1
  ((l, y.1 + z.1 * center), (x.1 - 3 * l, x.2.1), x.2.2)

/-- Solve from signatures tested by flash, glow, glow derivative;
on latter two just use first coordinate. -/
def solve : Readings →ₗ[𝓡] Θ where
  toFun v := answer v.1 v.2.1 v.2.2
  map_add' v w := by
    simp [answer, solveLam]
    exact ⟨⟨by ring, by ring⟩, by ring⟩
  map_smul' c v := by
    simp [answer, solveLam]
    exact ⟨⟨by ring, by ring⟩, by ring⟩

lemma solve_bound {v : Readings} {C : ℝ}
    (hx : ‖v.1‖ ≤ C) (hy : ‖v.2.1‖ ≤ C) (hz : ‖v.2.2‖ ≤ C) :
    ‖solve v‖ ≤ C := by
  change ‖answer ..‖ ≤ C
  unfold answer solveLam
  trop [hx, hy, hz, norm_center]

abbrev phase (θ : Θ) := θ.ell + 2 * θ.lam

variable (θ : Θ) {T : 𝓡 → AsymptoticVector3}

lemma first_note (h : Regular T) :
    sample flash (row θ T) = (phase θ, θ.spin, sample flash T) := by
  let L := phase θ
  rw [sample_flash (z := fun t => (L, θ.spin, T t)) (fun t ht hd => by
    simp [row, dial, L, phase, ht, hd])]
  have nl := flash_note.ni.smul (.const L)
  have ns := flash_note.ni.smul (.const θ.spin)
  have nt := flash_note.ni.smul (h.ni.mono (subset_univ _))
  refine (intervalIntegral_prod nl (ns.prod nt)).trans ?_
  rw [intervalIntegral_prod ns nt]
  exact Prod.ext (sample_flash_eq _)
    (Prod.ext (sample_flash_eq _) rfl)

/-- Exact recovery from ideal moments. -/
lemma decode (h : Regular T) :
    solve (sample flash (row θ T), sample glow (row θ T),
        sample (deriv glow) (row θ T)) = (θ.1, θ.2.1, sample flash T) := by
  let R := phase θ + 2 * θ.lam
  let y t := (row θ T t).1
  obtain ⟨b, c⟩ := sample_glow (y := y) (r := R) (b := θ.beta) (fun t ht hd => by
    simp [y, row, dial, R, phase, ht, hd, Θ.q]
    ring)
  have n := (regular_row θ h).ni.mono (subset_univ span)
  have fst {φ} (hφ : Note φ) : (sample φ (row θ T)).1 = sample φ y :=
    (intervalIntegral_clm (hφ.ni.smul n) (.fst ..)).symm
  change answer .. = _
  rw [first_note θ h, answer, fst glow_note, fst glow_note.dot, b, c]
  have t : solveLam (phase θ) (-R) = θ.lam := by unfold R solveLam; ring
  rw [t, neg_mul, add_comm _ θ.beta, add_neg_cancel_right,
    show phase θ - 3 * θ.lam = θ.sigma by unfold phase Θ.ell; ring]
end

/-!
## Beacon reading mechanism

Take moments on narrow units, then apply spatial tests, then solve.
This order also exposes stability against weak mismatch.
-/

section
open Strings MCad Hyper

lemma head_start : 0.102 ≤ start := by norm_num [start]

lemma stop_mem : stop ∈ strip :=
  ⟨head_start.trans gap.le, le_trans (by norm_num [stop]) Age.C.good.one_lt_last.le⟩

lemma start_stop : start ∈ uIcc 0.102 stop := mem_uIcc_of_le head_start gap.le

lemma span_strip : span ⊆ strip :=
  range_sub (range_sub View.seal_strip stop_mem start_stop) stop_mem

lemma span_inside {t : Tm} (ht : t.Moderate) (h : t.col ∈ Ioo start stop) :
    t ∈ Beacon.span :=
  ⟨((projectsTo_ofScientific ..).lt ht.represents h.1).le,
    ht.represents.lt (projectsTo_ofScientific ..) h.2⟩

variable [par : Params]

namespace Note

def weight (φ : 𝓡 → 𝓡) (t : 𝓡) := φ t • resize.toLinearMap

variable {φ : 𝓡 → 𝓡} (hf : Note φ)
include hf

lemma moves : Moves (weight φ) :=
  (hf.reg.ni.after NearlyInternalOn.id.fst).smul (NearlyInternalOn.id.snd.clm resize)

/-- Resize to narrow and integrate against one test. -/
def moment (hf : Note φ) : Fields →ₗ[𝓡] FieldsAt :=
  (ii start stop).toLinearMap.comp hf.moves.wire

lemma ni_moment : NearlyInternal hf.moment :=
  (ni_ii.after ((NearlyInternalOn.const start).prod
    ((NearlyInternalOn.const stop).prod hf.moves.wire_ni)) : _)

lemma at_time (k) {t} (ht : t ∈ colRange span) :
    hf.moves.wire k t = φ t.col • resize (k t) := by
  rw [Moves.wire_apply, clip_eq ⟨ht.1, span_strip ht.2⟩]
  rfl

lemma congr {k g : Fields} (h : EqOn k g Beacon.span) :
    hf.moment k = hf.moment g := by
  refine ii_congr fun t ht => ?_
  rw [hf.at_time k ht, hf.at_time g ht]
  by_cases c : t.col ∈ Ioo start stop
  · rw [h (span_inside ht.1 c)]
  · rw [hf.off c, zero_smul, zero_smul]

variable [FarApart] [HarmColShift]

lemma affordable (t x) : ‖weight φ t x‖ ≤ 1 * ‖x‖ := by
  change ‖φ t • resize x‖ ≤ _
  trop [norm_resize_le_one, (hf.jet t).norm]

lemma pace : Pace (weight φ) (fun t x => weight (deriv φ) t x) 1 :=
  ⟨hf.moves, zero_le_one, fun t _ => hf.affordable t, fun t _ => hf.dot.affordable t,
    fun t _ x => ((velocity hf.reg t).smul_const (resize x)).hasDerivWithinAt⟩

lemma price {k : Fields} {C} (hk : Buoy k stop C) :
    ‖hf.moment k‖ ≤ C := by
  have b := hf.pace.carry hk
  rw [one_mul] at b
  change ‖ii start stop (hf.moves.wire k)‖ ≤ _
  rw [← ii_sub 0.102]
  trop [b.cost _ right_mem_uIcc, b.cost _ start_stop]

end Note

namespace Probe

variable (p : Probe)

def listen {φ} (h : Note φ) : Fields →ₗ[𝓡] CFrame3 :=
  p.stamp.toLinearMap.comp h.moment

lemma ni_listen {φ} (h : Note φ) : NearlyInternal (p.listen h) :=
  h.ni_moment.clm p.stamp

def readings : Fields →ₗ[𝓡] Readings :=
  (p.listen flash_note).prod ((p.listen glow_note).prod (p.listen glow_note.dot))

/-- Complete reading rule. -/
def testBeat : Fields →ₗ[𝓡] Θ := solve.comp p.readings

lemma ni_beat : NearlyInternal p.testBeat :=
  have n : NearlyInternal p.readings := (p.ni_listen _).prod ((p.ni_listen _).prod (p.ni_listen _))
  n.linear solve

lemma agree {k g : Fields} (h : EqOn k g Beacon.span) :
    p.testBeat k = p.testBeat g :=
  have e {φ} (hf : Note φ) : p.listen hf k = p.listen hf g :=
    congrArg p.stamp (hf.congr h)
  have b : p.readings k = p.readings g := Prod.ext (e _) (Prod.ext (e _) (e _))
  congrArg solve b

variable [FarApart] [HarmColShift]

lemma fee {v : FieldsAt} {C} (h : ‖v‖ ≤ C) :
    ‖p.stamp v‖ ≤ stepFee 545 * C := by
  change ‖level⁻¹ • p.test (cscale _ (ccut 2 v))‖ ≤ _
  have e : ‖level⁻¹‖ ≤ stepFee 545 := by tfast
  trop [e, p.norm_test, norm_cscale_le_one (r := rm⁻¹) (by tfast) 2, norm_ccut_le (par.K 1070) 2, h]

lemma price {k : Fields} {C} (hk : Buoy k stop C) :
    ‖p.testBeat k‖ ≤ stepFee 545 * C :=
  show ‖solve (p.readings k)‖ ≤ _ from
  have e {φ} (hf : Note φ) : ‖p.listen hf k‖ ≤ _ := p.fee (hf.price hk)
  solve_bound (e _) (e _) (e _)

def beat : Fields →L[𝓡] Θ :=
  p.testBeat.mkContinuous _ (fun _ => p.price (.of_norm stop_mem le_rfl))

variable [HarmCol] [HarmColAlgebra] [HarmColRecovery] [HarmGauge]

/-- Stability against weak errors. Apply exact recovery, express the ideal row
moments as stamp on moments of the column, then all errors pass through the
stamp and the moment-integral. -/
lemma stable (k : Fields) (θ : Θ) {T T' : 𝓡 → AsymptoticVector3} {C : ℝ}
    (t : Regular T) (t' : Regular T') (h : letI := p.flag; mismatch k θ T T' C) :
    ‖p.beat k - (θ.1, θ.2.1, sample flash T)‖ ≤ stepFee 545 * C := by
  change ‖solve (p.readings k) - _‖ ≤ _
  rw [← decode θ t, ← map_sub]
  suffices ∀ {φ} (hf : Note φ),
      ‖p.listen hf k - sample φ (row θ T)‖ ≤ stepFee 545 * C from
    solve_bound (this _) (this _) (this _)
  intro φ hf
  let := p.flag
  have n := hf.ni.smul ((p.regular_column θ t t').ni.mono (subset_univ span))
  have tr := traces_ofCurve n
  have sig : sample φ (row θ T) = p.stamp (ii start stop
      (ofCurve start stop fun s => φ s • p.column θ T T' s)) := by
    rw [tr.ii_eq_intervalIntegral_colRange]
    refine Eq.trans (intervalIntegral_congr ?_) (intervalIntegral_clm n p.stamp)
    intro s _
    beta_reduce
    rw [map_smul, p.signature]
  change ‖p.stamp (ii _ _ _) - _‖ ≤ _
  rw [sig, ← map_sub, ← map_sub]
  refine p.fee ?_
  refine h φ hf.reg hf.jet (fun _ hs => hf.off hs) _ (fun s hs => ?_)
  have hs' : s ∈ colRange span := by rwa [span_eq]
  simp only [MCad.sub_apply, hf.at_time k hs', tr s hs', smul_sub, p.image_eq]

end Probe
end

/-!
## Calibrated chime

The negative of the beacon pulse gives pure fixed-time dilation (quadratic
homogeneity). Present it as a wide-units history.
-/

namespace Probe

open Hyper MCad

lemma inside {t : Tm} (h : clipCol start stop t ∈ Ioo start stop) :
    t.Moderate ∧ t.col ∈ Ioo start stop := by
  rw [clipCol, max_eq_right gap.le, min_eq_left gap.le] at h
  split at h
  · refine ⟨by assumption, ?_⟩
    simpa [mem_Ioo, gap] using h
  · split at h <;> simp at h

variable [par : Params] (p : Probe)

def hum (t : 𝓡) : FieldsAt :=
  -(tone t • imprint Rc p.motif)

def chime : Fields :=
  ofCurve start stop p.hum

lemma regular_hum : Regular p.hum :=
  (tone_note.reg.smul (.const _)).neg

lemma silence {t} (ht : t ∉ Ioo start stop) : p.hum t = 0 := by
  rw [hum, tone_note.off ht, zero_smul, neg_zero]

lemma play (t) : p.chime t = p.hum (clipCol start stop t) :=
  ofCurve_apply (p.regular_hum.ni.mono (subset_univ _)) t

lemma chime_off : EqOn p.chime 0 Beacon.spanᶜ := by
  intro t ht
  rw [p.play]
  exact p.silence fun h => ht (span_inside (inside h).1 (inside h).2)

lemma play_of {t : Tm} (ht : t.Moderate) : p.chime t = p.hum t.col := by
  rw [p.play]
  by_cases h : t.col ∈ Ioo start stop
  · rw [clipCol_eq ⟨ht, mem_uIcc_of_le h.1.le h.2.le⟩]
  · rw [p.silence h]
    exact p.silence fun e => h (inside e).2

variable [FarApart] [HarmColShift]

lemma price_hum (t) : JetBound unit p.hum t (stepFee 545) := by
  refine ((tone_note.jet t).smul_one_left (.const_of ?_)).neg
  change ‖ccut (par.K 1070) (cscale Rc p.motif)‖ ≤ _
  trop [norm_ccut_le 2 (par.K 1070), norm_cscale_le 2 Rc, p.damping]

omit [FarApart] in
lemma solo_chime {t : Tm} (ht : t.Moderate) :
    resize (p.chime t) = p.column key 0 0 t.col := by
  simp only [p.play_of ht, hum, p.solo, map_neg, map_smul, resize, imprint,
    ContinuousLinearMap.comp_apply, ← ccut_cscale, cscale_cscale,
    mul_div_cancel₀ rm (show Rc ≠ 0 from (cpowN_pos _).ne')]

lemma calibrate [HarmCol] [HarmColAlgebra] [HarmColRecovery] [HarmGauge] : p.beat p.chime = key := by
  let := p.flag
  have m : mismatch p.chime key 0 0 0 := by
    intro φ _ _ _ f hf
    suffices EqOn f (0 : Fields) (colRange span) by
      rw [ii_congr this, map_zero, norm_zero]
    rw [span_eq]
    intro t ht
    rw [hf t ht, p.image_eq, p.solo_chime ht.1, sub_self, smul_zero, MCad.zero_apply]
  have s := p.stable _ _ (T := 0) (T' := 0) (.const _) (.const _) m
  have z : sample flash (0 : 𝓡 → AsymptoticVector3) = 0 :=
    sample_flash_eq _
  rw [mul_zero, z] at s
  exact sub_eq_zero.mp (norm_le_zero_iff.mp s)

end Probe

end StableCascade.BeaconRegistration.Tuning

/-! ## Assembly -/

public section
namespace StableCascade.BeaconRegistration

open Analysis.AsymptoticField NominalLaunch PacketTravel FrameRegistration Tuning
open scoped FastCol FastVJet

class Passage [Scale] [Params] [Insignia] : Prop where
  crossing [Main] [Embossed] : CanCross

theorem tune [HarmTheory] [HarmCol] [HarmGauge] [HarmColShift] [HarmColAlgebra]
    [HarmColRecovery] : WStep (HarmonicTransfer.FarApart)
    (Insignia Insignia.Ready Beacon Beacon.Price Passage : Trill) := by
  filter_upwards
  intros
  obtain ⟨p⟩ := probe
  let := p.flag
  let : Beacon := ⟨p.beat, flash, p.chime⟩
  refine ⟨p.flag, p.ready, inferInstanceAs Beacon, ?_,
    ⟨p.crossing inferInstance⟩, ⟨p.contrast, p.quiet, p.stable⟩⟩
  exact {
    ni := p.ni_beat
    price := fun h => p.price (.of_thin stop_mem h)
    congr := p.agree
    lobe_regular := flash_note.reg
    lobe_small := flash_note.jet
    lobe_off := fun _ h => flash_note.off (fun e => h (Set.Ioo_subset_Icc_self e))
    lobe_intervalIntegral := flash_mass
    chime_beat := p.calibrate
    chime_off := p.chime_off
    chime_regular := ⟨p.hum, p.regular_hum, fun _ h => p.play_of h, p.price_hum⟩
  }

theorem crossing : WStep (Passage Embossed) (: CanCross) := by
  filter_upwards
  intros
  exact Passage.crossing

end StableCascade.BeaconRegistration

end

end

end OAI.MathematicalPhysics.NavierStokes
