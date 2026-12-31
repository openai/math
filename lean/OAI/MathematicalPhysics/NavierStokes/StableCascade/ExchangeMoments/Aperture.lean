module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Confluence
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Matting
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Studio
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Deployment
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Results
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Accounting


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ExchangeMoments

open Analysis.AsymptoticField Set Filter Topology

/-!
## Clean cutoff for GT velocity

A convenient exact descent through some of the aperture measurements,
and an ingredient for the shell approximation in the decoding argument.
In Main we need agreement up to (transition + one margin).
-/

section

variable [Scale]

open Activation CapsuleExposure ReturnCalibration StableCascade Tests

variable [p : Params]
open scoped FastCol

abbrev duration := Real.exp (-p.S 207.95)

structure Shimmer (f : Fax.X) (x : AsymptoticVector3) (r A : ℝ) (endTime : 𝓡 → Prop)
    (g : 𝓡 → AsymptoticVector3) : Prop where
  reg : Regular g
  low : ∀ t, JetBound {v | ‖v‖ ≤ r} g t A
  startup {t} : t ≤ 0.005 → g t = 0
  exact (t : Hyper ℝ) : t.Moderate → endTime t.col → g t.col = screen f t x

variable [Cuts]

def byThen (t : 𝓡) : Prop := t ≤ tb.col + margin.col

def Sparkle (f : Fax.X) :=
  ∀ x ∈ stars, ∃ g, Shimmer f x duration (tier 300) byThen g

end

/-!
## From a silken probe

Cut off at both ends of the silken interval; enough room for
absolute jet radii even in the cutoff region.
-/

section

variable [Scale]

open CapsuleExposure ReturnCalibration
open scoped FastCol

variable {A B D s : 𝓡} {r : ℝ}

def hat (A B D s : 𝓡) := cramp (A + D) D s * (1 - cramp (B - 2 * D) D s)

theorem hat_zero (hd : 0 < D) (h : s ∉ Icc (A + D) (B - D)) : hat A B D s = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · rw [hat, cramp.left hd h.le, zero_mul]
  · rw [hat, cramp.right (a := B - 2 * D) hd (by linarith), sub_self, mul_zero]

theorem hat_one (hd : 0 < D) (h : s ∈ Icc (A + 2 * D) (B - 2 * D)) :
    hat A B D s = 1 := by
  rw [hat, cramp.right hd (by linarith [h.1]), cramp.left hd h.2, sub_zero, mul_one]

theorem hat_regular : Regular (hat A B D) :=
  (cramp.reg _ _).mul ((RegularOn.const _).sub (cramp.reg _ _))

theorem hat_jet (hr : r ≤ ‖D‖) :
    JetBound {v | ‖v‖ ≤ r} (hat A B D) s 1 :=
  (cramp.jetNorm hr).mul_one_left ((JetBound.const_of norm_one.le).sub_same (cramp.jetNorm hr))

theorem inset (hd : 0 < D) : Icc (A + D) (B - D) ⊆ Ioo A B :=
  Icc_subset_Ioo (lt_add_of_pos_right _ hd) (sub_lt_self _ hd)

theorem hat_inside (hd : 0 < D) (h : hat A B D s ≠ 0) : s ∈ Ioo A B :=
  inset hd (Classical.byContradiction (h <| hat_zero hd ·))

theorem hat_price {u : 𝓡 → AsymptoticVector3} {M : ℝ}
    (h : RegularOn u (Ioo A B)) (hd : 0 < D) (hm : 0 ≤ M) (hr : r ≤ ‖D‖)
    (hj : ∀ s ∈ Icc (A + D) (B - D), JetBound {v | ‖v‖ ≤ r} u s M) :
    let g s := hat A B D s • u s
    Regular g ∧ ∀ s, JetBound {v | ‖v‖ ≤ r} g s M := by
  intro g
  let U := Icc (A + D) (B - D)
  have hv : OpenRep Uᶜ := kSet_Icc.cSet.openRep_compl
  have hz : EqOn g (fun _ => 0) Uᶜ := by
    intro s hs; unfold g; rw [hat_zero hd hs, zero_smul]
  refine ⟨(((hat_regular.mono (subset_univ _)).smul h).union
    ((RegularOn.const _).congr hz) (OpenRep.Ioo _ _) hv).mono ?_, ?_⟩
  · exact fun s _ => (Classical.em (s ∈ U)).imp (fun h => inset hd h) id
  · intro s
    by_cases hu : s ∈ U
    · exact (hat_jet hr).smul_one_left (hj _ hu)
    · exact (JetBound.zero hm).congr
        (hz.eventuallyEq_of_mem (hv.isOpen.mem_nhds hu))

variable [Params] {a b : Hyper ℝ} {R M : ℝ}

/-- May need agreement even through interval endpoints by darkness
of the tape; interior pad where agreement isn't required
can be handled by spare interval length instead. -/
theorem shimmering {f : Fax.X} {x : AsymptoticVector3} {sc : 𝓡 → Prop}
    (h : SilkFee a b R (fun t => screen f t x) M)
    (hab : Span a b) (hd : 0 < D) (hR : R ∈ Icc 0 1)
    (hr : r ≤ R * ‖D‖) (hm : 0 ≤ M) (he : 0.005 ≤ a.col)
    (hoff : ∀ t : Hyper ℝ, t.Moderate → sc t.col →
      t.col ∉ Icc (a.col + 2 * D) (b.col - 2 * D) → screen f t x = 0) :
    ∃ g, Shimmer f x r M sc g := by
  have hs : r ≤ ‖D‖ := hr.trans (mul_le_of_le_one_left (norm_nonneg _) hR.2)
  obtain ⟨reg, low⟩ := hat_price h.reg hd hm hs fun s hu => by
    have hb : ‖D‖ ≤ min ‖s - a.col‖ ‖s - b.col‖ := by
      rw [norm_sub_rev s b.col]
      exact le_min (norm_mono hd.le (by linarith [hu.1]))
        (norm_mono hd.le (by linarith [hu.2]))
    refine (h.jet (inset hd hu)).mono_set ?_
    exact fun _ hw => le_trans hw (hr.trans (mul_le_mul_of_nonneg_left hb hR.1))
  refine ⟨_, reg, low, ?_, ?_⟩
  · intro s hu
    rw [hat_zero hd (fun h => (inset hd h).1.not_ge (hu.trans he)), zero_smul]
  · intro t ht hu
    by_cases hn : hat a.col b.col D t.col = 0
    · rw [hn, zero_smul]
      refine (hoff t ht hu fun hc => ?_).symm
      absurd (hat_one hd hc).symm.trans hn
      exact one_ne_zero
    · have hi := hat_inside hd hn
      have ht' : t ∈ Ico a b :=
        ⟨le_of_not_gt (fun hlt => hi.1.not_ge (ht.col_le hab.left hlt.le)),
          lt_of_not_ge (fun hle => hi.2.not_ge (hab.right.col_le ht hle))⟩
      rw [h.pay ht']
      by_cases hc : t.col ∈ Icc (a.col + 2 * D) (b.col - 2 * D)
      · rw [hat_one hd hc, one_smul]
      · rw [hoff t ht hu hc, smul_zero]

end

/-!
## Timing of corner values
-/

section

variable [Scale]

open CapsuleExposure Activation WakeConstruction Aura RegularStages
open scoped FastCol

private theorem resting {A B : VS} {f : A ⇝ B} {x} (h : f.Ok x) :
    f.At (Dot.rest x) (f.run (Dot.rest x)) :=
  ⟨h, rfl⟩

variable [Params] [Width] [Gates]

variable [Hush] [Clipped]

theorem rests_minus {a b c} (h : Triple 0 a b c) {t : Hyper ℝ} (ht : t ∉ Ico 0.030 0.042) :
    SmTime.trace (a + b + c) t = 0 := by
  obtain ⟨k, hok, rfl⟩ := h.entry
  obtain ⟨q, hq, rfl⟩ := h.exit
  obtain ⟨s, y, hy, rfl⟩ := h.forge
  have ha : (Gates.enter .late).out (0, k) = 0 :=
    congrArg Prod.fst (Hush.enter (resting hok) rfl)
  have hc : (Gates.expose.out (0, q)).1 = 0 :=
    congrArg Prod.fst (Hush.expose (resting hq) rfl)
  rw [ha, hc, zero_add, add_zero]
  exact (Clipped.minusFlash (resting hy)).val ht

end

/-!
## Through corner cuts into Dawn
-/

section

open Activation Tests CapsuleExposure ReturnCalibration
open scoped FastCol

section
variable [Scale] [p : Params]

variable [HarmonicTransfer.FarApart]

omit [HarmonicTransfer.FarApart] in
theorem film {f : Fax.X} {t} (h : SmTime.trace f t = 0) (x) : screen f t x = 0 := by
  rw [screen, h]
  exact eval_zero (by decide) _

variable [Width] [Gates]

theorem lamp [Aura.Clipped] [Room] [Hush] {a b c} (h : Aura.Triple 0 a b c) (x) :
    ∃ g, Shimmer (a + b + c) x edge (tier 300) (fun _ => True) g := by
  have wp := (Room.matting h ⟨by tfast, le_rfl⟩ (Submodule.zero_mem _) dark_bell).1
  let D := cpowN (-p.S 140)
  have sp : Span 0.020 0.055 := by
    rw [← Hyper.std_ofScientific, ← Hyper.std_ofScientific]
    exact (fixed_short (by norm_num)).toSpan
  refine shimmering ((wp.slice (by tfast) (by tfast)).mono (by tfast)) sp
    (D := D) (by tfast) ⟨by tfast, by tfast⟩ (by tfast) (by tfast)
    (by rw [Hyper.col_ofScientific]; norm_num) ?_
  intro t ht _ hn
  apply film
  refine rests_minus h fun hc => hn ?_
  have hl := (Hyper.moderate_ofScientific ..).col_le ht hc.1
  have hu := ht.col_le (Hyper.moderate_ofScientific ..) hc.2.le
  simp only [Hyper.col_ofScientific] at hl hu ⊢
  have hd : D ≤ 1 / 10000 := by unfold D; tfast
  exact ⟨by linarith only [hl, hd], by linarith only [hu, hd]⟩

variable [Cuts] [Cuts.OK]
variable [Screens] [Engine] [Pace] [WakeConstruction.Palette]
variable [Repinning.Base] [Coupon] [AmbientField.StageMaps]

theorem dawn [Joined] {x a b c M}
    (hx : Stamp x) (h : Aura.Trio sunrise a b c M) (ho : Engine.run.Ok (M, env x)) :
    Sparkle (a + b + c + Engine.run.out (M, env x)) := by
  let D := cpowN (-p.S 207.98)
  intro y hy
  refine shimmering (((Joined.clip hx h ho).2 y hy).mono (by tfast)) limit_span
    (D := D) (by tfast) ⟨by tfast, by tfast⟩ (by tfast) (by tfast)
    (by rw [Hyper.col_ofScientific]; norm_num) ?_
  intro t ht he hn
  have ht' : t ≤ 0.132 := by
    refine le_of_not_ge fun hh => hn ?_
    have hl := (Hyper.moderate_ofScientific ..).col_le ht hh
    simp only [Hyper.col_ofScientific, limit_col] at hl ⊢
    have hd : D ≤ 1 / 10000 := by unfold D; tfast
    have hs : 2 * D ≤ margin.col := by rw [rep_margin.col]; unfold D; tfast
    unfold byThen at he
    exact ⟨by linarith only [hl, hd], by linarith only [he, hs]⟩
  apply film
  rw [map_add, MCad.add_apply, (Joined.clip hx h ho).1.start ht',
    warm ho (ht'.trans_lt (by norm_num)), zero_add]

end

end

/-!
## Early slit assessment from clean measurements
-/

section

section
variable [Scale]

open Repinning StableCascade Tests ReturnCalibration
open scoped FastCol

variable [Params] [Return.Baseline]

theorem dawn_of {f : CapsuleExposure.Fax.X} {m : 𝓡} {r A} {sc} {s : Set AsymptoticVector3}
    (h : ∀ x ∈ s, ∃ g, Shimmer f x r A sc g)
    (send : ∀ x ∈ VJet.cshell, sendAt x ∈ s)
    (watch : ∀ u ∈ early m, Repinning.watch u ⊆ s)
    (rate : edge ≤ r) (byThen : ∀ u ∈ early m, sc u) :
    Dawn m f := by
  choose! g hg using h
  refine ⟨fun t x => g x t, ?_, ?_, ?_⟩
  · intro x hx
    have hs := hg _ (send x hx)
    exact ⟨hs.reg.mono (subset_univ _), A,
      fun t _ => (hs.low t).mono_set (fun _ hv => le_trans hv rate)⟩
  · intro t _ ht x hx
    exact (hg _ (send x hx)).startup (ht.trans (by norm_num [Ports.startup]))
  · intro t ht ht' x hx
    exact ((hg _ (watch _ ht' hx)).exact t (Age.slow_of_life ht).moderate (byThen _ ht')).symm

variable [FarApart]

omit [Return.Baseline] in
theorem sent {x} (hx : x ∈ VJet.cshell) : sendAt x ∈ stars := by
  rw [stars, mem_ofPred, norm_sendAt hx]
  constructor <;> tfast

theorem scene {t : 𝓡} (ht : t ≤ 0.30) : watch t ⊆ stars := by
  rintro _ (⟨x, hx, rfl⟩ | ⟨hv, -⟩ | ⟨-, x, hx, rfl⟩ | ⟨hl, -⟩)
  · exact sent hx
  · have h : 0.99 < t := Ports.ExposureLaw.later (Ports.ExposureLaw.phi hv)
    exact (ht.not_gt (lt_trans (by norm_num) h)).elim
  · rw [stars, mem_ofPred, norm_side hx]
    constructor <;> tfast
  · exact (ht.not_gt (TwoRegionControl.watch.reset_back.trans_le hl.1)).elim

variable [Cuts]

omit [Return.Baseline] in
lemma of_early {m : 𝓡} (hm : m ≤ tb.col) {u} (hu : u ∈ early m) : byThen u := by
  unfold byThen
  exact ((hu.2.trans_le hm).upper
    (by rw [rep_margin.col]; exact lt_add_of_pos_right _ (cpowN_pos _))
    (by rw [add_sub_cancel_left, rep_margin.col]; tfast)).le

variable [Cuts.OK]

omit [Return.Baseline] [FarApart] in
lemma short {u} (hu : byThen u) : u ≤ 0.30 := by
  apply le_trans hu
  rw [← moderate_tb.col_add moderate_margin, ← Hyper.col_ofScientific]
  apply (moderate_tb.add moderate_margin).col_le (Hyper.moderate_ofScientific ..)
  linarith [Cuts.OK.b, margin_pos]

end

open StableCascade Tests ReturnCalibration Activation

public theorem breakStep : WStep
    (HarmonicTransfer.FarApart Return.Baseline Tests.Cuts Cuts.OK Width CapsuleExposure.Gates
      Screens Engine WakeConstruction.Palette Repinning.Base Coupon AmbientField.StageMaps
      Aura.Clipped Room CapsuleExposure.Hush Pace Joined) (: Serene) := by
  filter_upwards with p
  intros
  constructor
  · intro _ _ _ h m
    exact dawn_of (s := univ) (fun x _ => lamp h x)
      (fun _ _ => trivial) (fun _ _ => subset_univ _) le_rfl (fun _ _ => trivial)
  · intro _ _ _ _ _ hx h ho m hm
    exact dawn_of (dawn hx h ho)
      (fun _ hx => sent hx)
      (fun _ hu => scene (short (of_early hm hu)))
      (by tfast) (fun _ => of_early hm)

end

/-!
## Slow nominal echo

One blend, made just after the transition time. The strong window
stops earlier, so there the blended signal is literal.
-/

section

variable [Scale]

open BeaconRegistration StableCascade SensingAperture Tests ReturnCalibration
open scoped FastCol

variable [p : Params]

abbrev lengthD : 𝓡 := (TwoRegionControl.power 205)⁻¹
abbrev radius := Real.exp (-p.S 204.5)

variable [FarApart] [Cuts] [Cuts.OK]

omit [Cuts] [Cuts.OK] in
theorem margin_clean : (0 : 𝓡) < margin.col := by rw [rep_margin.col]; tfast

omit [FarApart] in
theorem afterTi : ti.col + margin.col ≤ tb.col := by
  rw [← moderate_ti.col_add moderate_margin]
  apply (moderate_ti.add moderate_margin).col_le moderate_tb
  linarith [Cuts.OK.iv, tv_lt_tb, margin_pos]

def atTi : Stops where
  strong := ti.col
  lower := by
    rw [← Hyper.col_ofScientific]
    exact (Hyper.moderate_ofScientific ..).col_le moderate_ti (le_trans (by norm_num) ti_lower.le)
  upper := by
    have hm : (TwoRegionControl.power 206)⁻¹ ≤ margin.col := by rw [rep_margin.col]; tfast
    have hu := short (u := tb.col) (le_add_of_nonneg_right margin_clean.le)
    exact le_sub_iff_add_le.mpr ((add_le_add_right hm _).trans (afterTi.trans hu))

theorem earlyStop {t} (ht : t ∈ buffer atTi false) : t ≤ tb.col :=
  le_trans ht.2 ((add_le_add le_rfl
    (show guardTime ≤ margin.col from by rw [rep_margin.col]; tfast)).trans afterTi)

abbrev hTop := hat tb.col veilEnd lengthD

theorem taken {t} (ht : t ∈ buffer atTi true) (hl : ¬ byThen t) : hTop t = 1 := by
  have hd : 2 * lengthD ≤ margin.col := by rw [rep_margin.col]; tfast
  have hg : guardTime ≤ (TwoRegionControl.power 206)⁻¹ / 4 := by tfast
  have hD : 2 * lengthD ≤ (TwoRegionControl.power 206)⁻¹ / 4 := by tfast
  refine hat_one (by tfast) ⟨(add_le_add le_rfl hd).trans (le_of_not_ge hl), ht.2.trans ?_⟩
  change (0.30 - (TwoRegionControl.power 206)⁻¹) + _ ≤ veilEnd - _
  unfold veilEnd
  linarith only [hg, hD]

/-- Blend: readings agree with `g` up to `byThen`; ramp into
the late approximation strictly within that range but already
after the strong observation. -/
theorem pale {f : CapsuleExposure.Fax.X} {x g}
    (hg : Shimmer f x duration (tier 300) byThen g)
    (hm : Mist (fun t => screen f t x)) :
    ∃ k, LowEcho atTi (fun t => screen f t x) k := by
  obtain ⟨h, rh, jh, ch⟩ := hm
  have cost (s) : JetBound {v | ‖v‖ ≤ radius} g s tint := by
    refine ((hg.low s).mono_set ?_).mono (by tfast)
    exact fun _ hv => le_trans hv (show radius ≤ duration from by tfast)
  have hd : 0 < lengthD := by tfast
  have hr : radius ≤ ‖lengthD‖ := by tfast
  obtain ⟨reg, jet⟩ := hat_price ((hg.reg.mono (subset_univ _)).sub rh)
    hd (show 0 ≤ tint from by tfast) hr fun s hs =>
      (cost s).sub_same (jh s (inset hd hs))
  refine ⟨_, hg.reg.sub reg, ?_, ?_⟩
  · exact fun t _ => ((cost t).sub_same (jet t)).mono_set (fun _ hv =>
      le_trans hv (show Real.exp (-4 / 5 * p.S 195) ≤ radius from by tfast))
  · rintro i t ⟨ht, hb⟩
    change ‖screen f t x - (g t.col - hTop t.col • (g t.col - h t.col))‖ ≤ _
    by_cases hl : byThen t.col
    · rw [hg.exact t ht hl, sub_sub_cancel]
      by_cases he : hTop t.col = 0
      · rw [he, zero_smul, norm_zero]
        exact Real.exp_nonneg _
      have hv := hat_inside hd he
      cases i
      · exact (hv.1.not_ge (earlyStop hb)).elim
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hat_jet hr).norm).trans
          ((ch t ht hv).trans (by tfast))
    · cases i
      · exact (hl ((earlyStop hb).trans (le_add_of_nonneg_right margin_clean.le))).elim
      · have he := taken hb hl
        have hv := hat_inside hd (he ▸ one_ne_zero : hTop t.col ≠ 0)
        rw [he, one_smul, sub_sub_cancel]
        exact (ch t ht hv).trans (by tfast)

variable [Width] [Activation.Screens] [RegularStages.Epoch]

theorem outer (h : Sparkle RegularStages.Epoch.film.main.val)
    (hm : ∀ x, ‖x‖ = ‖innerRing‖ → Mist (fun t => screen RegularStages.Epoch.film.main.val t x)) :
    Outer := by
  refine ⟨atTi, sub_le_self _ margin_clean.le, fun x hx => ?_⟩
  have he : x ∈ stars := ⟨hx.ge, hx.trans_le (by tfast)⟩
  obtain ⟨g, hg⟩ := h x he
  exact pale hg (hm x hx)

end

/-!
## GT receipt for the home film
-/

section

open BeaconRegistration Tests Cage ReturnCalibration Activation RegularStages Aura WakeConstruction
open scoped FastCol

public theorem outerStep : WStep
    (HarmonicTransfer.FarApart Cuts Cuts.OK Basin Misted Width
      Coupon Coins Repinning.Base Screens Activation.Script
      AmbientField.StageMaps Engine Near Studio Palette Awards Studio.Opened Home HomeReady Sun Moon
      Studio.Offering Epoch AtNoon CapsuleExposure.Gates Greeting Joined Pace) (: Outer) := by
  filter_upwards
  intros
  apply outer
  all_goals
    rw [AtNoon.main, Studio.Offering.main]
    let x := Home.address
    let p := Studio.swatch x
    have hx : Ready x := HomeReady.ready
    have h : Trio sunrise Studio.enter Studio.flash p.1 p.2 :=
      ⟨⟨Greeting.entered, Greeting.flashed⟩, _, Studio.Opened.inked hx, rfl⟩
  · exact dawn hx.pack h (Studio.Opened.filled hx)
  · intro y hy
    refine (Misted.mist y hy).inherit ?_
    intro t ht hm
    have hl : (0.18 : Hyper ℝ) ≤ t := by
      apply le_of_not_gt
      intro hlt
      have he : t ≤ tb := hlt.le.trans tb_lower.le
      exact hm.1.not_ge (ht.col_le moderate_tb he)
    have hw : Awake x.2 p.2 := Awards.awake (Studio.Opened.inked hx)
    have off : SmTime.trace (Studio.page x) t = 0 :=
      (Joined.clip hx.pack h (Studio.Opened.filled hx)).1.finish hl
    change ‖screen (Studio.live x) t y - Basin.wind _ _‖ ≤ _
    rw [norm_sub_rev, Studio.live, screen, map_add, MCad.add_apply, off, zero_add]
    exact Near.near hx hw t ht hm y hy

end

end StableCascade.ExchangeMoments

end

end OAI.MathematicalPhysics.NavierStokes
