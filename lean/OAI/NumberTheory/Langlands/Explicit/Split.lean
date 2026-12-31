module

public import OAI.NumberTheory.Langlands.Explicit.Band
import OAI.Analysis.Langlands.FourierBasic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Two-sided meromorphic continuation criterion

Combine waves admitting a left/right splitting with transforms continuing each
other up to sign. When the result is bounded at both ends it satisfies the band
criterion.
-/

@[expose] public section
noncomputable section

open Complex Filter Set MeasureTheory
open scoped Real Topology

namespace OAI.NumberTheory.Langlands.Explicit

open Analysis.Langlands

structure HalfLocal (F : ℝ → ℂ) : Prop where
  measurable : Measurable F
  bounded (a b : ℝ) : ∃ C : ℝ, ∀ y ∈ Icc a b, ‖F y‖ ≤ C
  vanishes : ∀ᶠ y in atBot, F y = 0

/-- Splits into two half-waves, continuous in total, with transforms far right
and far left continuing up to sign. -/
def Splits (X : ℝ → ℂ) (r : ℂ → ℂ) : Prop :=
  Continuous X ∧ ∃ F G f, HalfLocal F ∧ HalfLocal G ∧ (∀ y, X y = F y + G (-y)) ∧
    SimpleMer f r ∧
    (∀ᶠ z in comap re atTop, LaplaceIntegrable F (-z) ∧ laplace F (-z) = f z) ∧
    (∀ᶠ z in comap re atBot, LaplaceIntegrable G z ∧ laplace G z = -f z)

namespace HalfLocal

variable {F G : ℝ → ℂ}

lemma of_continuous (hd : Continuous F) (hv : ∀ᶠ y in atBot, F y = 0) :
    HalfLocal F :=
  ⟨hd.measurable, fun _ _ ↦ isCompact_Icc.exists_bound_of_continuousOn hd.continuousOn, hv⟩

lemma indicator (hd : Continuous F) {s : Set ℝ} (hs : MeasurableSet s)
    (hv : ∀ᶠ y in atBot, y ∉ s) : HalfLocal (s.indicator F) where
  measurable := hd.measurable.indicator hs
  bounded a b := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hd.continuousOn
    exact ⟨C, fun y hy ↦ (norm_indicator_le_norm_self _ _).trans (hC y hy)⟩
  vanishes := hv.mono fun _ hy ↦ indicator_of_notMem hy _

lemma sub (hf : HalfLocal F) (hg : HalfLocal G) :
    HalfLocal (fun y ↦ F y - G y) where
  measurable := hf.measurable.sub hg.measurable
  bounded a b := by
    obtain ⟨A,hA⟩ := hf.bounded a b
    obtain ⟨B,hB⟩ := hg.bounded a b
    exact ⟨A+B, fun y hy ↦ (norm_sub_le _ _).trans (add_le_add (hA y hy) (hB y hy))⟩
  vanishes := (hf.vanishes.and hg.vanishes).mono fun y ⟨h,g⟩ ↦ by simp [h,g]

lemma halfBound (hf : HalfLocal F) (hg : HalfLocal G) {X : ℝ → ℂ}
    (he : ∀ y, X y = F y + G (-y)) (hb : ∃ C : ℝ, ∀ᶠ y in atTop, ‖X y‖ ≤ C) :
    HalfBound F := by
  refine ⟨hf.measurable, ?_, hf.vanishes⟩
  obtain ⟨a,ha⟩ := eventually_atBot.mp hf.vanishes
  obtain ⟨C,hC⟩ := hb
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hC.and (tendsto_neg_atTop_atBot.eventually hg.vanishes))
  obtain ⟨A,hA⟩ := hf.bounded a b
  refine ⟨max 0 (max C A), fun y ↦ ?_⟩
  rcases le_total y a with hy | hy
  · simp [ha _ hy]
  refine le_max_of_le_right ?_
  rcases le_total b y with hy' | hy'
  · obtain ⟨hx,hg⟩ := hb y hy'
    exact le_max_of_le_left (by simpa [he,hg] using hx)
  · exact le_max_of_le_right (hA y ⟨hy,hy'⟩)

end HalfLocal

namespace Splits

variable {X Y : ℝ → ℂ} {r s : ℂ → ℂ}

lemma sub (hx : Splits X r) (hy : Splits Y s) :
    Splits (fun y ↦ X y - Y y) (fun z ↦ r z - s z) := by
  obtain ⟨cx,_,_,_,hf,hg,e,hm,hr,hl⟩ := hx
  obtain ⟨cy,_,_,_,hf',hg',e',hm',hr',hl'⟩ := hy
  refine ⟨cx.sub cy, _,_,_,hf.sub hf',hg.sub hg',fun y ↦ ?_, hm.sub hm', ?_, ?_⟩
  · simp only [e,e']
    ring
  · filter_upwards [hr,hr'] with z a b
    exact ⟨a.1.sub b.1, by rw [laplace_sub a.1 b.1,a.2,b.2]⟩
  · filter_upwards [hl,hl'] with z a b
    exact ⟨a.1.sub b.1, by rw [laplace_sub a.1 b.1,a.2,b.2]; ring⟩

lemma bandCondition (h : Splits X r)
    (hr : ∃ C : ℝ, ∀ᶠ y in atTop, ‖X y‖ ≤ C)
    (hl : ∃ C : ℝ, ∀ᶠ y in atBot, ‖X y‖ ≤ C) :
    ∃ F G, (∀ y, X y = F y + G (-y)) ∧ BandCondition F G r := by
  obtain ⟨-,F,G,f,hf,hg,e,hm,h1,h2⟩ := h
  have hF := hf.halfBound hg e hr
  obtain ⟨C,hC⟩ := hl
  have hG := hg.halfBound hf (X := fun y ↦ X (-y)) (by simp [e,add_comm])
    ⟨C,tendsto_neg_atTop_atBot.eventually hC⟩
  refine ⟨F,G,e,hF,hG,f,hm,?_,?_⟩
  · obtain ⟨s,hs,h⟩ := h1
    obtain ⟨a,ha⟩ := eventually_atTop.mp hs
    obtain ⟨b,hb⟩ := exists_gt (max 0 a)
    rw [max_lt_iff] at hb
    refine ElementOn.mk_of_agree (z := b) hm.meromorphic (fun z hz ↦
      (hF.analyticAt_laplace (z := -z) (by simpa using hz)).comp analyticAt_id.neg)
      (convex_halfSpace_re_gt 0).isPreconnected (by simpa using hb.1) ?_
    exact ((continuous_re.tendsto b).eventually (lt_mem_nhds (by simpa using hb.2))).mono
      fun z hz ↦ (h (show z ∈ re ⁻¹' s from ha _ hz.le)).2.symm
  · obtain ⟨s,hs,h⟩ := h2
    obtain ⟨a,ha⟩ := eventually_atBot.mp hs
    obtain ⟨b,hb⟩ := exists_lt (min 0 a)
    rw [lt_min_iff] at hb
    refine ElementOn.mk_of_agree (z := b) hm.meromorphic (fun z hz ↦
      (hG.analyticAt_laplace hz).neg)
      (convex_halfSpace_re_lt 0).isPreconnected (by simpa using hb.1) ?_
    exact ((continuous_re.tendsto b).eventually (gt_mem_nhds (by simpa using hb.2))).mono
      fun z hz ↦ by simp only [(h (show z ∈ re ⁻¹' s from ha _ hz.le)).2, neg_neg]

private lemma pole_right (a c z : ℂ) (hz : (z+a).re < 0) :
    LaplaceIntegrable ((Ioi 0).indicator fun y : ℝ ↦ c * exp (a*y)) z ∧
      laplace ((Ioi 0).indicator fun y : ℝ ↦ c * exp (a*y)) z = -c / (z+a) := by
  have e : (fun y : ℝ ↦ exp (z*y) • ((Ioi 0).indicator fun y : ℝ ↦ c * exp (a*y)) y) =
      (Ioi 0).indicator (fun y : ℝ ↦ c * exp ((z+a)*y)) := by
    ext y
    by_cases hy : y ∈ Ioi (0:ℝ)
    · simp only [indicator_of_mem hy, smul_eq_mul, add_mul, exp_add]
      ring
    · simp [hy]
  rw [LaplaceIntegrable, laplace, e]
  refine ⟨IntegrableOn.integrable_indicator
    ((integrableOn_exp_mul_complex_Ioi hz 0).const_mul c) measurableSet_Ioi, ?_⟩
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_mul_complex_Ioi hz]
  simp
  ring

lemma pole (a c : ℂ) : Splits (fun y ↦ c * exp (a*y)) (fun z ↦ if a = z then c else 0) := by
  refine ⟨by fun_prop, (Ioi 0).indicator fun y ↦ c * exp (a*y),
    (Ici 0).indicator fun y ↦ c * exp (-a*y), _,
    HalfLocal.indicator (by fun_prop) measurableSet_Ioi
      ((eventually_le_atBot 0).mono fun _ ↦ not_lt.mpr),
    HalfLocal.indicator (by fun_prop) measurableSet_Ici
      ((eventually_lt_atBot 0).mono fun _ ↦ not_le.mpr), fun y ↦ ?_, SimpleMer.pole a c, ?_, ?_⟩
  · rcases le_or_gt y 0 with hy | hy <;> simp [*,not_lt.mpr,not_le.mpr]
  · filter_upwards [tendsto_comap.eventually (eventually_gt_atTop a.re)] with z hz
    obtain ⟨i,e⟩ := pole_right a c (-z) (by simp; linarith)
    exact ⟨i, e.trans (by rw [show -z+a = -(z-a) by ring, neg_div_neg_eq])⟩
  · filter_upwards [tendsto_comap.eventually (eventually_lt_atBot a.re)] with z hz
    have ae : ((Ioi 0).indicator fun y : ℝ ↦ c * exp (-a*y)) =ᵐ[volume]
        ((Ici 0).indicator fun y : ℝ ↦ c * exp (-a*y)) :=
      indicator_ae_eq_of_ae_eq_set Ioi_ae_eq_Ici
    obtain ⟨i,e⟩ := pole_right (-a) c z (by simp; linarith)
    exact ⟨i.congr ae, by rw [← laplace_congr_ae ae,e,neg_div]; rfl⟩

lemma zero : Splits (fun _ ↦ 0) (fun _ ↦ 0) := by simpa using pole 0 0

lemma add (hx : Splits X r) (hy : Splits Y s) :
    Splits (fun y ↦ X y + Y y) (fun z ↦ r z + s z) := by
  simpa using hx.sub (zero.sub hy)

end Splits
end OAI.NumberTheory.Langlands.Explicit
