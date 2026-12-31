module

public import OAI.NumberTheory.Langlands.Base.Moment.AnchorBound
public import OAI.NumberTheory.Langlands.Base.ArtinDepthInput.AnchorProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealDepth
import OAI.NumberTheory.Langlands.IdealExtend

/-!
# The anchor absorbs all archimedean depth on average
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Base.Moment.Ante

open Analysis.Langlands

open _root_.MeasureTheory TimeGroup GField Set Filter ArithmeticIntersections Arith
open scoped ENNReal
attribute [local instance] galLie

variable {B : Base} (h : Ante B) (an : B.Anchored B.infinity) [B.R.TotalOnKit]
  {F : GField} {f : TimeGroup F.G → ℝ}
include h an

lemma mean_test {a : Profile F.G} (ha : a.ContactTest) :
    coneInt (archMean F) a ≤ (B.artin F).depthMean B.infinity a := by
  obtain ⟨s,hs,I,r,j⟩ := h.bound an ha
  have p := B.infinity.total_of_ideal_le j (B.infinity.total_of_path I hs r)
  have l := (h.input F).law
  have c := l.cone ha
  have i := c.indicator (measurable_archSet _)
  refine le_trans ?_ (l.mean_mono B.infinity i c (Eventually.of_forall
    (fun z => by simp only [indicator]; split; exact le_rfl; exact c.nonneg z)))
  rw [l.mean_eq an.1, p, l.mass_eq i, coneInt_indicator (measurable_archSet _), h.restrict]

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

omit h an in
lemma tsum_option {ι : Type} (g : Option ι → ℝ≥0∞) :
    ∑' i, g i = g none + ∑' j, g (some j) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} _).symm.tsum_eq g,
    Summable.tsum_sum ENNReal.summable ENNReal.summable]
  change (∑' j, g (some j)) + (∑' _ : Unit, g none) = _
  rw [add_comm]
  simp

lemma full (hf : InCone (B.artin F).intensity f) :
    coneInt (B.artin F).intensity f =
      ∑' i, (B.artin F).depthMean (B.compact i) f := by
  have l := (h.input F).law
  have k := (h.input qi).compactLaw an
  refine le_antisymm (l.exhaust_of_test k.coprime k.weight ?_ hf)
    (l.sum_mean_le k.coprime k.weight hf)
  intro a ha
  rw [(h.input F).budget (l.cone ha), tsum_option]
  exact add_le_add (h.mean_test an ha) le_rfl

lemma mean (hf : InCone (B.artin F).intensity f) :
    (B.artin F).depthMean B.infinity f = coneInt (archMean F) f := by
  have s := h.full an hf
  have t := hf.finite
  rw [(h.input F).budget hf] at s t
  rw [tsum_option] at s
  exact (ENNReal.add_left_inj ((ENNReal.add_lt_top.mp t).2.ne)).mp s.symm

lemma total (hf : InCone (B.artin F).intensity f) :
    B.infinity.total ((B.artin F).contactIdeal f).quot = ∫ z, f z ∂archMean F := by
  apply (ENNReal.ofReal_eq_ofReal_iff (B.infinity.isBoundedSize_total.nonneg _)
    (integral_nonneg hf.nonneg)).mp
  rw [← (h.input F).law.mean_eq an.1, h.mean an hf, (h.archCone hf).integral_eq]

lemma ignore (e : B.infinity.Eval) (hf : InCone (B.artin F).intensity f) :
    (B.artin F).contactDepth e f =
    (B.artin F).contactDepth e ((archSet _).indicator f) := by
  have l := (h.input F).law
  have i := hf.indicator (measurable_archSet _)
  have j := hf.indicator (measurable_archSet _).compl
  have z : (B.artin F).contactDepth e ((archSet _)ᶜ.indicator f) = 0 := by
    apply l.depth_zero_of_mean _ e
    rw [h.mean an j, coneInt, ← lintegral_zero (μ := archMean F)]
    apply lintegral_congr_ae
    filter_upwards [archSet_mem_archMean] with x hx
    simp [hx]
  simpa [z] using l.depth_add e i j

lemma finite : (B.artin F).FiniteDepth B.infinity := by
  intro e a ha
  rw [h.ignore an e ((h.input F).law.cone ha)]
  obtain ⟨s,hs,I,r,j⟩ := h.bound an ha
  exact lt_of_le_of_lt (Ideal.loss_anti e j)
    (by dsimp only; rw [e.loss_of_path _ hs r]; exact ENNReal.ofReal_lt_top)

lemma normalized (x : ℝ) (hx : x < 1) :
    ∃ a : Profile qi.G, a.ContactTest ∧ x < (∫ z, a z ∂archMean qi) ∧
      ∀ e : B.infinity.Eval, (B.artin qi).contactDepth e a ≤ 1 := by
  obtain ⟨_,b,c,n,_,i,m,k⟩ := id an
  rw [integrable_indicator_iff (measurable_archSet _), IntegrableOn, h.restrict] at i
  rw [integral_indicator (measurable_archSet _), h.restrict] at m
  have bn : InCone (archMean qi) b := ⟨n,i⟩
  have r := finiteOffOne_archMean qi
  obtain ⟨f,hf,d⟩ := r.approx_cone bn (show 0 < (1-x)/2 by linarith)
  have g : ConeTest (f ⊓ b) := hf.mono (hf.continuous.min c) (le_inf hf.nonneg n) inf_le_left
  let a : Profile qi.G := ⟨_, IsSignal.of_continuous g.continuous g.compact, g.nonneg⟩
  have ha : a.ContactTest := ⟨g.continuous,g.away⟩
  refine ⟨a,ha,?_,?_⟩
  · have p : (∫ z, b z - a z ∂archMean qi) ≤ (1-x)/2 := by
      refine le_trans (integral_mono (i.sub (g.cone r).integrable)
        (((hf.cone r).integrable.sub i).norm) ?_) d
      intro z
      change b z - min (f z) (b z) ≤ |f z - b z|
      rcases le_total (f z) (b z) with h|h
      · rw [min_eq_left h, abs_sub_comm]; exact le_abs_self _
      rw [min_eq_right h, sub_self]; positivity
    rw [integral_sub i (show Integrable a.toFun _ from (g.cone r).integrable), m] at p
    linarith
  · intro e
    have l := (h.input qi).law
    rw [h.ignore an e (l.cone ha)]
    refine le_trans (l.depth_mono e (h.mask (g.cone r)) (h.mask bn)
      (h.mask_le (Eventually.of_forall fun z => min_le_right _ _))) ?_
    have t := e.loss_of_path _ zero_le_one (k _ zero_le_one)
    rw [one_smul, ENNReal.ofReal_one] at t
    exact t.le

lemma prelim : B.Prelim where
  toCompactLaw := (h.input qi).compactLaw an
  intensity F := (h.input F).intensity
  finite F i := by
    cases i with
    | none => exact h.finite an
    | some p => exact (h.input F).prime_finite p
  prime_depth F p e _ := (h.input F).prime_depth p e
  arch_depth _ _ := h.mean an
  arch_total _ _ := h.total an
  exhausts F _ hf :=
    have k := (h.input qi).compactLaw an
    ((h.input F).law.exhaust_iff k.coprime k.weight hf).mpr (h.full an hf).le
  normalized := h.normalized an

end OAI.NumberTheory.Langlands.Base.Moment.Ante
