module

public import OAI.NumberTheory.Langlands.ContactAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
import OAI.NumberTheory.Langlands.IdealExtend

/-!
# Mean contact depth

Bookkeeping for exhaustion at normalized places. Also includes a density
principle for lower bounds on contact depth at every evaluation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith _root_.MeasureTheory Profile Filter Topology
open scoped ENNReal

namespace Arith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

/-- Shorthand for integral of positive part, in `ℝ≥0∞`. -/
def coneInt (μ : Measure X) (f : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x) ∂μ

lemma coneInt_mono (h : f ≤ᵐ[μ] g) : coneInt μ f ≤ coneInt μ g :=
  lintegral_mono_ae (h.mono fun _ => ENNReal.ofReal_le_ofReal)

lemma InCone.integral_eq (hf : InCone μ f) :
    ENNReal.ofReal (∫ x, f x ∂μ) = coneInt μ f :=
  ofReal_integral_eq_lintegral_ofReal hf.integrable (Eventually.of_forall hf.nonneg)

lemma InCone.finite (hf : InCone μ f) : coneInt μ f < ∞ :=
  hf.integral_eq ▸ ENNReal.ofReal_lt_top

lemma InCone.mono_measure (hf : InCone μ f) {ν : Measure X} (h : ν ≤ μ) : InCone ν f :=
  ⟨hf.nonneg, hf.integrable.mono_measure h⟩

lemma InCone.indicator (hf : InCone μ f) {s} (hs : MeasurableSet s) :
    InCone μ (s.indicator f) :=
  ⟨fun _ => Set.indicator_nonneg (fun _ _ => hf.nonneg _) _, hf.integrable.indicator hs⟩
lemma coneInt_indicator {s} (hs : MeasurableSet s) :
    coneInt μ (s.indicator f) = coneInt (μ.restrict s) f := by
  unfold coneInt
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  rw [Set.indicator, Set.indicator]
  split <;> simp

end Arith

namespace PrimeMotion

variable {B : Base} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G}

/-- Expected depth, in place units. -/
def depthMean (m : PrimeMotion B.P G) (v : B.R.Place) (f : TimeGroup G → ℝ) : ℝ≥0∞ :=
  ∫⁻ e, m.contactDepth e f ∂v.law

namespace ContactLaw

variable (law : m.ContactLaw) {v : B.R.Place} {f g : TimeGroup G → ℝ}
include law

lemma mass_eq (hf : InCone m.intensity f) :
    ENNReal.ofReal (B.R.deg (m.contactIdeal f).quot) = coneInt m.intensity f := by
  change ENNReal.ofReal (m.contactIdeal f).mass = _
  rw [law.ideal.mass hf, hf.integral_eq]

lemma mean_add (v : B.R.Place) (hf : InCone m.intensity f) (hg : InCone m.intensity g) :
    m.depthMean v (f+g) = m.depthMean v f + m.depthMean v g := by
  rw [depthMean, depthMean, depthMean,
    ← lintegral_add_left (law.continuous_depth v f).measurable]
  exact lintegral_congr fun e => law.depth_add e hf hg
lemma mean_mono (v : B.R.Place) (hf : InCone m.intensity f) (hg : InCone m.intensity g)
    (h : f ≤ᵐ[m.intensity] g) :
    m.depthMean v f ≤ m.depthMean v g :=
  lintegral_mono fun e => law.depth_mono e hf hg h

lemma depth_zero_of_mean (h : m.depthMean v f = 0) (e : v.Eval) :
    m.contactDepth e f = 0 := by
  have hc := law.continuous_depth v f
  exact congrFun (Measure.eq_of_ae_eq ((lintegral_eq_zero_iff hc.measurable).mp h)
    hc continuous_const) e

variable [TotalOnKit B.R]

lemma mean_eq (hw : v.weight = 1) (f) :
    m.depthMean v f = ENNReal.ofReal (v.total (m.contactIdeal f).quot) := by
  have := law.torsion f
  have h := v.lintegral_loss Set.univ (m.contactIdeal f).quot
  rw [hw, ENNReal.ofReal_one, one_mul, Measure.restrict_univ, v.totalOn_univ] at h
  exact h

lemma mean_le (hw : v.weight = 1) (hf : InCone m.intensity f) :
    m.depthMean v f ≤ coneInt m.intensity f := by
  have := law.torsion f
  rw [law.mean_eq hw, ← law.mass_eq hf]
  exact ENNReal.ofReal_le_ofReal (v.isBoundedSize_total.le_deg _)

variable {ι : Type} {w : ι → B.R.Place}

lemma sum_mean_eq (hc : Pairwise fun i j => (w i).Coprime (w j)) (hn : ∀ i, (w i).weight = 1)
    (hf : InCone m.intensity f) :
    (∑' i, m.depthMean (w i) f) + ENNReal.ofReal (residual w (m.contactIdeal f).quot)
      = coneInt m.intensity f := by
  have := law.torsion f
  rw [tsum_congr (fun i => law.mean_eq (hn i) _)]
  have h : ∀ i, 0 ≤ (w i).total (m.contactIdeal f).quot := fun i =>
    (w i).isBoundedSize_total.nonneg _
  rw [← ENNReal.ofReal_tsum_of_nonneg h (summable_total hc _),
      ← ENNReal.ofReal_add (tsum_nonneg h) ((isBoundedSize_residual hc).nonneg _),
      Arith.residual, add_comm, sub_add_cancel, law.mass_eq hf]

lemma sum_mean_le (hc : Pairwise fun i j => (w i).Coprime (w j)) (hn : ∀ i, (w i).weight = 1)
    (hf : InCone m.intensity f) :
    (∑' i, m.depthMean (w i) f) ≤ coneInt m.intensity f :=
  le_self_add.trans (law.sum_mean_eq hc hn hf).le

lemma exhaust_iff (hc : Pairwise fun i j => (w i).Coprime (w j))
    (hn : ∀ i, (w i).weight = 1) (hf : InCone m.intensity f) :
    residual w (m.contactIdeal f).quot = 0 ↔
      coneInt m.intensity f ≤ ∑' i, m.depthMean (w i) f := by
  have := law.torsion f
  have hfin := (law.sum_mean_le hc hn hf).trans_lt hf.finite
  constructor
  · intro h
    rw [← law.sum_mean_eq hc hn hf, h, ENNReal.ofReal_zero, add_zero]
  · intro h
    refine le_antisymm (ENNReal.ofReal_eq_zero.mp (le_bot_iff.mp ?_))
      ((isBoundedSize_residual hc).nonneg _)
    apply (ENNReal.add_le_add_iff_left hfin.ne).mp
    rwa [law.sum_mean_eq hc hn hf, show (⊥ : ℝ≥0∞) = 0 from rfl, add_zero]

/-- Pointwise equality with a lower bound once the mean is exhausted. -/
lemma depth_eq_of_mean_le (hw : v.weight = 1) (hf : InCone m.intensity f)
    {l : v.Eval → ℝ≥0∞} (hc : Continuous l) (hl : ∀ e, l e ≤ m.contactDepth e f)
    (h : m.depthMean v f ≤ ∫⁻ e, l e ∂v.law) (e : v.Eval) :
    m.contactDepth e f = l e := by
  have fin := (lintegral_mono (μ := v.law) hl).trans_lt
    ((law.mean_le hw hf).trans_lt hf.finite)
  have hd := law.continuous_depth v f
  exact congrFun (Measure.eq_of_ae_eq (ae_eq_of_ae_le_of_lintegral_le
    (Eventually.of_forall hl) fin.ne hd.measurable.aemeasurable h) hc hd).symm e
omit [TotalOnKit B.R] in
lemma approx_test (hf : InCone m.intensity f) (ε : NNReal) (hε : 0 < ε) :
    ∃ a : Profile G, a.ContactTest ∧
    ∃ d : TimeGroup G → ℝ, InCone m.intensity d ∧ f ≤ a.toFun + d ∧ a.toFun ≤ f + d ∧
      coneInt m.intensity d ≤ ε := by
  obtain ⟨b,hb,he⟩ := law.finite.approx_cone hf (NNReal.coe_pos.mpr hε)
  let a : Profile G := ⟨b, .of_continuous hb.continuous hb.compact, hb.nonneg⟩
  have hd : InCone m.intensity (fun z => ‖b z - f z‖) :=
    ⟨fun _ => norm_nonneg _, ((hb.cone law.finite).integrable.sub hf.integrable).norm⟩
  refine ⟨a, ⟨hb.continuous, hb.away⟩, _, hd, fun z => ?_, fun z => ?_, ?_⟩
  · change f z ≤ b z + ‖b z - f z‖
    rw [Real.norm_eq_abs]
    linarith [neg_le_abs (b z - f z)]
  · change b z ≤ f z + ‖b z - f z‖
    rw [Real.norm_eq_abs]
    linarith [le_abs_self (b z - f z)]
  · rwa [← hd.integral_eq, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff ε.coe_nonneg]

/-- Extend measure lower bounds from contact tests. -/
lemma le_depth_of_test (hw : v.weight = 1) {ν : v.Eval → Measure (TimeGroup G)}
    (hc : ∀ b, InCone m.intensity b → Continuous (fun e => coneInt (ν e) b))
    (hm : ∀ b, InCone m.intensity b →
       (∫⁻ e, coneInt (ν e) b ∂v.law) ≤ coneInt m.intensity b)
    (htest : ∀ a : Profile G, a.ContactTest → ∀ e, coneInt (ν e) a ≤ m.contactDepth e a)
    (hf : InCone m.intensity f) :
    ∀ e, coneInt (ν e) f ≤ m.contactDepth e f := by
  have hδ : (∫⁻ e, coneInt (ν e) f - m.contactDepth e f ∂v.law) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)) zero_le
    obtain ⟨a, ha, d, hd, hfa, haf, he⟩ := law.approx_test hf (ε/2) (half_pos hε)
    have hb (e : v.Eval) :
        coneInt (ν e) f - m.contactDepth e f ≤ m.contactDepth e d + coneInt (ν e) d := by
      have hdc : m.contactDepth e a ≤ m.contactDepth e f + m.contactDepth e d := by
        rw [← law.depth_add e hf hd]
        exact law.depth_mono e (law.cone ha) (hf.add hd) (Eventually.of_forall haf)
      rw [tsub_le_iff_left, ← add_assoc]
      refine le_trans ?_ (add_le_add_left ((htest a ha e).trans hdc) _)
      unfold coneInt
      rw [← lintegral_add_left (ha.continuous.measurable.ennreal_ofReal)]
      exact lintegral_mono fun z => (ENNReal.ofReal_le_ofReal (hfa z)).trans ENNReal.ofReal_add_le
    refine (lintegral_mono hb).trans ?_
    rw [lintegral_add_left (law.continuous_depth v d).measurable]
    refine (add_le_add ((law.mean_le hw hd).trans he) ((hm d hd).trans he)).trans ?_
    rw [← ENNReal.coe_add, add_halves, zero_add]
  have h₁ := hc f hf
  have h₂ := law.continuous_depth v f
  have hae := (lintegral_eq_zero_iff (h₁.measurable.sub h₂.measurable)).mp hδ
  have heq := Measure.eq_of_ae_eq (hae.mono fun _ he =>
    max_eq_right (tsub_eq_zero_iff_le.mp he)) (h₁.max h₂) h₂
  exact fun e => max_eq_right_iff.mp (congrFun heq e)
/-- If tests exhaust, so do all positive inputs. -/
lemma exhaust_of_test (hc : Pairwise fun i j => (w i).Coprime (w j))
    (hn : ∀ i, (w i).weight = 1)
    (htest : ∀ a : Profile G, a.ContactTest →
      coneInt m.intensity a ≤ ∑' i, m.depthMean (w i) a)
    (hf : InCone m.intensity f) :
    coneInt m.intensity f ≤ ∑' i, m.depthMean (w i) f := by
  refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
  obtain ⟨a, ha, d, hd, hfa, haf, he⟩ := law.approx_test hf (ε/2) (half_pos hε)
  calc coneInt m.intensity f
    _ ≤ coneInt m.intensity a + coneInt m.intensity d := by
      unfold coneInt
      rw [← lintegral_add_left (ha.continuous.measurable.ennreal_ofReal)]
      exact lintegral_mono fun z => (ENNReal.ofReal_le_ofReal (hfa z)).trans ENNReal.ofReal_add_le
    _ ≤ (∑' i, m.depthMean (w i) f) + (∑' i, m.depthMean (w i) d) + (↑(ε/2 : NNReal)) := by
      refine add_le_add ((htest a ha).trans ?_) he
      rw [← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum (fun i => ?_)
      rw [← law.mean_add (w i) hf hd]
      exact law.mean_mono _ (law.cone ha) (hf.add hd) (Eventually.of_forall haf)
    _ ≤ _ := by
      rw [add_assoc]
      refine add_le_add le_rfl ((add_le_add ((law.sum_mean_le hc hn hd).trans he) le_rfl).trans ?_)
      rw [← ENNReal.coe_add, add_halves]

end ContactLaw
end PrimeMotion
end OAI.NumberTheory.Langlands.ArithmeticIntersections
