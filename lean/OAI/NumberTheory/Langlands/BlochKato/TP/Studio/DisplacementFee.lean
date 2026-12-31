module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Displaced
public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.Profile.Basic
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas

/-!
# Contact fee for displacement colors

An explicit profile covers all displacements from one short seam to the other.
The shortness excludes all nonzero finite-place pitches; the colors exclude
the identity color at infinity.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open MeasureTheory.Langlands

open _root_.MeasureTheory TimeGroup Classical
open scoped ENNReal
open Real (log exp)

variable {F : GField} (s : Finset F.G)

private def shell (z : TimeGroup F.G) : ℝ :=
  if |z.1.toAdd| < log 2 ∧ z.2 ∈ s then exp |z.1.toAdd| else 0

private lemma nonneg (z : TimeGroup F.G) : 0 ≤ shell s z :=
  ite_nonneg (Real.exp_pos _).le le_rfl

private lemma span {z : TimeGroup F.G} (hz : shell s z ≠ 0) :
    |z.1.toAdd| < log 2 ∧ z.2 ∈ s := of_not_not (fun h => hz (ite_eq_right h))

private lemma bound (z : TimeGroup F.G) : shell s z ≤ 2 := by
  unfold shell
  split
  · exact ((Real.lt_log_iff_exp_lt (by norm_num)).mp ‹_ ∧ _›.1).le
  · norm_num

private lemma measurable : Measurable (shell s) := by
  have h : Continuous (fun z : TimeGroup F.G => |z.1.toAdd|) := by fun_prop
  exact Measurable.ite ((measurableSet_lt h.measurable measurable_const).inter
    (measurable_snd (MeasurableSet.of_discrete : MeasurableSet (s : Set F.G))))
    (Real.continuous_exp.comp h).measurable measurable_const

private def cost (z : TimeGroup F.G) := ENNReal.ofReal (shell s z)

private lemma cost_meas : Measurable (cost s) := (measurable s).ennreal_ofReal

private lemma finite (v : FinPlace F) :
    ∫⁻ z, cost s z ∂v.primeLambda = ENNReal.ofReal (∑ σ ∈ s, v.contact σ) := by
  have h : 0 < log 2 := Real.log_pos (by norm_num)
  rw [v.lintegral_primeLambda, tsum_eq_single 0]
  · rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ => v.contact_nonneg σ)]
    simp only [v.pitchWeight_zero, cost, shell, FinPlace.pitchPoint,
      show ∀ t : ℝ, (Multiplicative.ofAdd t).toAdd = t from fun _ => rfl, Int.cast_zero,
      zero_mul, abs_zero, h, true_and, Real.exp_zero,
      apply_ite ENNReal.ofReal, ENNReal.ofReal_one, ENNReal.ofReal_zero, mul_ite, mul_one,
      mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  · intro j hj
    have hj' : (1:ℝ) ≤ |(j:ℝ)| := by
      exact_mod_cast show (1:ℤ) ≤ |j| from Int.add_one_le_of_lt (abs_pos.mpr hj)
    have hv : log 2 ≤ logPrime v.p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast v.p.prop.two_le)
    have hj'' : ¬ |(j:ℝ) * logPrime v.p| < log 2 := by
      rw [abs_mul, abs_of_pos (h.trans_le hv)]
      exact not_lt.mpr (hv.trans (le_mul_of_one_le_left (h.trans_le hv).le hj'))
    simp [cost, shell, FinPlace.pitchPoint, -abs_mul, hj'']

open Multiplicative

private lemma minus (c : F.G) :
    ∫⁻ t, cost s (ofAdd t,c) ∂minusMeasure ≤ 2 := by
  have hm : Measurable (fun t : ℝ => (ofAdd t,c)) := (by fun_prop : Continuous _).measurable
  rw [minusMeasure, lintegral_withDensity_eq_lintegral_mul _
    (by unfold minusDensity; fun_prop) ((cost_meas s).fun_comp hm)]
  have h : log 2 < 1 := by simpa [show (2:ℝ)-1 = 1 by norm_num] using
    Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
  trans ∫⁻ t : ℝ, (Set.Ioo (-1) 1).indicator (fun _ => (1 : ℝ≥0∞)) t
  · refine lintegral_mono fun t => ?_
    have h0 : 0 ≤ minusDensity t := by unfold minusDensity; positivity
    simp only [Pi.mul_apply, cost, ← ENNReal.ofReal_mul h0]
    by_cases ht : shell s (ofAdd t,c) = 0
    · simp [ht]
    · have ht' : t ∈ Set.Ioo (-1) 1 := abs_lt.mp ((span s ht).1.trans h)
      rw [Set.indicator_of_mem ht', ENNReal.ofReal_le_one]
      trans minusDensity t * 2
      · exact mul_le_mul_of_nonneg_left (bound s _) h0
      · rw [minusDensity, div_mul_eq_mul_div, div_le_one (by positivity)]
        linarith [Real.exp_pos (-t)]
  · rw [lintegral_indicator measurableSet_Ioo, setLIntegral_one, Real.volume_Ioo]; norm_num

private lemma arch (hs : 1 ∉ s) (c : F.G) :
    ∫⁻ z, cost s z ∂(archLambda c) ≤ if c ∈ s then 2 else 0 := by
  have hm (c : F.G) : Measurable (fun t : ℝ => (ofAdd t,c)) :=
    (by fun_prop : Continuous _).measurable
  rw [archLambda, lintegral_add_measure, lintegral_map (cost_meas s) (hm _),
    lintegral_map (cost_meas s) (hm _),
    show (fun t => cost s (ofAdd t,1)) = (fun _ => 0) by simp [cost,shell,hs],
    lintegral_zero, zero_add]
  split
  · exact minus s c
  · simp [cost,shell,‹c ∉ s›]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

private def shade : Profile K :=
  let m := TimeGroup.map (GalCompact.artin K F)
  ⟨shell s ∘ m, ⟨(measurable s).comp m.continuous.measurable, by
    have hc : IsCompact {t : Multiplicative ℝ | t.toAdd ∈ Set.Icc (-(log 2)) (log 2)} :=
      isCompact_Icc (α := ℝ)
    exact HasCompactSupport.of_support_subset_isCompact (hc.prod isCompact_univ) fun z hz =>
      ⟨abs_le.mp (span s (z := m z) hz).1.le, Set.mem_univ _⟩, 2,
    fun z => (Real.norm_of_nonneg (nonneg s _)).le.trans (bound s (m z))⟩,
    fun _ => nonneg s _⟩

variable [Stabilizers K] [HasContact K] [ArtinContact K]

omit [ArtinContact K] in
private lemma cost_shade (hs : 1 ∉ s) (x : PlacePt K) :
    ∫⁻ z, ENNReal.ofReal (shade s z) ∂x.contact =
      ∫⁻ z, cost s z ∂(x.contactOn (GalCompact.artin K F)) := by
  have h : Function.support (cost s) ⊆ ({1}ᶜ) := by
    intro z hz he
    change z = 1 at he
    apply hz
    simp [he,cost,shell,hs]
  rw [PlacePt.contactOn, mapOffOne, setLIntegral_eq_of_support_subset h]
  erw [mapOrZero_eq_map (TimeGroup.map (GalCompact.artin K F)).continuous.measurable.aemeasurable]
  exact (lintegral_map (cost_meas s) (TimeGroup.map (GalCompact.artin K F)).continuous.measurable).symm

open scoped NNReal

private lemma small (hs : 1 ∉ s) (t : ℝ≥0) (x : PlacePt K) (w : PinPoint)
    (hw : w.place F.toLField = x.place F.base) {g : Pin} (hg : DisplacementFee F s t g) :
    ∫⁻ z, ENNReal.ofReal ((t • shade s) z) ∂x.contact ≤ ENNReal.ofReal (g w) := by
  simp only [Profile.smul_apply, ENNReal.ofReal_mul t.coe_nonneg]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, cost_shade s hs]
  cases hx : x.place F.base with
  | finite v =>
    rw [ArtinContact.prime x F v hx, finite, ← ENNReal.ofReal_mul t.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (hg.finite (hw.trans hx))
  | infinite v =>
    obtain ⟨c,hc,hc'⟩ := ArtinContact.arch x F v hx
    rw [hc']
    refine (mul_le_mul_right (arch s hs c) _).trans ?_
    split
    · rw [mul_comm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (hg.infinite (hw.trans hx) ⟨c,‹_›,_,hc⟩)
    · simp

variable {s}

public theorem Displaced.profile {e f : Seam K} (hs : Displaced e f F s)
    {l h a b : ℝ} (he : e.Sash l h a) (hf : f.Sash l h b)
    {g : Pin} (hg : DisplacementFee F s (a+b) g) :
    ∃ U : Profile K,
      (∀ (x : PlacePt K) (w : PinPoint), w.place F.toLField = x.place F.base →
        ∫⁻ z, ENNReal.ofReal (U z) ∂x.contact ≤ ENNReal.ofReal (g w)) ∧
      U 1 = 0 ∧
      ∀ y z, e.flip y ≠ 0 → f.flip (y*z) ≠ 0 →
        exp y.1.toAdd * max ((a+b) / a * e.flip y) ((a+b) / b * f.flip (y*z)) ≤ U z := by
  have ht := add_nonneg he.thick hf.thick
  let t : ℝ≥0 := ⟨a+b,ht⟩
  refine ⟨t • shade s, fun x w hw => small s hs.avoids t x w hw hg, ?_, fun y z hy hz => ?_⟩
  · rw [Profile.smul_apply]
    change _ * shell s _ = 0
    simp [shell,hs.avoids]
  rw [Seam.flip_apply] at hy hz
  have hy' := right_ne_zero_of_mul hy
  have hz' := right_ne_zero_of_mul hz
  obtain ⟨hy₁, hy₂⟩ := he.span _ hy'
  obtain ⟨hz₁, hz₂⟩ := hf.span _ hz'
  have hs' := hs.mem hy' hz'
  rw [map_inv, map_inv, map_mul, inv_inv, inv_mul_cancel_left] at hs'
  have hz : |z.1.toAdd| < log 2 := by
    change _ ≤ -y.1.toAdd at hy₁
    change -y.1.toAdd ≤ _ at hy₂
    change _ ≤ -(y.1.toAdd + z.1.toAdd) at hz₁
    change -(y.1.toAdd + z.1.toAdd) ≤ _ at hz₂
    exact abs_lt.mpr (by constructor <;> linarith [he.short])
  rw [Profile.smul_apply]
  change _ ≤ (a+b) * shell s (TimeGroup.map (GalCompact.artin K F) z)
  rw [shell, ite_eq_left ⟨hz,hs'⟩, map_apply_fst, mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  have step (c v w : ℝ) (hc : 0 ≤ c) (hw : w ≤ c) (hv : y.1.toAdd + -v ≤ |z.1.toAdd|) :
      exp y.1.toAdd * ((a+b) / c * (exp (-v) * w)) ≤ (a+b) * exp |z.1.toAdd| := by
    rw [mul_left_comm, ← mul_assoc _ _ w, ← Real.exp_add, mul_comm _ w, ← mul_assoc]
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr hv) (Real.exp_pos _).le ht
    rcases hc.eq_or_lt with rfl|hc
    · simpa using ht
    · exact le_trans (mul_le_mul_of_nonneg_left hw (div_nonneg ht hc.le))
        (div_mul_cancel₀ _ hc.ne').le
  rw [Seam.flip_apply, Seam.flip_apply]
  refine max_le (step _ _ _ he.thick (he.le _) (by simp))
    (step _ _ _ hf.thick (hf.le _) ?_)
  simpa using neg_le_abs z.1.toAdd

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
