module

public import OAI.Analysis.Langlands.Age.Lawful
public import OAI.Analysis.Langlands.Age.Higher
import OAI.NumberTheory.Langlands.UDual.Schur
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeZ
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleComp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairSparse
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic
import OAI.NumberTheory.Langlands.PrimeSummable
public import OAI.NumberTheory.Langlands.UOpsDual
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# One Lie level

From wave and mode laws to `Lawful`, cosparse agreement,
and compatibility.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands
open _root_.MeasureTheory Analysis.Langlands.Age Set Filter
open scoped ENNReal Real


private theorem miss {Z : Measure ℝ} {t} (ht : t ∉ Z.support) : Z {t} = 0 :=
  measure_mono_null (singleton_subset_iff.mpr (show t ∈ Z.supportᶜ from ht))
    Measure.measure_compl_support

private theorem notes_sum {Z : Measure ℝ} (hz : FrequencyBound Z) :
    Summable (fun i : notes Z => Walk.fee i) := by
  have := hz.growth.isLocallyFiniteMeasure
  have s (t : notes Z) : (t:ℝ) ∈ Z.support := by
    by_contra h
    exact t.property.2 (by rw [Measure.real,miss h];simp)
  have e : ∀ᶠ t : notes Z in cofinite, 1 < |(t:ℝ)| := by
    refine (((hz.finite_inter_support (K := Icc (-1) 1) isCompact_Icc).preimage
      Subtype.val_injective.injOn).subset (fun t ht => ?_))
    exact ⟨abs_le.mp (not_lt.mp ht),s t⟩
  refine ((hz.summable_weight.subtype _).mul_left (π^2)).of_norm_bounded_eventually ?_
  filter_upwards [e] with t ht
  have m : 1 ≤ Z.real {(t:ℝ)} := by
    apply (ENNReal.ofReal_le_iff_le_toReal isCompact_singleton.measure_lt_top.ne).mp
    simpa using hz.lower _ (s t)
  change _ ≤ π^2 * (_ / _)
  rw [Walk.fee, div_pow, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ π^2 / (2*(t:ℝ))^2 := half_le_self (by positivity)
    _ ≤ π^2 * (Z.real {(t:ℝ)} / (2*|(t:ℝ)|)^2) := by
      rw [mul_pow,mul_pow,sq_abs,mul_div_assoc']
      gcongr
      exact le_mul_of_one_le_right (by positivity) m
    _ ≤ _ := by gcongr; linarith

private theorem point_lintegral {Z : Measure ℝ} (hz : FrequencyBound Z)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, f t ∂Z = ∑' t, Z {t} * f t := by
  have h := lintegral_countable (μ := Z) f hz.support_countable
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr Measure.measure_compl_support)] at h
  rw [h,← tsum_subtype_eq_of_support_subset (f := fun t => Z {t} * f t)
    (s := Z.support) (by intro t ht; by_contra hn; exact ht (by simp [miss hn]))]
  exact tsum_congr fun _ => mul_comm ..

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]
  {s : Set Nat.Primes} {h : Nat.Primes → Measure G}

theorem IsLieWave.lawful [WaveTheory.{0}] {W} (hw : IsLieWave s h W)
    (hp : W.PureJump) (ht : TimeGroup.LogTail W.Ω) :
    Lawful (modeMeasure s h) W.Ω where
  jump := hw.cost.pureJump hp
  tail := ht
  inv := hw.map_inv_eq
  marginal := hw.marginal
  point := {
    finite := fun X t => by
      have := (hw.spectrum.modeZ_bound X).growth.isLocallyFiniteMeasure
      change modeZ s h X _ ≠ ∞
      exact isCompact_singleton.measure_lt_top.ne
    integral := fun X => point_lintegral (hw.spectrum.modeZ_bound X)
  }
  sparse := {
    gap := by
      rw [Measure.real,mass,Measure.smul_apply,miss hw.spectrum.gap]
      simp
    sum := fun X => notes_sum (hw.spectrum.modeZ_bound X)
  }

private theorem cb (hs : IsSpectrum s h) (X : UDual G) (m) :
    ‖traceCoeff h X m‖ ≤ 1 := by
  have := hs.prob m.1
  have d := X.dim_pos
  rw [traceCoeff,charMoment,mapOrZero_eq_map (by fun_prop),norm_div,Complex.norm_natCast,
    div_le_one (by positivity), integral_map (by fun_prop)
      X.urep.continuous_char.aestronglyMeasurable]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun _ => X.urep.norm_char_le _)
    |>.trans (by simp)

private theorem ce (hs : IsSpectrum s h) (X : UDual G) (m : Nat.Primes × ℕ+) (g : G)
    (e : ∀ᵐ l ∂h m.1, IsConj l g) :
    traceCoeff h X m = X.char (g ^ m.2.val) / X.dim := by
  have := hs.prob m.1
  rw [traceCoeff,charMoment,mapOrZero_eq_map (by fun_prop), integral_map (by fun_prop) X.urep.continuous_char.aestronglyMeasurable]
  congr 1
  refine Eq.trans (integral_congr_ae (g := fun _ => X.char (g ^ m.2.val)) ?_) (by simp)
  filter_upwards [e] with l hl
  obtain ⟨x,hx⟩ := isConj_iff.mp (hl.pow m.2.val)
  change X.urep.char _ = X.urep.char _
  rw [← hx,X.urep.char_mul_comm _ x⁻¹]
  simp

theorem IsSpectrum.sync (hs : IsSpectrum s h) {s' h'} (hs' : IsSpectrum s' h')
    (g : Nat.Primes → G)
    (e : ∀ᶠ p in cofinite, p ∉ s → ∀ᵐ l ∂h p, IsConj l (g p))
    (e' : ∀ᶠ p in cofinite, p ∉ s' → ∀ᵐ l ∂h' p, IsConj l (g p)) :
    modeMeasure s h = modeMeasure s' h' := by
  funext X
  refine (hs.pair X).measure_eq_of_cosparse (hs'.pair X) (fun m _ => cb hs X m)
    (fun m _ => cb hs' X m) ((hs.sparse.union hs'.sparse).union
      (isSparse_of_finite (eventually_cofinite.mp (e.and e'))))
    (subset_union_left.trans subset_union_left)
    (subset_union_right.trans subset_union_left) (fun m hm => ?_)
  simp only [mem_union,mem_ofPred_eq,not_or,not_not] at hm
  rw [ce hs X m _ (hm.2.1 hm.1.1),ce hs' X m _ (hm.2.2 hm.1.2)]

variable {G' : Type} [Group G'] [TopologicalSpace G'] [IsCompactLie G']
  [MeasurableSpace G'] [BorelSpace G']

theorem deck_compatible {μ : UDual G → Measure ℝ} {μ' : UDual G' → Measure ℝ}
    {M : Score G} {M' : Score G'} (e : M.Hears μ) (e' : M'.Hears μ')
    (v : M.Valid) (v' : M'.Valid)
    (p : G' →ₜ* G) (hp : Function.Surjective p)
    (z : ∀ X : UDual G, mass μ' (X.comp p hp) = mass μ X) :
    M.Compatible M' p hp := by
  refine .of_Q _ _ v.toSound v.rich v'.toSound fun f => ?_
  rw [e'.Q_eq,e.Q_eq]
  apply congrArg ENNReal.toReal
  unfold cost
  rw [show (f.pull p hp).song = fun z => f.song (TimeGroup.map p z) from by ext z; simp [song]]
  refine spectralEnergy_comp hp μ' μ (UDual.comp_injective p hp)
    (fun X => X.char_comp p hp) (fun X => ?_) f.int_song
  ext s
  have d := X.dim_pos
  have t := congrArg (fun m : Measure ℝ => m s) (z X)
  simp only [mass, Measure.smul_apply, smul_eq_mul, UDual.dim_comp] at t
  exact ENNReal.mul_right_inj (by positivity) (by simp) |>.mp t

end OAI.NumberTheory.Langlands.ArithmeticIntersections
