module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Head
public import OAI.NumberTheory.Langlands.ScoreSpace
import Mathlib.MeasureTheory.Function.L2Space
import OAI.ArithmeticGeometry.Langlands.Viaduct.Return
import OAI.ArithmeticGeometry.Langlands.Viaduct.Shadow
import OAI.ArithmeticGeometry.Langlands.Viaduct.Joint.Pair
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Semantic side conditions for the bridge theorem

Bundled wrappers for existing facts needed for meaning of the statements:
completion, integrability etc. Also translate between change of measure
and density notation.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open _root_.MeasureTheory Set Filter

/-! ## Scores -/

section
variable (D : Type) [CompleteLattice D] [Ranked D] [CutOK D]

structure ScoreSound : Prop where
  range (F : Score D) : F.Bounded ↔ ∃ a b, F.ge a = ⊤ ∧ F.gt b = ⊥
  ind (x : D) : (Score.ind x).Bounded
  bounded (F : Score D) : F.Bounded → F.L2
  dense : Dense {F : Score2 D | F.Bounded}
  complete : CompleteSpace (Score2 D)
  law (F : Score D) (μ : Measure ℝ) : F.IsLaw μ ↔ F.law = μ
  pair (F G : Score D) (μ : Measure (ℝ × ℝ)) : F.IsPairLaw G μ ↔ F.pairLaw G = μ
  mass (F G : Score D) : (F.pairLaw G).real univ = rk (⊤ : D)
  null (F G : Score D) : rk (⊤ : D) = 0 → F.pair G = 0
  integrals (F G : Score D) : F.L2 → G.L2 →
    Integrable (fun p => p.1 * p.2) (F.pairLaw G) ∧
    Integrable (fun p => (p.1 - p.2)^2) (F.pairLaw G)
  dist (F G : Score2 D) : dist F G = F.d2 G
  embed {E : Type} [CompleteLattice E] [Ranked E] [CutOK E]
      (f : RankHom D E) (h : f.scale = 1) (F G : Score D) :
    (∀ t, (f.mapScore F).ge t = f (F.ge t)) ∧
    (F.Bounded → (f.mapScore F).Bounded) ∧
    (F.L2 → (f.mapScore F).L2) ∧
    (f.mapScore F).d2 (f.mapScore G) = F.d2 G

theorem scoreSound : ScoreSound D where
  range F := by simp only [Score.ge_eq_top, Score.gt_eq_bot]; rfl
  ind := Score.bounded_ind
  bounded _ := Score.Bounded.l2
  dense F := mem_closure_of_tendsto F.tendsto_clip_symm
    (Eventually.of_forall fun t => F.toScore.bounded_clip _ _)
  complete := inferInstance
  law F _ := ⟨F.law_unique, by rintro rfl; exact F.isLaw⟩
  pair F G _ := ⟨F.pairLaw_unique G, by rintro rfl; exact F.isPairLaw G⟩
  mass := Score.pairLaw_real_univ
  null F G h := by
    have z : F.pairLaw G = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← ofReal_measureReal, Score.pairLaw_real_univ, h,
        ENNReal.ofReal_zero]
    simp [Score.pair, z]
  integrals F G hF hG := by
    have r := F.realizes_fst G
    have s := F.realizes_snd G
    rw [← Score.law_pairGrid]
    exact ⟨r.integrable_mul s hF hG, ((r.memLp hF).sub (s.memLp hG)).integrable_sq⟩
  dist _ _ := rfl
  embed f h F G := ⟨fun _ => rfl, Score.Bounded.mapScore _, Score.L2.mapScore _, by
    rw [RankHom.d2_mapScore, h, Real.sqrt_one, one_mul]⟩

end

/-! ## Translation to weights -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- Read the comparison criterion for densities, by instantiating the
arbitrary probability with v and then rewriting with these identities. -/
theorem weight_transport {K : Type} [MeasurableSpace K] {g : Ω → K} (hg : Measurable g)
    {m : Measure Ω} [IsProbabilityMeasure m]
    {u : Ω → ℝ} (h : 0 ≤ᵐ[m] u) (hu : ∫ ω, u ω ∂m = 1) :
    let v := m.withDensity fun ω => ENNReal.ofReal (u ω)
    IsProbabilityMeasure v ∧
    (v.map g = m.map g ↔ m[u|MeasurableSpace.comap g inferInstance] =ᵐ[m] fun _ => 1) ∧
    ∀ f : Ω → ℝ, Integrable f v →
      Integrable (fun ω => u ω * f ω) m ∧ (∫ ω, f ω ∂v) = ∫ ω, u ω * f ω ∂m := by
  intro v
  have hi : Integrable u m := by
    by_contra hn
    simp [integral_undef hn] at hu
  have set (s) : v s = ENNReal.ofReal (∫ ω in s, u ω ∂m) :=
    (withDensity_apply' ..).trans
      (ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_restrict_of_ae h)).symm
  have hv : IsProbabilityMeasure v := ⟨by rw [set, setIntegral_univ, hu, ENNReal.ofReal_one]⟩
  refine ⟨hv, ⟨?_, ?_⟩, ?_⟩
  · intro hm
    refine (ae_eq_condExp_of_forall_setIntegral_eq hg.comap_le hi
      (fun _ _ _ => (integrable_const _).integrableOn) ?_ aestronglyMeasurable_const).symm
    rintro _ ⟨s, hs, rfl⟩ _
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      ← Measure.map_apply hg hs, ← hm, Measure.map_apply hg hs, set, ENNReal.toReal_ofReal]
    exact integral_nonneg_of_ae (ae_restrict_of_ae h)
  · intro hc
    ext s hs
    rw [Measure.map_apply hg hs, Measure.map_apply hg hs, set,
      ← setIntegral_condExp hg.comap_le hi ⟨s, hs, rfl⟩, integral_congr_ae (ae_restrict_of_ae hc),
      setIntegral_const, smul_eq_mul, mul_one, ofReal_measureReal]
  · intro f hf
    have he : (fun ω => (ENNReal.ofReal (u ω)).toReal • f ω) =ᵐ[m] fun ω => u ω * f ω := by
      filter_upwards [h] with ω hw
      rw [ENNReal.toReal_ofReal hw, smul_eq_mul]
    have hm := hi.aemeasurable.ennreal_ofReal
    have ht : ∀ᵐ ω ∂m, ENNReal.ofReal (u ω) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
    exact ⟨((integrable_withDensity_iff_integrable_smul₀' hm ht).mp hf).congr he,
      (integral_withDensity_eq_integral_toReal_smul₀ hm ht f).trans (integral_congr_ae he)⟩

/-! ## Observables -/

variable {W : Ac.{0}} [Tensor W] {H L : WireSys W} [H.Complete] [L.Complete]
variable [TopologicalSpace Ω]
variable {K : Type} [MeasurableSpace K]

structure Observable (J : Joint H L Ω) (g : Ω → K) (v : Measure Ω) : Prop where
  integrable_pair {X : W} (F : Score (H.pred X)) (G : Score (L.pred X)) :
    F.L2 → G.L2 → Integrable (fun ω => J.pair ω F G) v
  delta {X : W} (x : H.pred X) (y : L.pred X) : Measurable (J.delta x y)
  prize {ι : Type} [Fintype ι] [Nonempty ι] (T : ι → Ω → ℝ) :
    (∀ i, Integrable (T i) v) →
    Integrable (fun ω => ⨆ i, v[T i|MeasurableSpace.comap g inferInstance] ω) v
  payoff {ι : Type} [Fintype ι] (T : ι → Ω → ℝ)
      {X : W} (y : L.pred X) (x : ι → H.pred X) :
    (∀ i, Integrable (T i) v) → 0 < rk y →
    Integrable (fun ω => ∑ i, J.chance y (x i) ω * T i ω) v

theorem observable [CompactSpace Ω] [OpensMeasurableSpace Ω] (J : Joint H L Ω)
    {g : Ω → K} (hg : Measurable g) (v : Measure Ω) [IsProbabilityMeasure v] :
    Observable J g v where
  integrable_pair _ _ := J.integrable_pair
  delta x y := (J.continuous_delta x y).measurable
  prize _ h := (prize_partition hg h).1
  payoff _ _ _ _ h hy := integrable_finsetSum _ fun i _ => J.integrable (h i) hy _

end OAI.ArithmeticGeometry.Langlands.Viaduct
