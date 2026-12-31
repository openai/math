module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.Sky
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernelMode

/-!
# Symmetry of the preliminary spectrum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate



namespace IsSignedSpectrum

open Analysis.Langlands

variable {S : Set Nat.Primes} {a : ℝ} {b : Nat.Primes × ℕ+ → ℂ}
variable {μ ν μ' ν' : Measure ℝ}

lemma atom (p : IsSignedSpectrum S a b μ ν)
    (q : IsSignedSpectrum S a b μ' ν')
    [NullSingletonClass ν] [NullSingletonClass ν'] (t : ℝ) : μ {t} = μ' {t} := by
  simpa using congrArg (fun x : Measure ℝ => x {t}) (p.unique q)

lemma reflect (p : IsSignedSpectrum S a b μ ν) :
    IsSignedSpectrum S a (fun q => conj (b q)) (μ.map Neg.neg) (ν.map Neg.neg) := by
  have e : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  have m {α : Measure ℝ} (h : α.HasTemperateGrowth) : (α.map Neg.neg).HasTemperateGrowth := by
    obtain ⟨n,hn⟩ := h.exists_integrable
    exact ⟨n,e.integrable_map_iff.mpr (by simpa [Function.comp_def] using hn)⟩
  refine ⟨m p.pos,m p.neg,fun f hf hc => ?_⟩
  rw [e.integral_map,e.integral_map, ← timeKernel_comp_neg]
  simpa only [angFT_comp_neg] using p.represents (fun x => f (-x))
    (hf.comp contDiff_id.neg) (hc.comp_homeomorph (Homeomorph.neg ℝ))

end IsSignedSpectrum

namespace SpecSky

open MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable (s : SpecSky E S h)

lemma M_eq (X : UDual G) {ν r} (p : IsSpectralPair S (poleCoeff X) (traceCoeff h X) ν r) :
    s.M X = ν := by
  apply (s.pure X).ext ⟨_,p.countable,Measure.support_mem_ae⟩
  intro t
  have : ∀ f : ℝ → ℝ, NullSingletonClass (weightMeasure volume f) := fun _ =>
    ⟨fun _ => weightMeasure_absolutelyContinuous _ _ (by simp)⟩
  rw [M_singleton, (s.signed X).atom p.signed]
  simp

lemma M_one : s.M 1 = spectralMeasure S 1 1 := by
  apply M_eq (r := scalarResidual S)
  rw [poleCoeff_one, traceCoeff_one s.input.prob]
  exact s.scalar.to_pair s.input.sparse

lemma reflect (X Y : UDual G) (hc : ∀ g, conj (X.char g) = Y.char g) :
    (s.M X).map Neg.neg = s.M Y := by
  have hd : X.dim = Y.dim := by
    simpa [UDual.char, URep.char, UDual.dim] using hc 1
  have m (μ : Measure G) : conj (charMoment μ X) = charMoment μ Y := by
    rw [charMoment, map_div₀, ← integral_conj]
    simp [hc, hd, charMoment]
  have p : poleCoeff X = poleCoeff Y := by
    simpa [charMoment_haarProb] using m (haarProb G)
  have k := (s.signed X).reflect
  rw [p, show (fun q => conj (traceCoeff h X q)) = traceCoeff h Y from funext fun _ => m _] at k
  have eq (μ : Measure ℝ) (t : ℝ) : μ.map Neg.neg {t} = μ {-t} := by
    rw [Measure.map_apply measurable_neg (measurableSet_singleton _)]
    exact congrArg _ (Set.ext fun x => neg_eq_iff_eq_neg)
  have : NullSingletonClass ((s.dark X).map Neg.neg) := ⟨fun t => by rw [eq]; simp⟩
  apply ((s.pure X).map measurable_neg).ext (s.pure Y)
  intro t
  rw [eq, M_singleton, M_singleton, ← eq, k.atom (s.signed Y)]

variable {s}

open scoped Real Topology

lemma Heavy.finite (h : s.Heavy) (X) (K) (hK : IsCompact K) :
    (K ∩ points (s.M X)).Finite := by
  by_contra hInf
  obtain ⟨n,hn⟩ := exists_nat_gt (X.dim * (s.M X).real K / (2 * π))
  obtain ⟨a,ha,rfl⟩ := Set.Infinite.exists_subset_card_eq hInf n
  apply (div_lt_iff₀ (by positivity)).mp hn |>.not_ge
  calc
    _ = ∑ _t ∈ a, 2 * π := by simp
    _ ≤ ∑ t ∈ a, X.dim * (s.M X).real {t} := Finset.sum_le_sum fun t ht =>
      h.mass X t (ha ht).2
    _ = X.dim * (s.M X).real (⋃ t ∈ a, ({t} : Set ℝ)) := by
      rw [measureReal_biUnion_finset _ (fun _ _ => measurableSet_singleton _)
        (fun _ _ => isCompact_singleton.measure_lt_top.ne), Finset.mul_sum]
      exact fun _ _ _ _ e => Set.disjoint_singleton.mpr e
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply measureReal_mono _ hK.measure_lt_top.ne
      exact Set.iUnion₂_subset fun t ht => Set.singleton_subset_iff.mpr (ha ht).1

lemma ae_points (s : SpecSky E S h) (X) : points (s.M X) ∈ ae (s.M X) := by
  have e : points (s.M X) = points (s.light X) := by simp [points, M_singleton]
  rw [e]
  exact ae_restrict_mem (countable_points _).measurableSet

lemma Heavy.support (h : s.Heavy) (X) : (s.M X).support ⊆ points (s.M X) := by
  intro x hx
  by_contra he
  obtain ⟨K,hK,hm⟩ := exists_compact_mem_nhds x
  let P := K ∩ points (s.M X)
  have he' : x ∉ P := fun hp => he hp.2
  have : Pᶜ ∈ 𝓝 x := (h.finite X K hK).isClosed.isOpen_compl.mem_nhds he'
  apply ((Measure.mem_support_iff_forall _).mp hx (K ∩ Pᶜ) (inter_mem hm this)).ne'
  exact measure_mono_null (show K ∩ Pᶜ ⊆ (points (s.M X))ᶜ from
    fun _ hx h => hx.2 ⟨hx.1,h⟩) (s.ae_points X)

lemma Heavy.discrete (h : s.Heavy) (X) (K) (hK : IsCompact K) :
    (K ∩ (s.M X).support).Finite :=
  (h.finite X K hK).subset (Set.inter_subset_inter_right _ (h.support X))

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
