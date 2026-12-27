module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Evaluates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.SpecScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Analytic.Analytic

/-!
# Standalone entire-series analytic disk theorem
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof

open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal
open Ports

open Ports.Disk Probe P3 P3.Spec P3.Vol SharedCat

variable {S : Probe.{0}} [S.Saturated] {B : S.Stone} (q : B.Privacy)

abbrev spray : Spray (gBoard q ℂ) := ⟨canvas q, lens q, water q⟩

section Bridge

variable {f : ℂ → ℝ} {μ : Potential.Mass}

abbrev mass (h : Potential.HasCurvature f μ) : Mass where
  pos := μ.pos
  neg := μ.neg
  finite _ hK := ⟨h.finite.pos hK (Set.subset_univ _), h.finite.neg hK (Set.subset_univ _)⟩

lemma curvature (h : Potential.HasCurvature f μ) : Curvature f (mass h) where
  locallyIntegrable := MeasureTheory.locallyIntegrableOn_univ.mp h.locallyIntegrable
  test _ a b := h.test _ a b (Set.subset_univ _)

variable {C : Type 1} [LargeCategory C] [Preadditive C]
    {i : Disk.Index} (Q : BPair C) (H : C ⥤ ((prec i).site S).RAb) [H.Additive]

abbrev size (j : ℤ) := elen (((recoverB Q).map H).complex.homology j)

omit [S.Saturated] in
lemma reading_chain_iso (K : Q.Reading H) :
    Nonempty (K.chain ≅ ((recoverB Q).map H).complex) :=
  readingB_iso K (readingB Q H)

lemma reads {c : ℝ}
    (h : (∑' j, size Q H j) < ∞ ∧
      c = ∑' j, (-1)^j * (size Q H j).toReal) :
    Reads (lens q i) Q H c := by
  refine ⟨⟨readingB Q H⟩, fun K => ?_⟩
  obtain ⟨e⟩ := reading_chain_iso Q H K
  have hl j : lengths (lens q i) K.chain j = size Q H j := by
    rw [lengths, len_eq]
    exact RAb.entropy_iso ((HomologicalComplex.homologyFunctor _ _ j).mapIso e)
  simpa only [Euler, hl]

end Bridge


lemma priceable {F : Rows (gBoard q ℂ)} (h : F.Growth) (j z) :
    (gBoard q ℂ).Priceable (F.pivot j z) := by
  apply (priceable_iff q).mpr
  obtain ⟨n, hn⟩ := h
  refine ⟨(2 + ((Bound.Growth.const ‖z‖) + Bound.Growth.id))^n, fun t ht => ?_⟩
  have hm : (gBoard q ℂ).cost (F.pivot j z - 𝟙 _) (-t) ≤ F.jointCost z t :=
    ENNReal.le_tsum (f := fun k => (gBoard q ℂ).cost (F.pivot k z - 𝟙 _) (-t)) j
  apply (hm.trans (hn z t ht)).trans
  simp [ht]

lemma evaluates : Evaluates (spray q) := by
  intro Q hQ
  have h : Jensen.Sector (recoverB Q).blocks.p := by
    refine ⟨fun j => ?_, ?_, hQ.thin⟩
    · obtain ⟨n, hn⟩ := hQ.coeff j
      refine ⟨(2 + Bound.Growth.id)^n, fun k t ht => (hn k t ht).trans ?_⟩
      simp [add_nonneg (Nat.cast_nonneg k) ht]
    · obtain ⟨n, hn⟩ := hQ.growth
      refine ⟨(2 + Bound.Growth.id)^n, fun z t ht => (hn z t ht).trans ?_⟩
      simp [add_nonneg (norm_nonneg z) ht]
  constructor
  · refine ⟨priceable q hQ.growth, fun j => subharmonic_iff.mpr (h.subharmonic j),
      ?_, normalized_iff.mpr h.conclusion.majorant⟩
    obtain ⟨g, hg, hp, -⟩ := h.conclusion.polar
    exact ⟨g, subharmonic_iff.mpr hg, h.ae_regular.mono fun z => (hp z).mpr,
      fun z hz => Jensen.regular_iff.mp ((hp z).mp hz)⟩
  · exact ⟨_, curvature h.hasCurvature,
      fun i d => reads q Q _ (Analytic.length (recoverB Q) h (prec i) (disc d))⟩

theorem analyticDisks : AnalyticDisks := by
  intro T
  obtain ⟨S, _, B, h⟩ := fromSite T
  exact ⟨_, _, _, h, spray (⊤ : B.Privacy), evaluates _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof
