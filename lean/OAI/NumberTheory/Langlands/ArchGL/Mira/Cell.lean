module

public import OAI.NumberTheory.Langlands.ArchIndCell
public import Mathlib.MeasureTheory.Function.L2Space
public import OAI.NumberTheory.Langlands.HilbRepCore
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import OAI.Analysis.Langlands.HilbRepGram

/-!
# L² open-cell model of induction and its restriction

If H contains the unipotent chart group, the restriction depends only on a restriction
of the inducing representation.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Mira

open Analysis.Langlands

open _root_.MeasureTheory
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [SecondCountableTopology X] [LocallyCompactSpace X]
  (ν : Measure X) [IsFiniteMeasureOnCompacts ν]

omit [CompleteSpace V] in
private lemma dense_l2 :
    Dense {w : Lp V 2 ν | ∃ f : X → V, Continuous f ∧ HasCompactSupport f ∧ w =ᵐ[ν] f} := by
  intro w
  rw [EMetric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hlt⟩ := exists_between hε
  obtain ⟨f, hs, hb, hc, hf⟩ :=
    (Lp.memLp w).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hδ.ne'
  refine ⟨hf.toLp f, ⟨f, hc, hs, hf.coeFn_toLp⟩, lt_of_le_of_lt ?_ hlt⟩
  rw [Lp.edist_def, eLpNorm_congr_ae (Filter.EventuallyEq.sub .rfl hf.coeFn_toLp)]
  exact hb

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace M]
  [IsMatrixLie G] [IsMatrixLie M]
  {s : IndSpec G P M} [s.CompactSound] {U : Subgroup G} {τ σ : HilbRep M}
  (hc : s.CellProps U)

include hc

/-- Model on a chart space X homeomorphic to the unipotent U. -/
lemma exists_cell_model [MeasurableSpace U] [BorelSpace U]
    (hu : τ.Unitary) (u : X ≃ₜ U) (e : τ ≃ₗᵢ[ℂ] V)
    (hm : s.IsCellMeasure U (ν.map u)) :
    ∃ T : s.ind τ ≃ₗᵢ[ℂ] Lp V 2 ν, ∀ f : s.sections τ,
      ∀ᵐ x ∂ν, T (s.encode τ f) x = e (f.val (u x)) := by
  let F (f : s.sections τ) (x : X) := e (f.val (u x))
  have innerF (f g : s.sections τ) :
      Integrable (fun x => ⟪F f x, F g x⟫_ℂ) ν ∧
      ⟪s.encode τ f, s.encode τ g⟫_ℂ = ∫ x, ⟪F f x, F g x⟫_ℂ ∂ν := by
    have h := hm.inner hu f g
    rw [u.measurableEmbedding.integrable_map_iff, u.measurableEmbedding.integral_map] at h
    simp only [F, e.inner_map_map]
    exact h
  have memF (f : s.sections τ) : MemLp (F f) 2 ν := by
    have h : Continuous (F f) :=
      e.continuous.comp (f.property.1.comp (continuous_subtype_val.comp u.continuous))
    apply (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
    exact (innerF f f).1.norm.congr (ae_of_all _ fun x => by
      simp [inner_self_eq_norm_sq_to_K])
  let v (f) := (memF f).toLp (F f)
  have hv (f) : v f =ᵐ[ν] F f := (memF f).coeFn_toLp
  have hgram (f g) : ⟪s.encode τ f, s.encode τ g⟫_ℂ = ⟪v f, v g⟫_ℂ := by
    rw [(innerF f g).2, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv f, hv g] with x hx hy
    rw [hx, hy]
  obtain ⟨T, hT⟩ := extend_gram (s.encode τ) v
    ((s.compactModel τ).dense.mono Submodule.subset_span) hgram
  have hsurj : Function.Surjective T := by
    intro w
    refine closure_minimal ?_ T.isometry.isClosedEmbedding.isClosed_range (dense_l2 ν w)
    rintro w' ⟨g, hg, hgs, hw⟩
    obtain ⟨f, hf, -⟩ := hc.mkSection τ (e.symm ∘ (g ∘ u.symm))
      (e.symm.continuous.comp (hg.comp u.symm.continuous))
      ((hgs.comp_homeomorph u.symm).comp_left (map_zero _))
    refine ⟨s.encode τ f, ?_⟩
    rw [hT]
    refine Lp.ext ((hv f).trans (Filter.EventuallyEq.trans ?_ hw.symm))
    exact ae_of_all _ (fun x => by simp [F, hf])
  refine ⟨.ofSurjective T hsurj, fun f => ?_⟩
  change T (s.encode τ f) =ᵐ[ν] F f
  rw [hT]
  exact hv f

/-- Restriction isomorphism. -/
lemma cell_iso_res [LocallyCompactSpace U] (hut : τ.Unitary) (hus : σ.Unitary)
    (H : Subgroup G) (hle : U ≤ H) (e : τ ≃ₗᵢ[ℂ] σ)
    (he : ∀ p, s.emb p ∈ H → ∀ x, e (τ.ρ (s.proj p) x) = σ.ρ (s.proj p) (e x)) :
    ((s.ind τ).res H).IsIso ((s.ind σ).res H) := by
  borelize (↥U)
  have : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨μ, hμ, hm⟩ := hc.measure
  let u := Homeomorph.refl U
  have hm' : s.IsCellMeasure U (μ.map u) := by
    change s.IsCellMeasure U (μ.map id)
    rwa [Measure.map_id]
  obtain ⟨T, hT⟩ := exists_cell_model μ hc hut u e hm'
  obtain ⟨S, hS⟩ := exists_cell_model μ hc hus u (.refl ..) hm'
  change ∀ f, ∀ᵐ x ∂μ, T (s.encode τ f) x = e (f.val x) at hT
  change ∀ f, ∀ᵐ x ∂μ, S (s.encode σ f) x = f.val x at hS
  refine ⟨T.trans S.symm, fun g v => ?_⟩
  change S.symm (T ((s.ind τ).ρ g.val v)) = (s.ind σ).ρ g.val (S.symm (T v))
  apply S.injective
  rw [S.apply_symm_apply]
  suffices ∀ w, T ((s.ind τ).ρ g.val (T.symm w)) = S ((s.ind σ).ρ g.val (S.symm w)) by
    simpa using this (T v)
  intro w
  refine closure_minimal ?_ (isClosed_eq
    (show Continuous (fun w => T ((s.ind τ).ρ g.val (T.symm w))) by fun_prop)
    (show Continuous (fun w => S ((s.ind σ).ρ g.val (S.symm w))) by fun_prop)) (dense_l2 μ w)
  · rintro w ⟨f, hf, hfs, hw⟩
    obtain ⟨t, ht, ht0⟩ := hc.mkSection τ (e.symm ∘ f)
      (e.symm.continuous.comp hf) (hfs.comp_left (map_zero _))
    obtain ⟨r, hr, hr0⟩ := hc.mkSection σ f hf hfs
    have ht' : T.symm w = s.encode τ t := by
      apply T.injective
      rw [T.apply_symm_apply]
      apply Lp.ext
      filter_upwards [hT t, hw] with x hx hx'
      simp [hx', hx, ht]
    have hr' : S.symm w = s.encode σ r := by
      apply S.injective
      rw [S.apply_symm_apply]
      apply Lp.ext
      filter_upwards [hS r, hw] with x hx hx'
      rw [hx', hx, hr]
    rw [Set.mem_ofPred, ht', hr', ← s.encode_shift, ← s.encode_shift]
    apply Lp.ext
    filter_upwards [hT (s.shift τ g.val t), hS (s.shift σ g.val r)] with x hx hx'
    rw [hx, hx', s.shift_apply, s.shift_apply]
    have hxg := H.mul_mem (hle x.property) g.property
    by_cases hc' : x.val * g.val ∈ s.cell U
    · obtain ⟨⟨p, y⟩, hpy⟩ := hc'
      change s.emb p * y.val = _ at hpy
      rw [← hpy] at hxg ⊢
      have hp : s.emb p ∈ H := (H.mul_mem_cancel_right (hle y.property)).mp hxg
      rw [t.property.2, r.property.2, map_smul, he p hp, ht, hr]
      simp
    · rw [ht0 _ hc', hr0 _ hc', map_zero]

end OAI.NumberTheory.Langlands.ArchGL.Mira
