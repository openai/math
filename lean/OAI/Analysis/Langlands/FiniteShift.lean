module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Normed.Ring.Units

/-! Inversion of small averaging operators on a finite-dimensional shift-invariant space. -/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Langlands
open Set Filter MeasureTheory Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Submodule ℝ C(G, ℝ)}

private theorem shift_op (h : ∀ (p : V) (z : G), ∃ q : V, ∀ x, q.val x = p.val (x * z)) :
    ∃ R : G → (V →ₗ[ℝ] V), (∀ z p x, (R z p).val x = p.val (x * z⁻¹)) ∧
      (∀ p, Continuous fun z ↦ R z p) := by
  choose r hr using h
  let R (z : G) : V →ₗ[ℝ] V :=
    { toFun := fun p ↦ r p z⁻¹
      map_add' := by
        intro p q
        ext
        simp [hr]
      map_smul' := by
        intro c p
        ext
        simp [hr] }
  refine ⟨R, fun z p ↦ hr p z⁻¹, fun p ↦ continuous_induced_rng.mpr ?_⟩
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [Function.comp_apply, R, LinearMap.coe_mk, AddHom.coe_mk, hr]
  exact p.val.continuous.comp' (continuous_snd.mul continuous_fst.inv)

variable [MeasurableSpace G] [OpensMeasurableSpace G]

private theorem finite_shift_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (e : V ≃L[ℝ] F)
    (hV : ∀ (p : V) (z : G), ∃ q : V, ∀ x, q.val x = p.val (x * z))
    {S O : Set V} (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ U ∈ 𝓝 (1 : G), ∀ μ : Measure G, IsProbabilityMeasure μ → μ Uᶜ = 0 →
      ∃ L : V →L[ℝ] V, MapsTo L S O ∧
        (∀ p x, (∫ z, (L p).val (x * z⁻¹) ∂μ) = p.val x) := by
  obtain ⟨R, hR, hc⟩ := shift_op hV
  let A (z : G) : F →L[ℝ] F :=
    LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ R z ∘ₗ e.symm.toLinearMap)
  have he (z : G) (p : F) : A z p = e (R z (e.symm p)) := rfl
  have hA : Continuous A := by
    rw [continuous_clm_apply]
    intro p
    simp_rw [he]
    exact e.continuous.comp (hc _)
  have hA1 : A 1 = 1 := by
    have h1 (p : V) : R 1 p = p := by ext; simp [hR]
    ext; simp [he, h1]
  have hmap : ∀ᶠ B : F →L[ℝ] F in 𝓝 1, ∀ p ∈ S, e.symm (B (e p)) ∈ O := by
    let act (q : (F →L[ℝ] F) × V) := e.symm (q.1 (e q.2))
    have hm : {(1 : F →L[ℝ] F)} ×ˢ S ⊆ act ⁻¹' O := by
      rintro ⟨-, p⟩ ⟨rfl, hp⟩
      simpa [act] using hSO hp
    obtain ⟨u, v, hu, -, hu1, hv, h⟩ := generalized_tube_lemma isCompact_singleton hS
      (hO.preimage (show Continuous act from by unfold act; fun_prop)) hm
    filter_upwards [hu.mem_nhds (hu1 rfl)] with B hB p hp
    exact @h (B,p) ⟨hB, hv hp⟩
  have hi : Tendsto Ring.inverse (𝓝 (1 : F →L[ℝ] F)) (𝓝 1) := by
    simpa using (NormedRing.inverse_continuousAt (1 : (F →L[ℝ] F)ˣ)).tendsto
  have hu : ∀ᶠ B : F →L[ℝ] F in 𝓝 1, IsUnit B := Units.isOpen.mem_nhds isUnit_one
  obtain ⟨ε, hε, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.and (hi.eventually hmap))
  refine ⟨_, (hA.tendsto 1) (Metric.closedBall_mem_nhds _ hε), ?_⟩
  rw [hA1]
  intro μ _ h
  change ∀ᵐ z ∂μ, dist (A z) 1 ≤ ε at h
  simp only [dist_eq_norm] at h
  have hsub : Integrable (fun z ↦ A z - 1) μ :=
    Integrable.of_bound (hA.sub continuous_const).aestronglyMeasurable ε h
  have hI : Integrable A μ := by
    change Integrable (A - (fun _ ↦ 1)) μ at hsub
    simpa using hsub.add (integrable_const (1 : F →L[ℝ] F))
  let B := ∫ z, A z ∂μ
  have hεB : dist B 1 ≤ ε := by
    simpa [dist_eq_norm, B, integral_sub hI (integrable_const 1)] using
      norm_integral_le_of_norm_le_const (f := fun z ↦ A z - 1) h
  obtain ⟨hb, hm⟩ := hB hεB
  let L := e.symm.toContinuousLinearMap.comp ((Ring.inverse B).comp e.toContinuousLinearMap)
  refine ⟨L, fun p hp ↦ hm p hp, fun p x ↦ ?_⟩
  let D : (F →L[ℝ] F) →L[ℝ] ℝ :=
    { toFun := fun C ↦ (e.symm (C (e (L p)))).val x
      map_add' := by simp
      map_smul' := by simp
      cont := (continuous_eval_const x).comp <|
        continuous_subtype_val.comp <| e.symm.continuous.comp <|
          continuous_id.clm_apply continuous_const }
  calc
    _ = ∫ z, D (A z) ∂μ := by simp [D, he, hR]
    _ = D B := D.integral_comp_comm hI
    _ = _ := by
      have : B (e (L p)) = e p := by
        simp only [L, ContinuousLinearMap.comp_apply]
        change B (e (e.symm (Ring.inverse B (e p)))) = _
        rw [e.apply_symm_apply]
        change (B * Ring.inverse B) (e p) = _
        rw [Ring.mul_inverse_cancel B hb]
        rfl
      change (e.symm (B (e (L p)))).val x = _
      rw [this, e.symm_apply_apply]

/-- Averaging by a sufficiently concentrated probability measure can
be undone on a finite-dimensional right-shift invariant space, and
maps a prescribed compact family into any chosen neighborhood of it
(by the undoing operator). -/
theorem invert_small_averaging [FiniteDimensional ℝ V]
    (hV : ∀ (p : V) (z : G), ∃ q : V, ∀ x, q.val x = p.val (x * z))
    {S O : Set V} (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ U ∈ 𝓝 (1 : G), ∀ μ : Measure G, IsProbabilityMeasure μ → μ Uᶜ = 0 →
      ∃ L : V →L[ℝ] V, MapsTo L S O ∧
        (∀ p x, (∫ z, (L p).val (x * z⁻¹) ∂μ) = p.val x) :=
  finite_shift_aux ((Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv) hV hS hO hSO

end OAI.Analysis.Langlands
