module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ensemble.Multi
public import OAI.ArithmeticGeometry.Langlands.BranchAPI

/-!
# Branch rows as allowed box tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Reading NumberField Classical

namespace Ensemble

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]

lemma slice_map {T U : Type} [CommRing T] [CommRing U]
    [Algebra (AinfC p) T] [Algebra (AinfC p) U]
    (φ : T →ₐ[AinfC p] U) {x : T} {y : U} (h : y ∣ φ x) (d) :
    slice p x d ≤ (slice p y d).comap φ := by
  rw [slice_def, slice_def]
  refine iSup₂_le fun r hr => le_trans ?_
    (Ideal.comap_mono (le_iSup₂_of_le r hr le_rfl))
  rw [boxSlice,boxPair,Ideal.span_le]
  rintro _ (rfl | he)
  · obtain ⟨c,hc⟩ := h
    rw [SetLike.mem_coe, Ideal.mem_comap, hc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert ..))
  · subst_vars
    rw [SetLike.mem_coe, Ideal.mem_comap, boxScale, AlgHom.commutes]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

variable {K : Type} [Field K] [NumberField K]

variable [BoxBranchAPI]

lemma xi_assoc [Fintype (K →+* Cp p)] :
    Associated (∏ σ : K →+* Cp p, AinfOrder.branch p σ 0) (algebraMap _ _ (xi p)) := by
  simpa [xi_def,boxScale] using BoxBranchAPI.product p K 0

lemma slice_mem {x : AinfC p} {m k : ℕ} {d} (hx : x ∈ slice p (xi p ^ m) d)
    (σ : K →+* Cp p) (hk : k ≤ m) :
    algebraMap _ _ x ∈ slice p (AinfOrder.branch p σ 0 ^ k) d := by
  have : Finite (K →+* Cp p) := by
    refine Finite.of_surjective (fun f : K →ₐ[ℚ] Cp p => f.toRingHom) (fun f => ?_)
    exact ⟨{ f with commutes' := RingHom.congr_fun (Subsingleton.elim (f.comp _) _) }, rfl⟩
  let _ := Fintype.ofFinite (K →+* Cp p)
  exact slice_map (Algebra.ofId ..) (by
    rw [map_pow]
    refine dvd_trans (pow_dvd_pow _ hk) (pow_dvd_pow_of_dvd ?_ _)
    exact dvd_trans (Finset.dvd_prod_of_mem (fun τ => AinfOrder.branch p τ 0)
      (Finset.mem_univ σ)) xi_assoc.dvd) d hx

def returnAlg (p : ℕ) [Fact p.Prime] : AinfOrder p ℚ →ₐ[AinfC p] AinfC p where
  toRingHom := AinfOrder.lift (RingHom.id _)
    ((algebraMap ℤ _).comp Rat.ringOfIntegersEquiv.toRingHom)
  commutes' _ := AinfOrder.lift_left _ _ _

lemma slice_rat_iff {x : AinfC p} {m : ℕ} {d} :
    algebraMap _ _ x ∈ slice p (AinfOrder.branch p (algebraMap ℚ (Cp p)) 0 ^ m) d ↔
    x ∈ slice p (xi p ^ m) d := by
  refine ⟨fun hx => ?_, fun hx => slice_mem hx _ le_rfl⟩
  let _ : Unique (ℚ →+* Cp p) := ⟨⟨algebraMap _ _⟩,fun _ => Subsingleton.elim ..⟩
  have h := (xi_assoc (p := p) (K := ℚ)).dvd'
  rw [Fintype.prod_unique, Subsingleton.elim (default : ℚ →+* Cp p) (algebraMap _ _)] at h
  have e : xi p ∣ returnAlg p (AinfOrder.branch p (algebraMap ℚ (Cp p)) 0) := by
    simpa using map_dvd (returnAlg p) h
  have he : returnAlg p (algebraMap _ _ x) ∈ slice p (xi p ^ m) d :=
    slice_map (returnAlg p) (by rw [map_pow]; exact pow_dvd_pow_of_dvd e _) d hx
  simpa using he

variable {ι X : Type} [Finite ι]

/-- Coordinate criterion for the complete row at depth d. -/
lemma basic_mem (b : Pack p ι X) (i) (z) (d) :
    z ∈ (b.basic i).ball d ↔ z i ∈ slice p (xi p ^ b.m) d := by
  let _ := Fintype.ofFinite ι
  rw [← slice_rat_iff]
  simp [Pack.basic,branch,combine_apply,finsum_eq_sum_of_fintype,Pi.single_apply,
    Algebra.smul_def]

/-- All branch rows of order up to m are allowed tests for the multi-row box price. -/
theorem allowed_branch [ProfileAPI] (b : Pack p ι X) (σ : K →+* Cp p)
    {k : ℕ} (hk : k ≤ b.m) (w : ι → AinfOrder p K) :
    Allowed b (branch σ k w) := by
  refine ⟨valid_branch .., fun d z hz => ?_⟩
  change combine p w z ∈ slice p (AinfOrder.branch p σ 0 ^ k) d
  let _ := Fintype.ofFinite ι
  rw [combine_apply,finsum_eq_sum_of_fintype]
  refine Ideal.sum_mem _ (fun i _ => ?_)
  rw [Algebra.smul_def]
  rw [balls,Submodule.mem_iInf] at hz
  exact Ideal.mul_mem_right _ _ (slice_mem ((basic_mem b i z d).mp
    (hz i)) σ hk)

end Ensemble

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
