module

public import OAI.NumberTheory.Langlands.ArchClosure

/-!
# Absolute Galois groups at archimedean places
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AbsGal

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

theorem _root_.OAI.NumberTheory.Langlands.isometry_archAlgEquiv_symm : Isometry (archAlgEquiv K).symm := by
  intro x y
  rw [← (isometry_archAlgEquiv K).edist_eq, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]

private theorem exists_archConj :
    ∃ σ : AbsGal K, absDegree K = 1 →
      ∀ x, archAlgEquiv K (σ x) = starRingEnd ℂ (archAlgEquiv K x) := by
  by_cases h : absDegree K = 1
  · let e := archAlgEquiv K
    let σ : AbsGal K :=
      { (e.trans Complex.conjAe.toRingEquiv).trans e.symm with
        commutes' := fun x => by
          apply e.injective
          obtain ⟨t, rfl⟩ := surjective_realHom h x
          change e (e.symm (starRingEnd ℂ (archAlgEquiv K _))) = archAlgEquiv K _
          rw [RingEquiv.apply_symm_apply, archAlgEquiv_algebraMap, archEmb_realHom,
            Complex.conj_ofReal] }
    exact ⟨σ, fun _ x => e.apply_symm_apply _⟩
  · exact ⟨1, fun h' => (h h').elim⟩

/-- Complex conjugation for a real field; trivial at a complex field. -/
def archConj : AbsGal K := (exists_archConj K).choose

variable {K}

theorem archAlgEquiv_archConj (h : absDegree K = 1) (x : AlgClosure K) :
    archAlgEquiv K (archConj K x) = starRingEnd ℂ (archAlgEquiv K x) :=
  (exists_archConj K).choose_spec h x

theorem eq_one_of_complex (h : absDegree K = 2) (σ : AbsGal K) : σ = 1 := by
  refine AlgEquiv.ext fun x => ?_
  obtain ⟨y, hy⟩ := surjective_archEmb h (archAlgEquiv K x)
  have hx : algebraMap K (AlgClosure K) y = x :=
    (archAlgEquiv K).injective (by rwa [archAlgEquiv_algebraMap])
  rw [← hx]
  exact σ.commutes y

theorem archConj_ne_one (h : absDegree K = 1) : archConj K ≠ 1 := by
  intro he
  obtain ⟨x, hx⟩ := (archAlgEquiv K).surjective Complex.I
  have he' := archAlgEquiv_archConj h x
  rw [he] at he'
  change archAlgEquiv K x = _ at he'
  rw [hx, Complex.conj_I] at he'
  exact Complex.I_ne_zero (neg_eq_self.mp he'.symm)

theorem eq_one_or_archConj (σ : AbsGal K) : σ = 1 ∨ σ = archConj K := by
  rcases absDegree_arch K with h | h
  · let e := archAlgEquiv K
    let f := ((e.symm.trans σ.toRingEquiv).trans e).toRingHom
    have hf : Continuous f :=
      (isometry_archAlgEquiv K).continuous.comp
        ((isometry_of_isAlgebraic σ.toAlgHom).continuous.comp
          (isometry_archAlgEquiv_symm K).continuous)
    have he (x : AlgClosure K) : e (σ x) = f (e x) := by
      change _ = e (σ (e.symm (e x)))
      rw [RingEquiv.symm_apply_apply]
    rcases Complex.ringHom_eq_id_or_conj_of_continuous hf with h' | h'
    · left
      refine AlgEquiv.ext fun x => e.injective ?_
      rw [he, h']
      rfl
    · right
      refine AlgEquiv.ext fun x => e.injective ?_
      rw [he, h']
      exact (archAlgEquiv_archConj h x).symm
  · exact .inl (eq_one_of_complex h σ)

theorem eq_archConj_of_ne {σ : AbsGal K} (h : σ ≠ 1) : σ = archConj K :=
  (eq_one_or_archConj σ).resolve_left h

theorem arch_inv (σ : AbsGal K) : σ⁻¹ = σ := by
  by_cases h : σ = 1
  · rw [h, inv_one]
  · exact (eq_archConj_of_ne (inv_ne_one.mpr h)).trans (eq_archConj_of_ne h).symm

theorem arch_mul {σ τ : AbsGal K} (hσ : σ ≠ 1) (hτ : τ ≠ 1) :
    σ * τ = 1 := by
  rw [eq_archConj_of_ne hσ, eq_archConj_of_ne hτ]
  exact (congrArg (archConj K * ·) (arch_inv (archConj K))).symm.trans (mul_inv_cancel _)

theorem finite_arch (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    Finite (AbsGal K) := by
  refine Finite.of_surjective (fun b : Bool => if b then 1 else archConj K) ?_
  intro σ
  rcases eq_one_or_archConj σ with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

end OAI.NumberTheory.Langlands.AbsGal
