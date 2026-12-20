module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det

/-!
# Determinants under renaming

Including the clipped determinant, and determinants on finite axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {ι κ : Type} {f : ι → κ}

section Finite

variable [Finite ι] [Finite κ]

namespace QMat

set_option maxHeartbeats 800000 in
theorem gdet_ren (A : QMat ι ι) (hf : Function.Bijective f) :
    (A.ren f f).gdet = A.gdet := by
  let e : QCol ι ≃ₗ[ℝ] QCol κ :=
    renEquiv (Equiv.ofBijective f hf) (Equiv.refl _)
  have h : (A.ren f f).colMap = e.toLinearMap ∘ₗ A.colMap ∘ₗ e.symm.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    change (A.ren f f) * x = e (A * e.symm x)
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    exact ren_mul_ren A x hf.injective f id
  rw [gdet, h, LinearMap.det_conj, gdet]

theorem isUnit_ren {A : QMat ι ι} (hf : Function.Bijective f) :
    IsUnit (A.ren f f) ↔ IsUnit A := by
  rw [← gdet_pos, ← gdet_pos, gdet_ren _ hf]

theorem inv_ren (A : QMat ι ι) (hf : Function.Bijective f) :
    (A.ren f f)⁻¹ = A⁻¹.ren f f := by
  by_cases h : IsUnit A
  · apply inv_eq_of_mul_eq_one
    rw [ren_mul_ren _ _ hf.injective, mul_inv h, ren_one hf]
  · rw [inv_eq_zero_of_not_isUnit ((isUnit_ren hf).not.mpr h),
      inv_eq_zero_of_not_isUnit h, ren_zero]

end QMat

namespace HMat

theorem det_ren (A : HMat ι) (hf : Function.Bijective f) :
    (A.ren f).det = A.det :=
  QMat.gdet_ren A.mat hf

theorem detP_ren (A : HMat ι) (hf : Function.Bijective f) :
    (A.ren f).detP = A.detP := by
  by_cases ha : A.PosDef
  · rw [(ha.ren hf).detP_eq, ha.detP_eq, det_ren _ hf]
  · rw [detP_of_not_posDef ((posDef_ren hf).not.mpr ha), detP_of_not_posDef ha]

theorem inv_ren (A : HMat ι) (hf : Function.Bijective f) :
    (A.ren f)⁻¹ = A⁻¹.ren f :=
  ext (QMat.inv_ren A.mat hf)

theorem det_select_of_bijective (A : HMat κ) (hf : Function.Bijective f) :
    (A.select f).det = A.det := by
  let e := Equiv.ofBijective f hf
  change (A.select e).det = _
  rw [← ren_equiv_symm, det_ren _ e.symm.bijective]

theorem detP_select_of_bijective (A : HMat κ) (hf : Function.Bijective f) :
    (A.select f).detP = A.detP := by
  let e := Equiv.ofBijective f hf
  change (A.select e).detP = _
  rw [← ren_equiv_symm, detP_ren _ e.symm.bijective]

end HMat
end Finite

namespace HMat

variable {A : HMat ι} {s : Finset ι} {B : HMat κ} {t : Finset κ}

theorem det_restr_of_bijOn (hf : Set.BijOn f s t)
    (h : ∀ i ∈ s, ∀ j ∈ s, B (f i) (f j) = A i j) :
    (B.restr t).det = (A.restr s).det := by
  rw [← ren_restr_of_bijOn hf h, det_ren _ (hf.equiv : s ≃ t).bijective]

theorem On.det_restr_ren_of_subset [DecidableEq κ] (ha : A.On s) (hf : Set.InjOn f s)
    {s' : Finset ι} (hs : s' ⊆ s) :
    ((A.ren f).restr (s'.image f)).det = (A.restr s').det :=
  det_restr_of_bijOn (bijOn_finsetImage (hf.mono hs))
    fun _ hi _ hj => ha.ren_apply hf (hs hi) (hs hj)

theorem On.det_restr_ren [DecidableEq κ] (ha : A.On s) (hf : Set.InjOn f s) :
    ((A.ren f).restr (s.image f)).det = (A.restr s).det :=
  ha.det_restr_ren_of_subset hf (Finset.Subset.refl s)

theorem det_restr_ren [DecidableEq κ] (A : HMat ι) (s : Finset ι)
    (hf : Function.Injective f) :
    ((A.ren f).restr (s.image f)).det = (A.restr s).det :=
  det_restr_of_bijOn (bijOn_finsetImage hf.injOn)
    fun _ _ _ _ => ren_apply _ hf _ _

theorem detP_restr_of_bijOn (hf : Set.BijOn f s t)
    (h : ∀ i ∈ s, ∀ j ∈ s, B (f i) (f j) = A i j) :
    (B.restr t).detP = (A.restr s).detP := by
  rw [← ren_restr_of_bijOn hf h, detP_ren _ (hf.equiv : s ≃ t).bijective]

theorem On.detP_restr_ren_of_subset [DecidableEq κ] (ha : A.On s) (hf : Set.InjOn f s)
    {s' : Finset ι} (hs : s' ⊆ s) :
    ((A.ren f).restr (s'.image f)).detP = (A.restr s').detP :=
  detP_restr_of_bijOn (bijOn_finsetImage (hf.mono hs))
    fun _ hi _ hj => ha.ren_apply hf (hs hi) (hs hj)

theorem On.detP_restr_ren [DecidableEq κ] (ha : A.On s) (hf : Set.InjOn f s) :
    ((A.ren f).restr (s.image f)).detP = (A.restr s).detP :=
  ha.detP_restr_ren_of_subset hf (Finset.Subset.refl s)

theorem detP_restr_ren [DecidableEq κ] (A : HMat ι) (s : Finset ι)
    (hf : Function.Injective f) :
    ((A.ren f).restr (s.image f)).detP = (A.restr s).detP :=
  detP_restr_of_bijOn (bijOn_finsetImage hf.injOn)
    fun _ _ _ _ => ren_apply _ hf _ _

end HMat
end OAI.NumberTheory.BSD.RADCOM
