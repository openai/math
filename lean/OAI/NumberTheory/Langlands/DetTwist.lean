module

public import OAI.NumberTheory.Langlands.ArchIndCore
public import OAI.NumberTheory.Langlands.MGL
public import OAI.NumberTheory.Langlands.HilbRep.SmoothTo
import OAI.NumberTheory.Langlands.IndSpec.Twist
import OAI.NumberTheory.Langlands.HilbRep.IsIso.Iso
import OAI.NumberTheory.Langlands.HilbRep.SmoothTwist
import OAI.NumberTheory.Langlands.Blocks.MatrixGroupLower
import OAI.NumberTheory.Langlands.HilbRep.Basic

/-! Twisting normalized induction and principal series. -/

public section

namespace OAI.NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] [HasArchInd]
  {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

lemma Blocks.lowerInd_detTwist (τ : HilbRep (∀ i, MGL (s.size i) K)) (η : LocalChar K) :
    ((s.lowerInd τ).detTwist η).IsIso
      (s.lowerInd (τ.twist (s.leviChar (fun _ => η)))) :=
  (s.lowerSpec K).ind_twist _ _ _ fun p => by
    change η (MGL.det p.val) = ∏ i, η (MGL.det (s.lowerProj p i))
    rw [s.det_lower, map_prod]

omit [HasArchInd] in
private lemma twist_twist {G : Type} [Group G] [TopologicalSpace G]
    (π : HilbRep G) (χ η : G →ₜ* ℂˣ) :
    (π.twist χ).twist η = π.twist (χ * η) := by
  rw [HilbRep.twist, HilbRep.twist, HilbRep.twist]
  congr 1
  apply MonoidHom.ext
  intro g
  change (η g : ℂ) • (χ g : ℂ) • π.ρ g =
    ((χ g : ℂ) * η g) • π.ρ g
  rw [mul_comm, mul_smul]

lemma Arch.principal_detTwist (χ : Fin n → LocalChar K) (η : LocalChar K) :
    ((principal χ).detTwist η).IsIso (principal fun i => χ i * η) := by
  have h := (Blocks.ones n).lowerInd_detTwist ((Blocks.ones n).leviLine χ) η
  have e : (Blocks.ones n).leviChar χ * (Blocks.ones n).leviChar (fun _ => η) =
      (Blocks.ones n).leviChar (fun i => χ i * η) := by
    ext g : 1
    simp [Blocks.leviChar_apply, Finset.prod_mul_distrib]
  unfold Blocks.leviLine at h
  rw [twist_twist, e] at h
  exact h

omit [HasArchInd] in
lemma HilbRep.SmoothTo.twist {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
    {π σ : HilbRep G} (h : π.SmoothTo σ) (χ : G →ₜ* ℂˣ) :
    (π.twist χ).SmoothTo (σ.twist χ) := by
  obtain ⟨T, hd, ht⟩ := h
  let L := (σ.sTwist χ).comp (T.comp (π.sTwistEquiv χ).symm.toContinuousLinearMap)
  have hL (x) : L (π.sTwist χ x) = σ.sTwist χ (T x) := by
    change σ.sTwist χ (T ((π.sTwistEquiv χ).symm ((π.sTwistEquiv χ) x))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨L, ?_, ?_⟩
  · exact (σ.sTwistEquiv χ).surjective.denseRange.comp
      (hd.comp (π.sTwistEquiv χ).symm.surjective.denseRange T.continuous)
      (σ.sTwistEquiv χ).continuous
  intro g v
  obtain ⟨x, rfl⟩ := (π.sTwist_bijective χ).2 v
  rw [sρ_sTwist, map_smul, hL, hL, sρ_sTwist, ht]

lemma HilbRep.SmoothTo.of_principal_detTwist
    {χ : Fin n → LocalChar K} {π : HilbRep (MGL n K)}
    (h : (Arch.principal χ).SmoothTo π) (η : LocalChar K) :
    (Arch.principal (fun i => χ i * η)).SmoothTo (π.detTwist η) :=
  (Arch.principal_detTwist χ η).symm.smoothTo.trans (h.twist _)

end OAI.NumberTheory.Langlands
