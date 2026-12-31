module

public import OAI.NumberTheory.Langlands.Arch.Rect.Section
public import OAI.NumberTheory.Langlands.HilbRep.SmoothPW
public import OAI.NumberTheory.Langlands.Arch.Detection
import OAI.NumberTheory.Langlands.Arch.Rect.Pairing
import OAI.NumberTheory.Langlands.Arch.Rect.Detect
import OAI.NumberTheory.Langlands.Admissible
import OAI.NumberTheory.Langlands.IndSpec.KUnitary
import OAI.NumberTheory.Langlands.HilbRep.PeterWeyl
import OAI.NumberTheory.Langlands.ProjBasic
import OAI.NumberTheory.Langlands.HilbRep.Smoothing

/-!
# Totality of frame test sections and cell detection
-/

namespace OAI.NumberTheory.Langlands.Arch.Rect

open _root_.MeasureTheory MGL HilbRep
open scoped Matrix.Norms.Elementwise InnerProductSpace

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  (π : HilbRep G) (K : Subgroup G) [CompactSpace K]
  (ha : (π.res K).Admissible)

include ha

public lemma fg_range_sProj (τ : UDual K) : (π.sProj K τ).range.FG := by
  apply (Submodule.fg_map_iff π.sVal.toLinearMap HilbRep.Smooth.val_injective).mp
  refine (ha.fg_range_proj τ).of_le ?_
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨x.val,(π.val_sProj K τ x).symm⟩

lemma total (hu : (π.res K).Unitary)
    {E : Set π.Smooth} (sep : ∀ y : π.Smooth, y ≠ 0 → ∃ x ∈ E, ⟪y.val,x.val⟫_ℂ ≠ 0)
    (U : Submodule ℂ π.Smooth) (h : ∀ τ, ∀ x ∈ E, π.sProj K τ x ∈ U)
    {x : π.Smooth} (hx : π.KFinite K x) : x ∈ U := by
  obtain ⟨s,e⟩ := π.exists_sum_sProj K hx
  rw [← e]
  refine U.sum_mem fun τ _ => ?_
  let V := (U ⊓ (π.sProj K τ).range).map π.sVal.toLinearMap
  have : FiniteDimensional ℂ V := Module.Finite.iff_fg.mpr
    (((fg_range_sProj π K ha τ).of_le inf_le_right).map _)
  suffices (π.sProj K τ x).val ∈ V by
    obtain ⟨z,hz,e⟩ := this
    rw [← HilbRep.Smooth.ext e]
    exact hz.1
  rw [π.val_sProj, ← V.orthogonal_orthogonal]
  intro y hy
  rw [← hu.inner_proj]
  by_contra hn
  obtain ⟨z,hz⟩ := π.exists_smooth_of_kFinite K ha
    ((π.res K).proj_mem_finitePart τ y)
  have hne : z ≠ 0 := by
    rintro rfl
    rw [← hz] at hn
    exact hn (inner_zero_left _)
  obtain ⟨w,hw,e⟩ := sep z hne
  rw [hz, hu.inner_proj, ← π.val_sProj] at e
  exact e (inner_eq_zero_symm.mp (hy _ ⟨_,⟨h τ w hw,w,rfl⟩,rfl⟩))

end

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  [MeasurableSpace K] [BorelSpace K] [HasArchRecur]
  {m : ℕ} (σ : HilbRep (MGL m K)) (χ : LocalChar K)

local notation "π" => lift σ χ
local notation "C" => maxK (m+1) K

public lemma packet_total (ha : ((π).res C).Admissible)
    (U : Submodule ℂ (π).Smooth)
    (h : ∀ τ (Φ : Test m K) (p : Valid Φ) (v : σ.Smooth), σ.KFinite (maxK m K) v →
      (π).sProj C τ (packetSection σ χ p v.val) ∈ U)
    {x : (π).Smooth} (hx : (π).KFinite C x) : x ∈ U := by
  let V := σ.sVal '' {v : σ.Smooth | σ.KFinite (maxK m K) v}
  have d : Dense V :=
    σ.denseRange_sVal.dense_image σ.sVal.continuous (σ.dense_smooth_kFinite _)
  let E := {f | ∃ v ∈ V, ∃ Φ, ∃ p : Valid Φ, f = packetSection σ χ p v}
  refine total _ C ha ?_ (E := E) ?_ U ?_ hx
  · intro k v
    exact ((lastBlocks m).lowerSpec K).norm_ind_K (extendLast σ χ) k.val k.prop v
  · intro y hy
    obtain ⟨v,hv,Φ,p,e⟩ := separates σ χ y hy d
    exact ⟨_,⟨v,hv,Φ,p,rfl⟩,e⟩
  · rintro τ _ ⟨_,⟨v,hv,rfl⟩,Φ,p,rfl⟩
    exact h τ Φ p v hv

public lemma packet_ext (ha : ((π).res C).Admissible)
    (T : (π).Smooth →L[ℂ] ℂ)
    (h : ∀ (Φ : Test m K) (p : Valid Φ) (v : σ.Smooth),
      T (packetSection σ χ p v.val) = 0) :
    T = 0 := by
  have key (x : (π).Smooth) (hx : (π).KFinite C x) : x ∈ T.ker := by
    refine packet_total σ χ ha _ (fun τ Φ p v _ => ?_) hx
    change T ((π).sCompactOp C τ.projWeight _) = 0
    rw [(π).map_sCompactOp C τ.continuous_projWeight]
    simp only [sρ_packet, map_smul, h, smul_zero, integral_zero]
  ext x
  exact closure_minimal (fun y => key _) T.isClosed_ker ((π).dense_smooth_kFinite C x)

omit [MeasurableSpace K] [BorelSpace K] in
public lemma recur_admissible (η : Fin (m+1) → LocalChar K) :
    ((recur η).res C).Admissible := by
  obtain ⟨e,he,-⟩ := HasArchRecur.recIso η
  exact (principal_admissible η).of_denseRange e.toContinuousLinearEquiv.toContinuousLinearMap
    (fun k => he k.val) e.surjective.denseRange

public theorem stepBoundary_proof : StepBoundary where
  detected {K} _ _ _ {m} η ψ hψ T hT hn := by
    borelize K
    by_contra hd
    refine hn (packet_ext (principalTail η) (η (Fin.last m)) (recur_admissible η) T
      (fun Φ p v => ?_))
    by_contra nt
    exact hd (packet_detected hψ hT p v.val nt)

end OAI.NumberTheory.Langlands.Arch.Rect
