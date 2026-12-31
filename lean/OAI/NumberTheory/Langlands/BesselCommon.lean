module

public import OAI.NumberTheory.Langlands.ArchGL.Arrows
import OAI.NumberTheory.Langlands.HilbRep.Intertwines.SchurIso
import OAI.NumberTheory.Langlands.HilbRep.Smoothing
import OAI.NumberTheory.Langlands.HilbRep.SmoothAction
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Unitary equivalence from a common Whittaker function
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open WithLp
open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] {π σ : HilbRep G}

/-- Two irreducible unitary representations sharing any nonzero matrix coefficient
must be equivalent. -/
lemma isIso_of_common_coeff
    (hu : π.Unitary) (hs : σ.Unitary) (hi : π.Irred) (hir : σ.Irred)
    (a : π →L[ℂ] ℂ) (b : σ →L[ℂ] ℂ) (x : π) (y : σ)
    (he : ∀ g, a (π.ρ g x) = b (σ.ρ g y)) (hne : a x ≠ 0) :
    π.IsIso σ := by
  let H := WithLp 2 (π × σ)
  let R : Submodule ℂ H :=
    { carrier := {p | ∀ g, a (π.ρ g p.fst) = b (σ.ρ g p.snd)}
      add_mem' := fun hp hq g => by simp [H, hp g, hq g]
      zero_mem' := fun g => by simp
      smul_mem' := fun _ _ hp g => by simp [H, hp g] }
  have hR : IsClosed (R : Set H) := by
    change IsClosed {p : WithLp 2 (π × σ) | ∀ g, a (π.ρ g p.fst) = b (σ.ρ g p.snd)}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (by fun_prop) (by fun_prop)
  have : CompleteSpace R := hR.completeSpace_coe
  let D (g) (p : H) : H := toLp 2 (π.ρ g p.fst, σ.ρ g p.snd)
  have hm (g) (p : H) (hp : p ∈ R) : D g p ∈ R := by
    intro h
    change a (π.ρ h (π.ρ g p.fst)) = b (σ.ρ h (σ.ρ g p.snd))
    simpa using hp (h * g)
  have ht (g) (p q) : ⟪D g p, q⟫_ℂ = ⟪p, D (g⁻¹) q⟫_ℂ :=
    congrArg₂ (· + ·) (hu.inner_left _ _ _) (hs.inner_left _ _ _)
  let i : π →L[ℂ] H := (prodContinuousLinearEquiv ..).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ..)
  have hd (g) (u) : R.starProjection (i (π.ρ g u)) = D g (R.starProjection (i u)) := by
    have e : i (π.ρ g u) = D g (i u) := congrArg (fun v => toLp 2 (π.ρ g u, v))
      (map_zero (σ.ρ g)).symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hm _ _ (R.starProjection_apply_mem _)) fun w hw => ?_
    rw [e, inner_sub_left, ht, ht, ← inner_sub_left]
    exact Submodule.starProjection_inner_eq_zero _ _ (hm _ _ hw)
  let T : π →L[ℂ] σ := (sndL ..).comp (R.starProjection.comp i)
  have hT : π.Intertwines σ T := fun g u => congrArg WithLp.snd (hd g u)
  refine hT.isIso_of_ne_zero hu hs hi hir fun hz => ?_
  let p := R.starProjection (i x)
  have hp : p ∈ R := R.starProjection_apply_mem _
  have hz' : p.snd = 0 := DFunLike.congr_fun hz x
  have h := Submodule.starProjection_inner_eq_zero (i x) _
    (R.sub_mem (show toLp 2 (x, y) ∈ R from he) hp)
  change ⟪x - p.fst, x - p.fst⟫_ℂ + ⟪0 - p.snd, y - p.snd⟫_ℂ = 0 at h
  rw [hz', sub_zero, inner_zero_left, add_zero, inner_self_eq_zero, sub_eq_zero] at h
  exact hne (by simpa [← h, hz'] using hp 1)

end OAI.NumberTheory.Langlands.HilbRep

namespace OAI.NumberTheory.Langlands.ArchGL

open LieTheory.Langlands

open _root_.MeasureTheory Arch
open scoped InnerProductSpace ComplexConjugate

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
  {π σ : HilbRep (MGL n K)}

local notation "G" => MGL n K

section Smoothing

variable [MeasurableSpace (MGL n K)] [BorelSpace (MGL n K)] (μ : Measure (MGL n K))
  [μ.IsHaarMeasure] {f : MGL n K → ℂ} (hf : Smooth f) (hs : HasCompactSupport f)

private lemma test {W : G → ℂ} (hc : Continuous W) (hne : W ≠ 0) :
    ∃ f : G → ℂ, Smooth f ∧ HasCompactSupport f ∧ (∫ g, f g * W g ∂μ) ≠ 0 := by
  by_contra! h
  exact hne (funext (HilbRep.eq_zero_of_smooth_test μ W hc h))

include hf hs in
private lemma map_smoothing (L : π.Smooth →L[ℂ] ℂ) (u : π.Smooth) :
    L (π.smoothing μ f u) = ∫ g, f g * coeff L u g ∂μ := by
  rw [π.smoothing_eq_sIntegral μ hf hs,
    π.map_sIntegral (π.sIntegrable_smul_sρ μ hf.continuous hs u)]
  simp [coeff_apply]

include μ in
private lemma common_aux (hu : π.Unitary) (hs' : σ.Unitary) (hi : π.Irred) (hir : σ.Irred)
    (L : π.Smooth →L[ℂ] ℂ) (u : π.Smooth) (M : σ.Smooth →L[ℂ] ℂ) (v : σ.Smooth)
    (he : coeff L u = coeff M v) (hne : coeff L u ≠ 0) : π.IsIso σ := by
  have hc : Continuous (coeff L u) := L.continuous.comp (π.continuous_sρ u)
  obtain ⟨f,hf,hs,h⟩ := test μ hc hne
  refine HilbRep.isIso_of_common_coeff hu hs' hi hir (L.comp (π.smoothing μ f))
    (M.comp (σ.smoothing μ f)) u v (fun g => ?_) ?_
  · change L (π.smoothing μ f (π.sρ g u)) = M (σ.smoothing μ f (σ.sρ g v))
    simp_rw [map_smoothing μ hf hs, ← coeff_mul, he]
  · rw [ContinuousLinearMap.comp_apply, map_smoothing μ hf hs]; exact h

-- The formal adjoint convolution acting on smooth vectors.
private def back (f : G → ℂ) (v : σ.Smooth) : σ.Smooth :=
  σ.sIntegral μ (fun g => conj (f g) • σ.sρ g⁻¹ v)

include hf hs

private lemma back_int (v : σ.Smooth) :
    σ.SIntegrable μ (fun g => conj (f g) • σ.sρ g⁻¹ v) := by
  refine σ.sIntegrable_of_hasCompactSupport
    ((Complex.continuous_conj.comp hf.continuous).smul ((σ.continuous_sρ v).comp continuous_inv))
    ((hs.comp_left (map_zero (starRingEnd ℂ))).smul_right)

private lemma back_dual {p} (hp : π.Paired σ p) (x : π) (v : σ.Smooth) :
    ⟪p (π.smoothing μ f x).val, v.val⟫_ℂ = ⟪p x, (back μ f v).val⟫_ℂ := by
  have ih := π.integrable_smul_ρ_compact μ hf.continuous hs
  rw [π.val_smoothing μ hf hs, π.op_apply ih]
  unfold back
  let T := (innerSL ℂ v.val).comp p.toContinuousLinearEquiv.toContinuousLinearMap
  rw [← inner_conj_symm]
  change conj (T _) = ((innerSL ℂ (p x)).comp σ.sVal) _
  rw [← T.integral_comp_comm (ih x), ← integral_conj, σ.map_sIntegral (back_int μ hf hs v)]
  congr 1
  funext g
  change conj ⟪v.val, p (f g • π.ρ g x)⟫_ℂ = ⟪p x, conj (f g) • σ.ρ g⁻¹ v.val⟫_ℂ
  rw [map_smul, inner_conj_symm, inner_smul_left, inner_smul_right, hp.inner_left]

private def reg (hf : Smooth f) (hs : HasCompactSupport f) : Regularizer n K where
  op π u := π.smoothing μ f (back μ f u)
  natural {π σ T} h u := by
    unfold Equivariant at h
    have e : T (back μ f u) = back μ f (T u) := by
      unfold back
      rw [π.map_sIntegral_smooth (back_int μ hf hs u)]
      simp_rw [map_smul, h]
    rw [π.smoothing_eq_sIntegral μ hf hs, σ.smoothing_eq_sIntegral μ hf hs,
      π.map_sIntegral_smooth (π.sIntegrable_smul_sρ μ hf.continuous hs _)]
    simp_rw [map_smul, h, e]
  regular {π σ p} hp M := by
    let y := (InnerProductSpace.toDual ℂ σ).symm (M.comp (σ.smoothing μ f))
    refine ⟨π.smoothing μ f (p.symm y), fun v => ?_⟩
    rw [back_dual μ hf hs hp, p.apply_symm_apply]
    exact InnerProductSpace.toDual_symm_apply

omit hf hs

include μ in
private lemma exists_aux (hu : π.Unitary) {ψ : AddCharacter K} (hw : wh ψ π ≠ ⊥) :
    ∃ f ∈ bessel ψ π π, f ≠ 0 := by
  obtain ⟨L,hL,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  obtain ⟨u,hu'⟩ : ∃ u, L u ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  have hc : Continuous (coeff L u) := L.continuous.comp (π.continuous_sρ u)
  obtain ⟨f,hf,hs,h⟩ := test μ hc (fun he => hu' (by rw [← coeff_one, he]; rfl))
  let y := (InnerProductSpace.toDual ℂ π).symm (L.comp (π.smoothing μ f))
  have hy (x) : ⟪y,x⟫_ℂ = L (π.smoothing μ f x) := InnerProductSpace.toDual_symm_apply
  refine ⟨coeff L (π.smoothing μ f y), ⟨_,hu.paired,reg μ hf hs,L,hL,L,hL,_,fun v => ?_,rfl⟩,
    fun he => ?_⟩
  · rw [back_dual μ hf hs hu.paired]
    exact hy _
  rw [← map_smoothing μ hf hs, ← hy] at h
  have hy0 : y = 0 := inner_self_eq_zero.mp (by rw [hy, ← coeff_one, he]; rfl)
  exact h (by rw [hy0, inner_zero_left])

end Smoothing

/-- There is a nonzero Bessel function if π is unitary and generic. -/
lemma exists_bessel (hu : π.Unitary) {ψ : AddCharacter K} (hw : wh ψ π ≠ ⊥) :
    ∃ f ∈ bessel ψ π π, f ≠ 0 := by
  borelize G
  exact exists_aux Measure.haar hu hw

/-- A Bessel-set inclusion implies unitary equivalence, in the irreducible
unitary generic case. -/
lemma isIso_of_bessel_subset (hu : π.Unitary) (hs : σ.Unitary) (hi : π.Irred) (hir : σ.Irred)
    {ψ : AddCharacter K} (hw : wh ψ π ≠ ⊥) (h : bessel ψ π π ⊆ bessel ψ σ σ) :
    π.IsIso σ := by
  obtain ⟨f,hf,hne⟩ := exists_bessel hu hw
  obtain ⟨_,_,_,M,_,_,_,v,_,he⟩ := h hf
  obtain ⟨_,_,_,L,_,_,_,u,_,rfl⟩ := hf
  borelize G
  exact common_aux Measure.haar hu hs hi hir L u M v he hne

end OAI.NumberTheory.Langlands.ArchGL
