module

public import OAI.NumberTheory.Langlands.HilbRep.IsIso.Iso
public import OAI.NumberTheory.Langlands.Blocks.ParInd
public import OAI.NumberTheory.Langlands.ArchIndDual
public import OAI.NumberTheory.Langlands.Arch.PrincipalWh.Principal
public import OAI.NumberTheory.Langlands.HilbRep.Paired
import OAI.NumberTheory.Langlands.HeckeUnitary
import OAI.NumberTheory.Langlands.MaxK

/-!
# Whittaker-surviving arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

open Langlands

open Langlands.Arch
open scoped InnerProductSpace ComplexConjugate

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
  {π σ : HilbRep (MGL n K)}

def Equivariant (T : π.Smooth →L[ℂ] σ.Smooth) : Prop :=
  ∀ g u, T (π.sρ g u) = σ.sρ g (T u)

/-- Existence of a smooth intertwiner surviving Whittaker pullback. -/
def Arrow (ψ : AddCharacter K) (π σ : HilbRep (MGL n K)) : Prop :=
  ∃ T : π.Smooth →L[ℂ] σ.Smooth, Equivariant T ∧ WhExact ψ T

namespace Arrow

variable {ψ : AddCharacter K}

lemma of_smoothTo (h : π.SmoothTo σ) : Arrow ψ π σ := by
  obtain ⟨T,h2,h1⟩ := h
  exact ⟨T,h1,whExact_of_dense h2⟩

lemma refl (π : HilbRep (MGL n K)) : Arrow ψ π π :=
  of_smoothTo (HilbRep.SmoothTo.refl π)

lemma trans {τ : HilbRep (MGL n K)} (h : Arrow ψ π σ) (h' : Arrow ψ σ τ) :
    Arrow ψ π τ := by
  obtain ⟨T,hT,wT⟩ := h
  obtain ⟨S,hS,wS⟩ := h'
  refine ⟨S.comp T, fun g u => ?_, fun L hL hne => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hT, hS]; rfl
  · exact wT _ (comp_mem_wh hL hS) (wS L hL hne)

lemma of_iso (h : π.IsIso σ) : Arrow ψ π σ := of_smoothTo h.smoothTo

lemma ne_bot (h : Arrow ψ π σ) (hw : wh ψ σ ≠ ⊥) : wh ψ π ≠ ⊥ := by
  obtain ⟨T,hT,wT⟩ := h
  obtain ⟨L,hL,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  intro hz
  have hm := comp_mem_wh hL hT
  rw [hz, Submodule.mem_bot] at hm
  exact wT _ hL hne hm

end Arrow

lemma pull_wh {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (hp : WhUnique π) (hs : wh ψ σ ≠ ⊥)
    {T : π.Smooth →L[ℂ] σ.Smooth} (hT : Equivariant T) (wT : WhExact ψ T)
    {L} (hL : L ∈ wh ψ π) : ∃ M ∈ wh ψ σ, L = M.comp T := by
  obtain ⟨M,hM,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  obtain ⟨c,rfl⟩ := hp ψ hψ _ (comp_mem_wh hM hT) (wT M hM hne) L hL
  exact ⟨c • M, (wh _ _).smul_mem _ hM, rfl⟩

section Hd
omit [LocalFld K] [IsArch K]

/-- Hermitian dual quasicharacter. -/
def hd (χ : LocalChar K) : LocalChar K where
  toFun x := (Units.map (starRingEnd ℂ).toMonoidHom (χ x))⁻¹
  map_one' := by simp
  map_mul' := by intros; simp [mul_comm]
  continuous_toFun := by
    refine Continuous.inv (Units.isEmbedding_val₀.continuous_iff.mpr ?_)
    exact Complex.continuous_conj.comp (Units.continuous_val.comp χ.continuous)

lemma coe_hd (χ : LocalChar K) (x : Kˣ) : (hd χ x : ℂ) = (conj (χ x : ℂ))⁻¹ :=
  Units.val_inv_eq_inv_val _

@[simp] lemma hd_hd (χ : LocalChar K) : hd (hd χ) = χ :=
  ContinuousMonoidHom.ext fun x => Units.ext (by simp [coe_hd])

lemma hd_eq {χ : LocalChar K} (h : χ.IsUnitary) : hd χ = χ :=
  ContinuousMonoidHom.ext fun x => Units.ext (by rw [coe_hd, ← Complex.inv_eq_conj (h x), inv_inv])

end Hd

lemma paired_principal [HasArchDual] (χ : Fin n → LocalChar K) :
    ∃ p, (principal χ).Paired (principal (hd ∘ χ)) p := by
  let s := Blocks.ones n
  let e : s.leviLine χ ≃ₗᵢ[ℂ] s.leviLine (hd ∘ χ) := .refl ℂ ℂ
  have he : (s.leviLine χ).Paired (s.leviLine (hd ∘ χ)) e := by
    intro m x y
    rw [s.leviLine_ρ, s.leviLine_ρ]
    have hm : (s.leviChar (hd ∘ χ) m : ℂ) = (conj (s.leviChar χ m : ℂ))⁻¹ := by
      simp [Blocks.leviChar_apply, coe_hd]
    rw [hm]
    simp [e]
    field_simp
  obtain ⟨p,hp,-⟩ := s.lowerDual K e he (by
    let ι : (∀ i, MGL.maxK (s.size i) K) →ₜ* (∀ i, MGL (s.size i) K) :=
      { toFun := fun m i => m i
        map_one' := rfl
        map_mul' := by intros; rfl
        continuous_toFun := by fun_prop }
    intro m hm v
    rw [s.leviLine_ρ, norm_mul]
    have h : ‖(s.leviChar χ m : ℂ)‖ = 1 :=
      isUnitary_of_compact ((s.leviChar χ).comp ι) (fun i => ⟨m i, hm i⟩)
    rw [h, one_mul])
  exact ⟨_, hp⟩

/-- Upstream results on smooth intertwiners used below. -/
class ArrowTools : Prop where
  dense {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
      (π : HilbRep (MGL n K)) : DenseRange π.sVal
  transpose {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
      {π π' σ σ' : HilbRep (MGL n K)} {p q}
      (hp : π.Paired π' p) (hq : σ.Paired σ' q)
      {T : π.Smooth →L[ℂ] σ.Smooth} (hT : Equivariant T) :
    ∃ S : σ'.Smooth →L[ℂ] π'.Smooth, Equivariant S ∧ ∀ u v,
      ⟪q (T u).val, v.val⟫_ℂ = ⟪p u.val, (S v).val⟫_ℂ
  parInd {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {ψ : AddCharacter K} (hψ : ψ ≠ 1)
      {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
      (π : ∀ i, HilbRep (MGL (s.size i) K))
      (χ : Fin n → LocalChar K)
      (h : ∀ i, Arrow ψ (π i) (principal (χ ∘ s.coord i))) :
    Arrow ψ (s.parInd π) (principal χ)

/--
Auxiliary regularization data: natural wrt smooth intertwiners, and turns a
distribution vector (a functional for the Hermitian dual) into a smooth vector.
Built from a smoothing kernel.
-/
structure Regularizer (n : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    where
  op (π : HilbRep (MGL n K)) : π.Smooth → π.Smooth
  natural {π σ : HilbRep (MGL n K)} {T : π.Smooth →L[ℂ] σ.Smooth} (hT : Equivariant T) (u) :
    T (op π u) = op σ (T u)
  regular {π σ : HilbRep (MGL n K)} {p} (hp : π.Paired σ p)
    (M : σ.Smooth →L[ℂ] ℂ) :
    ∃ u : π.Smooth, ∀ v : σ.Smooth, ⟪p u.val, v.val⟫_ℂ = M (op σ v)

/-- The Whittaker functions built from a Whittaker functional for the dual. -/
def bessel (ψ : AddCharacter K) (π π' : HilbRep (MGL n K)) :
    Set (MGL n K → ℂ) :=
  {f | ∃ p, π.Paired π' p ∧ ∃ (R : Regularizer n K),
    ∃ L ∈ wh ψ π, ∃ M ∈ wh ψ π', ∃ u,
      (∀ v, ⟪p u.val, v.val⟫_ℂ = M (R.op π' v)) ∧ f = coeff L u}

variable [ArrowTools] {ψ : AddCharacter K} {π' σ' : HilbRep (MGL n K)}

lemma Arrow.bessel (h : Arrow ψ π σ) (hψ : ψ ≠ 1)
    (hu : WhUnique π) (hw : wh ψ σ ≠ ⊥) {q} (hq : σ.Paired σ' q) :
    bessel ψ π π' ⊆ bessel ψ σ σ' := by
  obtain ⟨T,hT,wT⟩ := h
  rintro _ ⟨p,hp,R,L,hL,M,hM,u,hr,rfl⟩
  obtain ⟨L',hL',rfl⟩ := pull_wh hψ hu hw hT wT hL
  obtain ⟨S,hS,hs⟩ := ArrowTools.transpose hp hq hT
  refine ⟨_,hq,R,L',hL',_,comp_mem_wh hM hS,T u,fun v => ?_,coeff_comp L' hT u⟩
  rw [hs, hr, ContinuousLinearMap.comp_apply, R.natural hS]

lemma Arrow.bessel_dual (h : Arrow ψ π' σ') (hψ : ψ ≠ 1)
    (hu : WhUnique π') (hw : wh ψ σ' ≠ ⊥) {q} (hq : σ.Paired σ' q) :
    ArchGL.bessel ψ π π' ⊆ ArchGL.bessel ψ σ σ' := by
  obtain ⟨T,hT,wT⟩ := h
  rintro _ ⟨p,hp,R,L,hL,M,hM,u,hr,rfl⟩
  obtain ⟨M',hM',rfl⟩ := pull_wh hψ hu hw hT wT hM
  obtain ⟨S,hS,hs⟩ := ArrowTools.transpose hp.symm hq.symm hT
  obtain ⟨v,hv⟩ := R.regular hq M'
  refine ⟨_,hq,R,_,comp_mem_wh hL hS,M',hM',v,hv,?_⟩
  rw [coeff_comp _ hS]
  refine congrArg (coeff L) (HilbRep.Smooth.ext (p.injective (ext_inner_right ℂ fun x => ?_)))
  refine (ArrowTools.dense π').induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_
  change ⟪p u.val, w.val⟫_ℂ = ⟪p (S v).val, w.val⟫_ℂ
  rw [hr, ContinuousLinearMap.comp_apply, R.natural hT, ← hv]
  have e := congrArg conj (hs w v)
  rw [inner_conj_symm, inner_conj_symm, ← q.inner_map_map, q.apply_symm_apply,
    ← p.inner_map_map, p.apply_symm_apply] at e
  exact e

omit [ArrowTools] in
lemma bessel_subset (ψ : AddCharacter K) (π π' : HilbRep (MGL n K)) :
    bessel ψ π π' ⊆ Whittaker ψ π := by
  rintro _ ⟨_,_,_,_,hl,_,_,_,_,rfl⟩
  exact coeff_mem hl _

end OAI.NumberTheory.Langlands.ArchGL
