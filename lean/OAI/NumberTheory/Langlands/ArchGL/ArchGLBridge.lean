module

public import OAI.NumberTheory.Langlands.ArchGL.Expansion
public import OAI.NumberTheory.Langlands.ArchGL.GenericAPI
public import OAI.NumberTheory.Langlands.ArchGL.Zigzag
public import OAI.NumberTheory.Langlands.Arch.ExactParInd.Exact
import OAI.NumberTheory.Langlands.BesselCommon
import OAI.NumberTheory.Langlands.ArchIndMap
import OAI.NumberTheory.Langlands.HilbRep.SmoothTensor
import OAI.NumberTheory.Langlands.HilbRep.SmoothTranspose
import OAI.NumberTheory.Langlands.AddCharacter.Scale
import OAI.NumberTheory.Langlands.LocalFieldReal
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Recognition bridge
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

open Arch

private lemma rangeDensity : RangeDensity where
  dense := by
    intro K _ _ _ n π σ T h hi hne
    let S := LinearMap.range T.toLinearMap
    have hs g v (hv : v ∈ S) : σ.sρ g v ∈ S := by
      obtain ⟨u,rfl⟩ := hv
      exact ⟨_, h g u⟩
    refine σ.dense_smooth hs (hi.dense (S := S.map σ.sVal.toLinearMap) ?_ ?_)
    · rintro g v ⟨w,hw,rfl⟩
      exact ⟨_, hs g w hw, rfl⟩
    · intro hb
      exact hne (ContinuousLinearMap.ext fun u =>
        HilbRep.Smooth.ext (Submodule.mem_bot ℂ |>.mp (hb.le ⟨_,⟨u,rfl⟩,rfl⟩)))

open scoped ComplexConjugate

private lemma arrowTools [HasArchTower] [ExactParInd] : ArrowTools where
  dense := HilbRep.denseRange_sVal
  transpose := by
    intro K _ _ _ n π π' σ σ' p q hp hq T h
    obtain ⟨S,hS,he⟩ := HilbRep.exists_smooth_transpose hp.symm hq.symm T h
    refine ⟨S,hS,fun u v => ?_⟩
    have e := congrArg conj (he v u)
    rw [inner_conj_symm, inner_conj_symm,
      ← p.inner_map_map, p.apply_symm_apply, ← q.inner_map_map, q.apply_symm_apply] at e
    exact e.symm
  parInd := by
    intro K _ _ _ n ψ hψ ι _ _ s π χ h
    let χ' i := χ ∘ s.coord i
    let σ i := principal (χ' i)
    choose T hT w using h
    obtain ⟨B,hB,b⟩ := HilbRep.exists_smoothTensorMap_intertwiner π σ T hT
    obtain ⟨A,hA,a⟩ := (s.lowerSpec K).exists_map B hB
    have he := ExactParInd.exact_map s π χ' hψ T B A (by
      intro x v hv
      rw [show v = HilbRep.smoothTensorPure π x by exact HilbRep.Smooth.ext hv, b]
      rfl) hA a w
    obtain ⟨e,he',-⟩ := (s.towerProps K).principal_stages χ
    have hi : (principal χ).IsIso (s.parInd σ) := ⟨e,he'⟩
    exact Arrow.trans ⟨A,hA,he⟩ (Arrow.of_iso hi.symm)

private lemma char (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    ∃ ψ : AddCharacter K, ψ ≠ 1 := by
  let := archAlgebra K
  obtain ⟨L,-,he⟩ := exists_dual_vector' ℝ (1 : K)
  refine ⟨AddCharacter.mk (fun x => Circle.exp (L x)) (by intros; simp) (by fun_prop), fun h => ?_⟩
  have h' := congrArg (· (Real.pi • (1:K))) h
  exact Circle.exp_pi_ne_one (by simpa [he] using h')

/-- Two consequences of existence of Whittaker-surviving arrows, used
in reconstruction. -/
public class Bridge : Prop where
  presentation {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {π : HilbRep (MGL n K)} {A} (h : Of π A) :
    Generic π ∧ ∃ x, contents x = expanded K A ∧ (principal x).SmoothTo π
  compare {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {π σ : HilbRep (MGL n K)} {A} (h : Of π A)
      (hu : σ.Unitary) (hi : σ.Irred) (hg : Generic σ)
      (y : Fin n → LocalChar K) (hy : (principal y).SmoothTo σ)
      (hz : ∀ x, contents x = expanded K A → LocalChar.Zigzag x y) :
    π.IsIso σ

public theorem bridge [HasArchTower] [HasArchDual] [HasArchCell] [PrincipalWh] [ExactParInd]
    [Operations] [Irreducibility] : Bridge := by
  have := arrowTools
  have := rangeDensity
  constructor
  · intro K _ _ _ n π A h
    obtain ⟨ψ,hψ⟩ := char K
    obtain ⟨x,hx,hd,hw,-⟩ := h.expansion hψ (AddCharacter.scale_surjective hψ)
    exact ⟨⟨_,hψ,hw⟩,x,hx,hd⟩
  · intro K _ _ _ n π σ A h hu hi hg y hy hz
    obtain ⟨ψ,hψ,w⟩ := hg
    have hs := AddCharacter.scale_surjective hψ
    obtain ⟨x,hx,-,hw,hb⟩ := h.expansion hψ hs
    refine isIso_of_bessel_subset h.unitary hu h.irred hi hw (hb.trans ?_)
    refine (zigzag hψ hs (hz x hx)).subset.trans ?_
    exact (Arrow.of_smoothTo hy).bessel hψ (PrincipalWh.unique y) w hu.paired

public theorem genericity [Bridge] : Genericity where
  generic h := (Bridge.presentation h).1

end OAI.NumberTheory.Langlands.ArchGL
