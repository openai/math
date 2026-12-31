module

public import OAI.ArithmeticGeometry.Langlands.SemistableExtension
public import OAI.NumberTheory.Langlands.Duality.LocalP
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.LocalFieldFinite
import OAI.NumberTheory.Langlands.IndexTower
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-! Transport of the semistable extension criterion. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality.LocalP

open ArithmeticGeometry.Langlands GroupTheory.Langlands

open Function

variable {p : ℕ} [Fact p.Prime]

private theorem realize (U : OpenSubgroup (Gp p)) :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : LocalFld K) (_ : IsUltrametricDist K)
      (α : ClosureHom ℚ_[p] K), Isometry α.base ∧ (resChar K).val = p ∧ α.range = U := by
  obtain ⟨K, _, α, h, he⟩ := ClosureHom.exists_range U
  let := α.base.toAlgebra
  have : Module.Finite ℚ_[p] K := h
  let := spectralNorm.nontriviallyNormedField ℚ_[p] K
  let := spectralNorm.normedAlgebra ℚ_[p] K
  have := LocalFld.of_finiteDimensional ℚ_[p] K
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  exact ⟨K, inferInstance, inferInstance, inferInstance, α, isometry_algebraMap ℚ_[p] K,
    by rw [resChar_extension ℚ_[p] K, resChar_padic], he⟩

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable (i : G →* Gp p)

private theorem get_map [CompactSpace G] (ci : Continuous i) (hi : Injective i)
    (j : H →* Gp p) (cj : Continuous j) (e : j.range = i.range) :
    ∃ r : H →* G, Continuous r ∧ Surjective r ∧ i.comp r = j := by
  have h y : ∃ x, i x = j y := e.le ⟨y, rfl⟩
  choose r hr using h
  refine ⟨⟨⟨r, hi (by simp [hr])⟩, fun _ _ => hi (by simp [hr])⟩, ?_, ?_, MonoidHom.ext hr⟩
  · rw [(ci.isClosedEmbedding hi).isEmbedding.isInducing.continuous_iff]
    exact cj.congr (fun y => (hr y).symm)
  · intro x
    obtain ⟨y, hy⟩ := e.ge ⟨x, rfl⟩
    exact ⟨y, hi ((hr y).trans hy)⟩

variable [PeriodRings] {X : FRep ℚ_[p] G}

private theorem pot_comp (h : X.PotStAdmissible i) (r : H →* G) (cr : Continuous r) :
    (X.comp r).PotStAdmissible (i.comp r) := by
  obtain ⟨S, o, hS⟩ := h
  refine ⟨S.comap r, o.preimage cr, ?_⟩
  rw [FRep.StAdmissible, FRep.Admissible] at hS ⊢
  apply top_unique
  exact hS.ge.trans (Submodule.span_mono (fun x hx y => hx ⟨r y, y.prop⟩))

private theorem descend (r : H →* G) (cr : Continuous r) (hr : Surjective r)
    (h : (X.comp r).trivialized (BdR.rep (i.comp r)) 1 ≤
      (X.comp r).trivialized (BSt.rep (i.comp r)) 1) :
    X.trivialized (BdR.rep i) 1 ≤ X.trivialized (BSt.rep i) 1 := by
  rintro c ⟨z, ⟨w, hw⟩, rfl⟩
  have hz := h (show (X.comp r).mkH1 (X.resZ1 r cr z) ∈ _ from ⟨_, ⟨w, fun g => hw (r g)⟩, rfl⟩)
  rw [FRep.mkH1_mem_trivialized _ _ (fun g => smul_one (i (r g)))] at hz
  obtain ⟨v, hv⟩ := hz
  exact ⟨z, ⟨v, fun g => by obtain ⟨y, rfl⟩ := hr g; exact hv y⟩, rfl⟩

public theorem semistable [PeriodRingFacts] [GC.LocalPT] [Inputs] : SemistableExtension where
  trivialized_le i ci hi oi X hX hst := by
    obtain ⟨K, _, _, _, α, ha, hk, e⟩ := realize ⟨i.range, oi⟩
    obtain ⟨r, cr, hr, er⟩ := get_map i ci hi _ α.galMap.continuous e
    apply descend i r cr hr
    have h := pot_comp i hst r cr
    rw [er] at h ⊢
    exact (good_st α ha hk (hX.comp _ cr) h).2

end OAI.NumberTheory.Langlands.Duality.LocalP
