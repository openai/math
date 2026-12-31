module

public import OAI.NumberTheory.Langlands.RS.ArchPadTheory.ArchPadAPI
public import OAI.NumberTheory.Langlands.ArchIndTower
public import OAI.NumberTheory.Langlands.ArchIndMap
public import OAI.RepresentationTheory.Langlands.PrincipalDense.Dense
public import OAI.NumberTheory.Langlands.LocalTateAPI
import OAI.NumberTheory.Langlands.HilbRep.IsIso.Iso
import OAI.NumberTheory.Langlands.DetTwist
import OAI.NumberTheory.Langlands.ArchRS.Independent
import OAI.NumberTheory.Langlands.HilbRep.SmoothTensor

/-! Dense principal maps under induction and gamma compatibility. -/

public section

namespace OAI.NumberTheory.Langlands

open Arch ArchRS

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {ι : Type} [Fintype ι] [LinearOrder ι] {n m : ℕ}

theorem Blocks.principal_smoothTo_parInd [HasArchTower] [HasArchMap] (s : Blocks m ι)
    {τ : ∀ i, HilbRep (MGL (s.size i) K)} {χ : Fin m → LocalChar K}
    (h : ∀ i, (principal (χ ∘ s.coord i)).SmoothTo (τ i)) :
    (principal χ).SmoothTo (s.parInd τ) := by
  obtain ⟨e, he, _⟩ := (s.towerProps K).principal_stages χ
  have he' : (principal χ).IsIso (s.lowerInd (s.leviPrincipal χ)) := ⟨e, he⟩
  exact he'.smoothTo.trans (s.lowerInd_smoothTo (HilbRep.SmoothTo.tensor h))

namespace RS

open RepresentationTheory.Langlands

variable [LocalTateAt K] (hψ : stdCharacter K ≠ 1)

include hψ

omit [IsArch K] in
theorem rawGamma_translate (χ : Fin n → LocalChar K) (η : Fin m → LocalChar K) (z : ℂ) :
    (rawGamma χ η).translate z =
      rawGamma χ (fun i => η i * LocalChar.normPow K z) := by
  simp only [rawGamma, map_prod, ← LocalTateAt.gamma_mul_normPow _ hψ, mul_assoc]

theorem archPadTheory [PrincipalDense] [HasArchTower] [HasArchMap] :
    ArchPadTheory K where
  pad {m ι} _ _ s τ z := by
    let χ (j : Fin m) :=
      let i := s.equiv.symm j
      rawData (τ i.1).rep i.2 * LocalChar.normPow K (z i.1)
    have hχ (i) : χ ∘ s.coord i =
        (fun k => rawData (τ i).rep k * LocalChar.normPow K (z i)) := by
      funext k
      dsimp only [χ, Function.comp_apply]
      rw [s.equiv_symm_coord]
    refine ⟨χ, s.principal_smoothTo_parInd ?_, ?_⟩
    · intro i
      rw [hχ]
      exact (smoothTo_rawData (τ i)).of_principal_detTwist _
    · intro n π
      simp only [ArchRS.pairGamma, rawGamma_translate hψ, ← hχ]
      simp only [rawGamma_twist]
      exact s.prod_coord (fun j => twistGamma (rawData π.rep) (χ j))

end RS
end OAI.NumberTheory.Langlands
