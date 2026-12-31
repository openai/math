module

public import OAI.NumberTheory.Langlands.ArchGL.Decay.DecayAPI
public import OAI.NumberTheory.Langlands.ArchGL.BlockAPI
public import OAI.NumberTheory.Langlands.Arch.SharpWh.Sharp
public import OAI.NumberTheory.Langlands.ArchIndTower
import OAI.NumberTheory.Langlands.ArchGL.Presentation
import OAI.NumberTheory.Langlands.ArchGL.Block
import OAI.NumberTheory.Langlands.Arch.Iso
import OAI.NumberTheory.Langlands.HilbRep.TensorOps
import OAI.NumberTheory.Langlands.OpsBasic

/-!
# Whittaker decay using shifted-block bounds
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

open HilbRep Arch

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}

class LowerTwist : Prop where
  twist {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
      (s : Blocks n ι) (τ : HilbRep (∀ i, MGL (s.size i) K)) (χ : LocalChar K) :
    ((s.lowerInd τ).detTwist χ).IsIso (s.lowerInd (τ.twist (s.leviChar fun _ => χ)))

lemma parInd_detTwist [LowerTwist] [HasArchInd]
    {ι : Type} [Fintype ι] [LinearOrder ι]
    (s : Blocks n ι) (σ : ∀ i, HilbRep (MGL (s.size i) K)) (χ : LocalChar K) :
    ((s.parInd σ).detTwist χ).IsIso (s.parInd fun i => (σ i).detTwist χ) := by
  refine (LowerTwist.twist s _ χ).trans (IndSpec.ind_isIso (isIso_tensor_twist σ _ _ ?_).symm)
  intro g
  simp [Blocks.leviChar_apply]
  rfl

variable [BlockL2] [SharpWh]

private lemma spread (x : Presentation K n) (t : x.idx → ℂ)
    {b : ℝ} (hb : 0 ≤ b) (ht : ∀ i, |(t i).re| ≤ b) :
    WhDecay b (x.parts.parInd fun i => (x.blocks i).detTwist (LocalChar.normPow K (t i))) := by
  borelize K
  refine SharpWh.parInd x.parts x.blocks (fun i => block_unitary _ (x.degree i) (x.unitary i))
    (fun i => ?_) _ _ hb ht (fun i g => LocalChar.norm_normPow (t i) (MGL.det g))
  obtain ⟨L,hL⟩ := BlockL2.shell (x.b i) (x.degree i) (x.unitary i)
  exact ⟨L,fun v a ha => hL a ha v⟩

theorem decay [LowerTwist] [HasArchTower] : Decay where
  tempered {K _ _ _ n π} h := by
    obtain ⟨x,hx⟩ := presentation h
    refine (spread x 0 (b := 0) le_rfl (by simp)).iso
      (((x.parts.towerProps K).parInd_iso _ x.blocks (fun i => ?_)).trans hx.symm)
    refine ⟨LinearIsometryEquiv.refl ℂ (x.blocks i), fun g v => ?_⟩
    rw [detTwist_ρ]
    simp
  shifted {K _ _ _ n ι _ _} s π t h _ hb ht := by
    choose x hx using fun i => presentation (h i)
    let σ := fun i j => ((x i).blocks j).detTwist (LocalChar.normPow K (t i))
    refine (spread (join s x) (fun j => t j.1) hb (fun j => ht j.1)).iso ?_
    have e (i) : ((π i).detTwist (LocalChar.normPow K (t i))).IsIso
        ((x i).parts.parInd (σ i)) :=
      ((hx i).twist _).trans
        (parInd_detTwist (x i).parts (x i).blocks (LocalChar.normPow K (t i)))
    exact (((s.towerProps K).parInd_iso _ _ e).trans
      ((s.towerProps K).parInd_stages (fun i => (x i).parts) σ)).symm

end OAI.NumberTheory.Langlands.ArchGL
