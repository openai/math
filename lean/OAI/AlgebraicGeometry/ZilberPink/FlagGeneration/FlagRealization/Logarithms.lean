module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.DetectorCriterion
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TensorProjectors
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs

/-!
# Maps preserving the rational logarithm
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

open Function

structure LogPanel (H : Hall) (I : Type) [DecidableEq I] [Fintype I] where
  V : Panel 2 H I
  N : Matrix I I ℚ
  nil : IsNilpotent N

namespace LogPanel

variable {H : Hall} {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

def plain (V : Panel 2 H I) : LogPanel H I := ⟨V,0,.zero⟩

instance : Nonempty (LogPanel H I) := ⟨.plain (.powers _ _ _ 0)⟩

variable (U : LogPanel H I) (Y : LogPanel H J)

abbrev panelFlag (s : H.Mark) := U.V.drape s

abbrev weight (s : H.Mark) : ModuleFlag ℂ I := fun p => (U.V.fiber s).W (-p)

def shot (j : EmbeddingReturn H) : PointComparison I := {j.shot U.V with N := U.N, nil := U.nil}

variable (b : Matrix J I ℚ) (R : Matrix J I H.A)

/-- Panel morphism respecting logarithm. -/
structure LogPanelMap : Prop where
  panel : ∃ f : U.V.Map Y.V, f.β = b ∧ f.dR = R
  log : b * U.N = Y.N * b

variable {U Y b R}

lemma LogPanelMap.agree (d : U.LogPanelMap Y b R) (j : EmbeddingReturn H) :
    (U.shot j).Agree (Y.shot j) b (R.map (H.eval j.y)) := by
  obtain ⟨f,rfl,rfl⟩ := d.panel
  exact ⟨f.comm _,f.ar _ _ _,f.morph _,d.log⟩

lemma LogPanelMap.action (d : U.LogPanelMap Y b R) :
    ∃ B : Matrix J I ℂ, ∀ s, (Y.V.P s).val * R.map (H.eval s) = B * (U.V.P s).val := by
  obtain ⟨f,rfl,rfl⟩ := d.panel
  exact ⟨_,f.comm⟩

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Clarity.holds

lemma LogPanelMap.epi (d : U.LogPanelMap Y b R) (h : Surjective b.mulVec) (s : H.Mark) :
    ModuleFlag.map (R.map (H.eval s)) (U.panelFlag s) = Y.panelFlag s ∧
    ModuleFlag.map (b.map (algebraMap ℚ ℂ)) (U.weight s) = Y.weight s := by
  obtain ⟨f,rfl,rfl⟩ := d.panel
  refine ⟨funext (f.strict_epi h s), funext fun p => ?_⟩
  exact (f.morph s).triple.strictW_surj (U.V.fiber s).opposed (Y.V.fiber s).opposed
    ((surjective_mulVec_map_iff ..).mpr h) (-p)

lemma LogPanelMap.mono (d : U.LogPanelMap Y b R) (h : Injective b.mulVec) (s : H.Mark) :
    ModuleFlag.comap (R.map (H.eval s)) (Y.panelFlag s) = U.panelFlag s ∧
    ModuleFlag.comap (b.map (algebraMap ℚ ℂ)) (Y.weight s) = U.weight s := by
  obtain ⟨f,rfl,rfl⟩ := d.panel
  constructor
  · funext p
    unfold ModuleFlag.comap panelFlag
    have inj : Injective (f.dR.map (H.eval s)).mulVecLin := (f.dR_inj _).mp h
    apply Submodule.map_injective_of_injective inj
    rw [Submodule.map_comap_eq,f.strict]
  · exact funext fun p =>
      (f.morph s).triple.strictW_inj (U.V.fiber s).opposed (Y.V.fiber s).opposed
        ((injective_mulVec_map_iff ..).mpr h) (-p)

end LogPanel
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
