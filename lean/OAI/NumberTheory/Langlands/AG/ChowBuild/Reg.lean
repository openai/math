module

public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
public import OAI.NumberTheory.Langlands.AG.RegSmoothAPI.RegSmooth
public import OAI.NumberTheory.Langlands.AG.SpreadAPI

import OAI.NumberTheory.Langlands.AG.InvSystem.RegSpread
import OAI.NumberTheory.Langlands.AG.InvSystem.Flat
import OAI.NumberTheory.Langlands.AG.FrobeniusGeometry
import OAI.NumberTheory.Langlands.AG.PerfectionStage
import OAI.NumberTheory.Langlands.AG.MorphismsBaseChange
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Regular-coherent charts on smooth models
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


namespace ChowBuild

open Space

lemma regSmoothAPI (k : Type) [Field k] [AffineSpreadLaw]
    [TargetLocal (k := k) Affine] : RegSmoothAPI k := by
  constructor
  intro p _ _ _ X _ d h A f hf
  obtain ⟨_,Y,_,hy,_,m,hm⟩ := h
  have := hm.isIso
  have hw := hf.comp (BaseStable.of_iso Smooth (inv m))
  have hs (n) : Smooth (toPt (Y.rootStage p n)) := by
    induction n with
    | zero => exact hy
    | succ n ih => exact ih.baseChange (rootTwist p)
  have t := perfection.isAffineLimit p Y
  refine t.regCoh_smooth hs (fun i => t.toIsLimit.flat i t.transition ?_) hw
  intro j hij
  change Flat (Y.rootMap p hij)
  induction hij with
  | refl => rw [rootMap_refl]; exact BaseStable.of_iso Flat _
  | @step n h ih =>
    rw [rootMap_step _ _ h]
    exact (flat_rootProjHom p (hs n)).comp ih

end ChowBuild
end OAI.NumberTheory.Langlands.AG
