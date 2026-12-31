module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.Section

import OAI.NumberTheory.Langlands.AG.QC.FrameFlat
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.PushAffine

/-!
# A section of a smooth map has a universal resolvent by perfectness
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}


variable [GPushAPI k]

open WK

lemma TestsAt.of_gclass [FTSep T] [FTSep Y] {i : T ⟶ Y} {s} (hi : Holds i s)
    (x : WK s) (h : gclass x = G.cl s ((QC.push i).obj (QC.unit T))) :
    TestsAt i x := by
  apply hi.bijective.injective
  rw [hi.push_capDev]
  exact h.trans (G.push_affine hi.proper hi.immersion.affine hi.maps (unit_coh T)).symm

theorem resolverAPI (k : Type) [Field k] [GPushAPI k] [CapResolveAPI k] [GBasic k] :
    ResolverAPI k := by
  constructor
  intro X Y _ _ f i hf e
  have him : ClosedImm i := ClosedImm.of_comp (by rw [e]; exact .of_isIso _) (separated f)
  have hi : Holds i _ := ⟨him,rfl,him.finiteMap.proper⟩
  have hc := (unit_coh X).push hi.proper hi.maps
  have hflat := QC.FrameFlat.graph him.affine e
  obtain ⟨P,hp,h⟩ := CapResolveAPI.resolves hc (hflat.matPerfect hf hc.finite).res
  refine ⟨_,hi,WK.of P hp,?_⟩
  intro T U _ _ u v g sq j t _
  refine TestsAt.of_gclass (hi.base t) _ ?_
  rw [WK.pull_of, CapResolveAPI.resolves_gclass _
    (hc.pull v .rfl) (CapResolveAPI.resolves_pull hf.flat h hflat sq)]
  let := him.affine.hasPush
  let := (him.base t).affine.hasPush
  have := him.affine.isIso_pullPushMap t (QC.unit X)
  exact G.cl_iso _ (@asIso _ _ _ _ _ this)

end ChowBuild
end OAI.NumberTheory.Langlands.AG
