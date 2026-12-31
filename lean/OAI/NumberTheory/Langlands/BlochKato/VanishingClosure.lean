module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.BlochKato.SplittingAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.HodgeBounds
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ReelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProducerClosure
import OAI.NumberTheory.Langlands.BlochKato.Theater.ShowingClosure
import OAI.NumberTheory.Langlands.BlochKato.SW.Closure
import OAI.NumberTheory.Langlands.GeoProof
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.BlochKato.Mixed.NV

/-!
Final closure, via SW.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open GlobalLanglandsGroup

open scoped Period.Canonical

open scoped LocalWD.Canonical

public theorem nonnegativeVanishing : NonnegativeVanishing := by
  have := spine
  have := _root_.OAI.NumberTheory.Langlands.WeightMonodromy.spine
  have := _root_.OAI.NumberTheory.Langlands.WeightMonodromy.hodgeMoreAPI
  have := _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.backbone
  have := _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.reciprocitySpine
  obtain ⟨_,_,T,_⟩ := Closure.existsTower
  obtain ⟨S,hS,_⟩ := T.exists_play
  obtain ⟨O⟩ := (inferInstance : Nonempty (Origins T.K))
  refine Mixed.nv ?_ T.sw_producer (Theater.showing T O S hS) SW.noProjection
  intro _ _ _ _ _ _ _ _ _ h e
  exact h.galRes e

end OAI.NumberTheory.Langlands.BlochKato
