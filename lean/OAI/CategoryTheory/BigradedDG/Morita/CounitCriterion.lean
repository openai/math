import OAI.CategoryTheory.BigradedDG.Morita.CorepresentablePairing
import OAI.CategoryTheory.BigradedDG.Morita.DerivedEvaluation
import OAI.CategoryTheory.BigradedDG.Morita.ThickGeneration

/-!
A derived mapping space test for bijectivity of the counit on cohomology.
-/

/-! Invertibility of counit for generating fully faithful arrows, via detection extended to
`DerivedMap`. -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open Function

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}

namespace BundledCategory

lemma BuiltFrom.testDM {S : BundledCategory} {P : S → Prop} {x : S}
    {M N : Morita.Bimodule A S.underlying} (e : S.BuiltFrom P x) (g : DerivedMap M N) (i)
    (q : ∀ z, P z → Bijective (g.cohomMap (i := i) (j := z))) :
    Bijective (g.cohomMap (i := i) (j := x)) := by
  have h (z) :
      Bijective (g.projectiveLift.mapCohomology (i := i) (j := z)) ↔ Bijective (g.cohomMap (i := i) (j := z)) := by
    rw [funext (g.projectiveLift_cohomMap (i := i) (j := z))]
    exact Bijective.of_comp_iff _ (M.resolutionMaps.bij M.resolution_quasi i z)
  exact (h x).mp (e.test _ _ (fun z p => (h z).mpr (q z p)))

end BundledCategory

lemma RightAdjoint.counit_bij {f : I → J} {F : QuasiFunctor A B f} (r : RightAdjoint F)
    (ff : F.FullyFaithful) (gen : B.bundled.Generates f) (j k) :
    Bijective (r.counit.cohomMap (i := j) (j := k)) := by
  apply (gen.builtFrom k).testDM r.counit j
  rintro _ ⟨i, rfl⟩
  exact (Bijective.of_comp_iff _ ((ff.corep i).barPairing_bij r.bimodule j)).mp
    (r.counit_bijective i j)

end

end OAI.CategoryTheory.BigradedDG.Morita
