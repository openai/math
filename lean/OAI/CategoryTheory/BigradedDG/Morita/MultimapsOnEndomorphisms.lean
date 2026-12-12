import OAI.CategoryTheory.BigradedDG.Morita.EndomorphismClasses

/-!
Graded multimaps act on isomorphism classes of degree-zero endomorphisms.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

namespace CategoryTheory.BigradedDG.Morita.BundledCategory

def EndClass.base {S : BundledCategory} (t : S.EndClass) := (EndClass.exists_classOf t).choose

def EndClass.representative {S : BundledCategory} (t : S.EndClass) :
    DegreeZeroEnd S.underlying t.base :=
  t.exists_classOf.choose_spec.choose

lemma EndClass.representative_classOf {S : BundledCategory} (t : S.EndClass) :
    S.classOf t.representative = t :=
  t.exists_classOf.choose_spec.choose_spec

namespace GradedMultimap

variable {I : Type} {S : I → BundledCategory} {U : BundledCategory} {f : (∀ i, S i) → U}
variable (s : GradedMultimap S U f)
open Multimap

abbrev mapEnds {x} (a : ∀ i, DegreeZeroEnd (S i).underlying (x i)) :
    DegreeZeroEnd U.underlying (f x) :=
  ⟨s.map (fun i => (a i).cls), s.gr (fun _ => DegreeZeroEnd.gr _)⟩

def mapEndClass (t : ∀ i, (S i).EndClass) : U.EndClass :=
  U.classOf (s.mapEnds (fun i => (t i).representative))

lemma mapEnds_eq {x y : ∀ i, S i} {a : ∀ i, DegreeZeroEnd (S i).underlying (x i)}
    {b : ∀ i, DegreeZeroEnd (S i).underlying (y i)}
    (h : ∀ i, (S i).classOf (a i) = (S i).classOf (b i)) :
    U.classOf (s.mapEnds a) = U.classOf (s.mapEnds b) := by
  choose c hc using fun i => classOf_eq_iff.mp (h i)
  refine classOf_eq_iff.mpr ⟨s.iso c, ?_⟩
  change s.map _ ⋄ s.map _ = s.map _ ⋄ s.map _
  rw [← s.map_mul _ _ (commonActive_zero (fun _ => CohomologyIso.degree _)
        (fun _ => DegreeZeroEnd.gr _)),
      ← s.map_mul _ _ (commonActive_zero (fun _ => DegreeZeroEnd.gr _) (fun _ => CohomologyIso.degree _))]
  exact congrArg _ (funext hc)

lemma mapEndClass_classOf {x : ∀ i, S i} (a : ∀ i, DegreeZeroEnd (S i).underlying (x i)) :
    s.mapEndClass (fun i => (S i).classOf (a i)) = U.classOf (s.mapEnds a) :=
  s.mapEnds_eq fun _ => EndClass.representative_classOf _

lemma mapEndClass_idClass (x) :
    s.mapEndClass (fun i => (S i).idClass (x i)) = U.idClass (f x) :=
  (s.mapEndClass_classOf (fun _ => 1)).trans (classOf_congr (s.map_one _))

end GradedMultimap
end CategoryTheory.BigradedDG.Morita.BundledCategory

end

end OAI
