import OAI.Geometry.ExoticSphere.Annulus.IrreducibleModels

/-!
The annular representation extends to the perfect hull and identifies its simple generators.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace AnnularWords
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

variable {S T : Morita.BundledCategory} {h : PhaseMode}

section

variable {ι : Type*} {w : ι → Word h} {obj : ι → S}

def Representation.push (r : Representation w obj) (F : S ⥤ₕ T) (ff : F.underlying.FullyFaithful) :
    Representation w (fun i => F.obj (obj i)) :=
  r.pull _ (fun _ _ => F.underlying.mapCohomology.inv (ff ..))
    (fun _ _ => F.underlying.mapCohomology.inv_bijective (ff ..))
    (fun _ _ _ _ _ => (ff ..).injective
      (by rw [Morita.CohomologyMap.apply_inv,F.underlying.mapCohomology_mul,Morita.CohomologyMap.apply_inv,Morita.CohomologyMap.apply_inv]))
    (fun _ => (ff ..).injective (by rw [Morita.CohomologyMap.apply_inv, F.underlying.mapCohomology_one]))

lemma Representation.push_map (r : Representation w obj) (F : S ⥤ₕ T)
    (ff : F.underlying.FullyFaithful)
    {i j} (u : S.cohomology (obj i) (obj j)) :
    (r.push F ff).map (i := i) (j := j) (F.mapCohomology u) = r.map u := by
  change r.map (i := i) (j := j) (F.underlying.mapCohomology.inv (ff ..)
      (F.underlying.mapCohomology u)) = _
  rw [Morita.CohomologyMap.inv_apply]

end

namespace AnnularModelAt

open Annulus.SimpleObjects
variable {R : PhasedCategories} {b : CylinderOps} {m : Models}

abbrev annulusHull (H : Morita.PerfectHulls) (R : PhasedCategories) (m : Models) (h : PhaseMode) :=
  H.hull (R.emptyBoundaryCategory h m.annulus.cylinder)

abbrev wordInHull (k : AnnularModelAt R b m h) (H : Morita.PerfectHulls) (w : Word h) :=
  (annulusHull H R m h).includeObj (k.words.obj w)

variable (k : AnnularModelAt R b m h) (H : Morita.PerfectHulls)

lemma wordInHull_gen : (annulusHull H R m h).category.Generates (k.wordInHull H) :=
  k.generates.transOp (annulusHull H R m h).inclusionFunctor (annulusHull H R m h).generates

def representationHull : Representation (S := (annulusHull H R m h).category) id (k.wordInHull H) :=
  k.representation.push (annulusHull H R m h).inclusionFunctor (annulusHull H R m h).fullyFaithful

def simpleSystem : SimpleDecomposition (S := (annulusHull H R m h).category) (k.wordInHull H) :=
  (k.representationHull H).simpleSystem (annulusHull H R m h).perfect (k.wordInHull_gen H)

lemma realizes_simples : IdentifiesSimples (k.representationHull H) (k.simpleSystem H) :=
  (k.representationHull H).realizes_simples _ _

lemma lines_simpleSystem (sec : ∀ x y, JetBounds.DiagonalSupport
      ((SurfaceCategory R h m.annulus).homComplex (k.words.obj x) (k.words.obj y))) :
    (annulusHull H R m h).category.PositiveGenerators (k.simpleSystem H).simple := by
  apply (k.simpleSystem H).lines
  intro x y d u hu ne
  let L := annulusHull H R m h
  obtain ⟨v, rfl⟩ := (L.fullyFaithful (k.words.obj x) (k.words.obj y)).surjective u
  exact sec x y d v (L.inclusion.mapCohomology.reflects_degree (L.fullyFaithful ..).injective hu)
    (fun e => ne (by rw [e, map_zero]))

end AnnularModelAt

end AnnularWords

end

end OAI.Geometry.ExoticSphere
