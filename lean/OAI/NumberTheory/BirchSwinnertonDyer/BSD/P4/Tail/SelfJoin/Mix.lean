module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.GrExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Plain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Quilt.Route
import OAI.NumberTheory.BirchSwinnertonDyer.MapIso

/-!
# Equalizer on the self-join: filtered vanishing

On a deleted self-join with identified pure diagrams, take the subcomplex where
pure restrictions agree. Suppose:

* on unit annuli, the insertion rows (varying source subset) are acyclic,
  except possibly on top, and
* target-changing edges vanish on unit annuli.

Then on unit annuli this subcomplex is the direct sum of the rows. Pass
vanishing up through the filtration; now any map into the join complex
equalizing the projections is zero on cohomology below top. This works
after applying any exact functor.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.SelfJoin

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex BSD.SharedCat Mix BSD.P3.Stars.Ouro

universe v u v' u'

attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} [LinearOrder I] {J : Finset I}
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

variable [HasCofilteredLimitsOfSize.{v,v} C] [AB5StarOfSize.{v,v} C]
  (M : Mix J J ⥤ Sys C)
  (good : ∀ x, (M.obj x).Good)
  (clean : Plain (M ⋙ Sys.gr))
  (e : targetDiag M ≅ sourceDiag M)
  (d i : ℤ) (hi : i - d < J.card)
include good clean hi

lemma loop_exact (Q : Quilt M d) : Q.loop.ExactAt i := by
  refine Sys.exact_of_gr (fun n => ?_) i (Q.plain Sys.gr clean hi)
  have : Mono (Q.incl n) := mono_of_mono_fac (Q.incl_proj n)
  change (Q.X n).Good
  exact Sys.Good.of_mono (Q.incl n) (Sys.good_cell _ M good n)

variable (F : Sys C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {B : Faces J ⥤ D} (a : (Quilt.fold J).functor ⋙ B ⟶ M ⋙ F)
  (compat : ∀ x, a.app (target J J x) ≫ F.map (e.hom.app x) = a.app (source J J x))
include compat

/-- A map on the pure target, extending to the mixed diagram and
equalizing pure projections, is zero on cohomology below top. -/
lemma vanish {L : Faces J ⥤ D} (b : B ⟶ L)
    (t : targetDiag (M ⋙ F) ⟶ L)
    (w : ∀ x, a.app (target J J x) ≫ t.app x = b.app x) :
    homologyMap (((simplex J).offset d).cochainMap b) i = 0 := by
  have := F.additive_of_preserves_binary_products
  let Q := classic e.hom d
  refine Q.zero_target F ?_ a compat b t w
  rw [exactAt_iff_isZero_homology]
  exact (F.map_isZero (loop_exact M good clean d i hi Q).isZero_homology).of_iso
    (_root_.OAI.NumberTheory.BirchSwinnertonDyer.HomologicalComplex.mapHomologyIso Q.loop F i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.SelfJoin
