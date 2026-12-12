import OAI.CategoryTheory.BigradedDG.Morita.LocalizedLifts
import OAI.CategoryTheory.BigradedDG.Morita.RightInverses
import OAI.Geometry.ExoticSphere.SlotAction.CoveredOperations

/-!
Commuting squares of covered actions pass to the pointed endomorphism comparisons.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
open OAI.Geometry.ExoticSphere.SlotAction.CoveredGenerators OAI.Geometry.ExoticSphere.SlotActions
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh

lemma CategoryTheory.BigradedDG.Morita.PerfectHull.inclusion_tensor_epi {I : Type}
    {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    (q : CategoryTheory.BigradedDG.Morita.PerfectHull A) :
    CategoryTheory.Monoidal.RightTensorEpi q.inclusionFunctor.unmarked :=
  (CategoryTheory.BigradedDG.Morita.QuasiFunctor.hasRightInverse_morita q.fullyFaithful
      q.generates).thorough

lemma Geometry.ExoticSphere.SlotActions.SlotCategories.strong (g : SlotCategories)
    (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) :
    ComponentwiseFull (g.includeHull H) :=
  ⟨(H.hull _).inclusion_tensor_epi, fun _ => (H.hull _).inclusion_tensor_epi⟩

namespace CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor

variable {S T U V : BundledCategory}

lemma extendToHull_eq (j : S ⥤ₕ T) (H : PerfectHulls) :
    ((j.extendToHull H).after (H.hull S.underlying).inclusionFunctor).unmarked =
      ((H.hull T.underlying).inclusionFunctor.after j).unmarked :=
  UnmarkedDG.eq_iff_bimoduleIso.mpr ⟨j.extendToHullDerivedIso H⟩

lemma extendToHull_square (j : S ⥤ₕ T) (H : PerfectHulls) :
    (H.hull S.underlying).inclusionFunctor.unmarked ≫ (j.extendToHull H).unmarked =
      j.unmarked ≫ (H.hull T.underlying).inclusionFunctor.unmarked := by
  rw [← after_unmarked, ← after_unmarked]
  exact j.extendToHull_eq H

lemma extendToHull_chain (i : S ⥤ₕ T) (j : T ⥤ₕ U) (H : PerfectHulls) :
    (H.hull S.underlying).inclusionFunctor.unmarked ≫ (i.extendToHull H).unmarked ≫
      (j.extendToHull H).unmarked =
      (j.after i).unmarked ≫ (H.hull U.underlying).inclusionFunctor.unmarked := by
  rw [← assoc, i.extendToHull_square, assoc, j.extendToHull_square, after_unmarked, assoc]

lemma extendToHull_cross {i : S ⥤ₕ T} {j : S ⥤ₕ U} {k : T ⥤ₕ V} {l : U ⥤ₕ V}
    (eq : (k.after i).unmarked = (l.after j).unmarked) (H : PerfectHulls) :
    ((k.extendToHull H).after (i.extendToHull H)).unmarked =
      ((l.extendToHull H).after (j.extendToHull H)).unmarked := by
  apply (H.hull S.underlying).inclusion_tensor_epi.cancel
  rw [after_unmarked, after_unmarked, extendToHull_chain, extendToHull_chain, eq]

end CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor

namespace Geometry.ExoticSphere
variable {g g' h h' : SlotCategories}

lemma SlotActions.ActionMap.bulk_panel (j : ActionMap g h)
    (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) :
    CommutingSquare j (g.includeHull H) (h.includeHull H) (j.bulk H) :=
  ⟨(j.slots.extendToHull_eq H).symm, fun i => ((j.vertices i).extendToHull_eq H).symm⟩

lemma SlotAction.CoveredGenerators.CommutingSquare.bulk
    {i : ActionMap g h} {j : ActionMap g g'} {k : ActionMap h h'} {l : ActionMap g' h'}
    (e : CommutingSquare i j k l) (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) :
    CommutingSquare (i.bulk H) (j.bulk H) (k.bulk H) (l.bulk H) :=
  ⟨QuasiFunctor.extendToHull_cross e.S H, fun x => QuasiFunctor.extendToHull_cross (e.V x) H⟩

def SlotAction.CoveredGenerators.CommutingSquare.bridge
    {i : ActionMap g h} {j : ActionMap g g'} {k : ActionMap h h'} {l : ActionMap g' h'}
    (e : CommutingSquare i j k l) :
    (k.after i).NaturalIso (l.after j) :=
  ⟨.ofUnmarked _ _ e.S, fun x => .ofUnmarked _ _ (e.V x)⟩

lemma SlotAction.CoveredGenerators.CommutingSquare.flip
    {i : ActionMap g h} {j : ActionMap g g'} {k : ActionMap h h'} {l : ActionMap g' h'}
    (e : CommutingSquare i j k l) : CommutingSquare j i l k :=
  ⟨e.S.symm, fun x => (e.V x).symm⟩

variable {p q : SlotSystem} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}

lemma SlotActions.DescendedMap.comparisonSquare {a : Localizations p} {b : Localizations q} {j}
    (d : DescendedMap a b j) :
    CommutingSquare j a.localize b.localize d.localized where
  S := UnmarkedDG.eq_iff_bimoduleIso.mpr ⟨d.path.eqv.symm⟩
  V i := UnmarkedDG.eq_iff_bimoduleIso.mpr ⟨(d.pathV i).eqv.symm⟩

lemma SlotActions.Localizations.strong (t : Localizations p)
    (b : CategoryTheory.BigradedDG.Morita.FractionCalculus) :
    ComponentwiseFull t.localize where
  S := (t.slot.isLocalization.counitIso b).thorough
  V i := ((t.vertex i).isLocalization.counitIso b).thorough

lemma SlotActions.LocalizedOperations.localize_respect (a : LocalizedOperations H p) :
    Intertwines p.toSlotOperations a.localizedE a.localize where
  vac := ⟨.refl _ _⟩
  vacV _ := ⟨.refl _ _⟩
  stack := UnmarkedDG.eq_iff_bimoduleIso.mpr ⟨a.stack.commutes.eqv.symm⟩
  placement d := UnmarkedDG.eq_iff_bimoduleIso.mpr ⟨(a.leg d).commutes.eqv.symm⟩
  turn t := UnmarkedDG.eq_iff_bimoduleIso.mpr ⟨(a.turn t).commutes.eqv.symm⟩

lemma SlotActions.LocalizedOperations.includeHull_respect (a : LocalizedOperations H p) :
    Intertwines a.localizedE a.localizedHullE a.includeHull where
  vac := ⟨.refl _ _⟩
  vacV _ := ⟨.refl _ _⟩
  stack := UnmarkedDG.eq_iff_bimoduleIso.mpr ⟨a.stack.extendsAct.some.symm⟩
  placement d := UnmarkedDG.eq_iff_bimoduleIso.mpr ⟨(a.leg d).extendsAct.some.symm⟩
  turn t := UnmarkedDG.eq_iff_bimoduleIso.mpr ⟨(a.turn t).extendsAct.some.symm⟩

end Geometry.ExoticSphere

namespace Geometry.ExoticSphere.SlotAction.CoveredGenerators

variable {p q : SlotSystem} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
  {F G : UnderlyingDiagram} (b : CategoryTheory.BigradedDG.Morita.FractionCalculus)

abbrev localized (s : CoveredGenerators F p.toSlotCategories) (t : Localizations p) :=
  s.postcompose t.localize (t.strong b)

abbrev full {g : SlotCategories} (s : CoveredGenerators F g)
    (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) :=
  s.postcompose (g.includeHull H) (g.strong H)

lemma along_localized (s : CoveredGenerators F p.toSlotCategories) (t : Localizations p) :
    s.Along (s.localized b t) (𝟙 F) t.localize :=
  s.along_postcompose t.localize (t.strong b)

lemma along_full {g : SlotCategories} (s : CoveredGenerators F g)
    (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) :
    s.Along (s.full H) (𝟙 F) (g.includeHull H) :=
  s.along_postcompose (g.includeHull H) (g.strong H)

abbrev ambientComparison (s : CoveredGenerators F p.toSlotCategories)
    (a : LocalizedOperations H p) :=
  (s.localized b a.toLocalizations).full H

variable {s : CoveredGenerators F p.toSlotCategories} {t : CoveredGenerators G q.toSlotCategories}

lemma Compatible.localized (h : s.Compatible p.toSlotOperations) (a : LocalizedOperations H p) :
    (s.localized b a.toLocalizations).Compatible a.localizedE :=
  h.postcompose (s.along_localized b _) a.localize_respect

lemma Compatible.ambientComparison (h : s.Compatible p.toSlotOperations)
    (a : LocalizedOperations H p) :
    (s.ambientComparison b a).Compatible a.localizedHullE :=
  (h.localized b a).postcompose ((s.localized b a.toLocalizations).along_full H)
    a.includeHull_respect

def Compatible.localizationData (h : s.Compatible p.toSlotOperations)
    (a : LocalizedOperations H p) :
    ActionLocalization H p where
  toLocalizedOperations := a
  localizedB := (h.localized b a).seamActions
  localizedHullB := (h.ambientComparison b a).seamActions
  localizedHull_localScalars := LocalizedActions.localScalars _ b

variable {α : F ⟶ G} {j : ActionMap p.toSlotCategories q.toSlotCategories}

lemma Along.localized (g : s.Along t α j)
    {l : Localizations p} {r : Localizations q} (d : DescendedMap l r j) :
    (s.localized b l).Along (t.localized b r) α d.localized :=
  g.raise (s.along_localized b l) (t.along_localized b r) d.comparisonSquare

lemma Along.full {m n : SlotCategories} {s : CoveredGenerators F m} {t : CoveredGenerators G n} {i}
    (g : s.Along t α i) (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) :
    (s.full H).Along (t.full H) α (i.bulk H) :=
  g.raise (s.along_full H) (t.along_full H) (i.bulk_panel H)

lemma along_wear (s : CoveredGenerators F p.toSlotCategories) (a : LocalizedOperations H p) :
    (s.full H).Along (s.ambientComparison b a) (𝟙 F) a.localizeHull :=
  (s.along_localized b a.toLocalizations).full H

def Along.endomorphismIso (g : s.Along t α j)
    (h : s.Compatible p.toSlotOperations) (k : t.Compatible q.toSlotOperations)
    (matchup : p.gradedTensor.MapsUnitEnd q.gradedTensor j.slots p.t q.t)
    (l : ActionLocalization H p) (r : ActionLocalization H q) :
    LocalizationMap l r j :=
  let tr : PreservesMark p q j := ⟨(g.intertwines h k).intertwines, matchup⟩
  let d := tr.descendedMap b l.toLocalizations r.toLocalizations
  { toDescendedMap := d
    rawPreservesMark := tr
    localizedPreservesActions := ((g.localized b d).intertwines
        (h.localized b l.toLocalizedOperations) (k.localized b r.toLocalizedOperations)).intertwines
    localizedHullPreservesActions := (((g.localized b d).full H).intertwines
      (h.ambientComparison b l.toLocalizedOperations) (k.ambientComparison b r.toLocalizedOperations)).intertwines
    localizeHullNaturalIso := (d.comparisonSquare.bulk H).flip.bridge }

end Geometry.ExoticSphere.SlotAction.CoveredGenerators

end

end OAI
