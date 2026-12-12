import OAI.CategoryTheory.DG.ActiveFactorization
import OAI.CategoryTheory.DG.ContextSums
import OAI.CategoryTheory.DG.HasObjectLabels

/-!
The object sets of a split DG diagram form a functor on all context arrows. Singleton projections
evaluate individual slots.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category

universe v u v' u'
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {x y z w : J}

namespace SplitDiagram

private abbrev complementProjection (f : x ⟶ y) := ProjectionFrom.get x (live f)ᶜ

private theorem complementary_projection (f : x ⟶ y) :
    Complementary f (complementProjection f).map :=
  ProjectionFrom.live_get _ _

open MonoidalCategory

private theorem proj1 {A B D : DG.DGCat} (a : A.Obj)
    {f g : A ⟶ B ⊗ D} (e : f = g) : (f.obj a).1 = (g.obj a).1 := by rw [e]

private theorem proj2 {A B D : DG.DGCat} (a : A.Obj)
    {f g : A ⟶ B ⊗ D} (e : f = g) : (f.obj a).2 = (g.obj a).2 := by rw [e]

variable (F : SplitDiagram J DG.DGCat)

def mapObj (f : x ⟶ y) (a : (F.obj x).Obj) : (F.obj y).Obj :=
  ((F.fork (complementary_projection f)).obj a).1

section
variable {f : x ⟶ y}

private theorem mapObj_aux (a) (t : ProjectionFrom x) (h : Complementary f t.map) :
    ((F.fork h).obj a).1 = F.mapObj f a := by
  have e : t = complementProjection f :=
    ProjectionFrom.ext (h.trans (complementary_projection f).symm)
  subst t; rfl

private theorem mapObj_fst {g : x ⟶ z} (h : Complementary f g) (a) :
    ((F.fork h).obj a).1 = F.mapObj f a := by
  let p : ActiveFactor g := default
  have s : Complementary f p.map := p.live_map.trans h
  have e := F.fork_post s (.id _) p.active
  simp only [p.w, comp_id, map_id] at e
  rw [e]

  exact F.mapObj_aux a p.toProjectionFrom s

theorem fork_mapObj {g : x ⟶ z} (h : Complementary f g) (a) :
    (F.fork h).obj a = (F.mapObj f a, F.mapObj g a) := by
  refine Prod.ext (F.mapObj_fst h a) ?_
  have e := F.mapObj_fst h.flip a
  rw [F.fork_flip h] at e
  exact e

theorem split_mapObj {g : x ⟶ z} (c : Cuts f g) (a) :
    (F.split c).obj a = (F.mapObj f a, F.mapObj g a) := by
  rw [← F.fork_cut c, F.fork_mapObj]

theorem mapObj_id (a) : F.mapObj (𝟙 x) a = a := by
  let k := complementProjection (𝟙 x)
  have b : IsEmpty (Slot k.obj) := k.inert.isEmpty_iff.mpr <| by
    rw [complementary_projection (𝟙 x), live_id, Set.compl_univ]
  have h := (complementary_projection (𝟙 x)).flip
  have e := proj2 a (F.fork_cons h rfl b)
  change ((F.fork h).obj a).2 = a at e
  rw [F.fork_mapObj] at e
  exact e

theorem mapObj_active (hf : Active f) (a) :
    F.mapObj f a = (F.map hf).obj a := by
  have e := proj1 a (F.fork_pre (complementary_projection (𝟙 y)) hf)
  change ((F.fork (complementary_projection (𝟙 y))).obj ((F.map hf).obj a)).1 = _ at e
  rw [F.mapObj_fst, F.mapObj_fst, F.mapObj_id, comp_id] at e
  exact e.symm

end

private theorem factorProjection (p : ProjectionFrom x) (f : x ⟶ y) (b : live f ⊆ live p.map) :
    ∃ r : p.obj ⟶ y, p.map ≫ r = f := by
  let k : ActiveFactor f := default
  obtain ⟨g, _, e⟩ := p.exists_restrict k.toProjectionFrom (by rw [k.live_map]; exact b)
  exact ⟨g ≫ k.tail, by rw [← assoc, e, k.w]⟩

theorem mapObj_comp (f : x ⟶ y) (g : y ⟶ z) (a) :
    F.mapObj (f ≫ g) a = F.mapObj g (F.mapObj f a) := by
  let p := complementProjection (f ≫ g)
  have sp := complementary_projection (f ≫ g)
  have sf := complementary_projection f
  have sg := complementary_projection g
  obtain ⟨r, er⟩ := factorProjection p (f ≫ (complementProjection g).map) (by
    intro i hi
    obtain ⟨j, hj⟩ := live_comp_le _ _ hi
    rw [sp, Set.mem_compl_iff, mem_live_comp hj]
    rw [mem_live_comp hj, sg] at hi
    exact hi)
  obtain ⟨s, es⟩ := factorProjection p (complementProjection f).map (by
    rw [sp, sf]
    exact Set.compl_subset_compl.mpr (live_comp_le _ _))
  have h : Complementary r s := by
    unfold Complementary; ext i
    obtain ⟨j, hj, _⟩ := p.inert i
    rw [Set.mem_compl_iff, ← mem_live_comp hj, ← mem_live_comp hj, er, es, sf, Set.mem_compl_iff]
    constructor
    · exact fun hn h => hn (live_comp_le _ _ h)

    · rintro hn ⟨k, hk⟩
      apply hn
      rw [mem_live_comp hk, sg, Set.mem_compl_iff, ← mem_live_comp hk]
      change j ∈ (live (f ≫ g))ᶜ
      rw [← sp]
      exact ⟨i, hj⟩
  have e := proj1 a
    (F.fork_coassoc sg h sf sp rfl er.symm es)
  change
    ((F.fork sg).obj ((F.fork sf).obj a).1).1 = ((F.fork sp).obj a).1 at e
  rw [F.mapObj_fst, F.mapObj_fst, F.mapObj_fst] at e
  exact e.symm

theorem Hom.mapObj {F G : SplitDiagram J DG.DGCat} (t : F ⟶ G) (f : x ⟶ y) (a) :
    G.mapObj f ((t.app x).obj a) = (t.app y).obj (F.mapObj f a) :=
  proj1 a (t.fork (complementary_projection f))

end SplitDiagram

theorem PreservesCuts.pull_mapObj {K : Type u'} [Category.{v'} K] [HasProjections K]
    {m : J ⥤ K} (s : PreservesCuts m) (G : SplitDiagram K DG.DGCat) (f : x ⟶ y) (a) :
    (s.pullObj G).mapObj f a = G.mapObj (m.map f) a := by
  erw [SplitDiagram.mapObj, s.pull_fork, G.fork_mapObj]

end

end OAI.CategoryTheory.DG

namespace OAI

noncomputable section

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.Geometry.ExoticSphere.SlotAction
open OAI.Geometry.ExoticSphere.SlotAction.ContextPresentation

attribute [local instance] asGrammar
variable {C D : Type} [LinearGrammar C] [LinearGrammar D]

namespace Geometry.ExoticSphere.SlotAction.ContextPresentation

/-- Projection to a leaf. -/
def projection (x : ContextPresentation C) (i : x.ι) : x.toInputs ⟶ (atom (x.color i)).toInputs :=
  Inputs.pick _ _ (fun _ => i) (fun _ _ _ => rfl) (fun _ => rfl)

theorem term_projection (x : ContextPresentation C) (i : x.ι) :
    (x.projection i).term () = LinearGrammar.var x.toInputs i :=
  LinearGrammar.ascribe_refl _

theorem fst_projection (x y : ContextPresentation C) (i : x.ι) :
    x.fst y ≫ x.projection i = (x.sum y).projection (.inl i) := Inputs.pick_comp ..

theorem snd_projection (x y : ContextPresentation C) (i : y.ι) :
    x.snd y ≫ y.projection i = (x.sum y).projection (.inr i) := Inputs.pick_comp ..

end Geometry.ExoticSphere.SlotAction.ContextPresentation

namespace CategoryTheory.DG.SplitDiagram

variable (F : SplitDiagram (TermContext C) DG.DGCat)

def familyMap (x y : ContextPresentation C) (f : x.toInputs ⟶ y.toInputs) :=
  F.mapObj (x.contextMap y f)

def componentAt (x : ContextPresentation C) (i : x.ι) :=
  F.familyMap x (atom (x.color i)) (x.projection i)

theorem derivedEval_id (x : ContextPresentation C) (a) :
    F.familyMap x x (𝟙 _) a = a := by rw [familyMap,contextMap_id,mapObj_id]

theorem derivedEval_comp (x y z : ContextPresentation C) (f : x.toInputs ⟶ y.toInputs)
    (g : y.toInputs ⟶ z.toInputs) (a) :
    F.familyMap x z (f ≫ g) a = F.familyMap y z g (F.familyMap x y f a) := by
  rw [familyMap, contextMap_comp x y z, mapObj_comp]; rfl

theorem derivedEval_total (x y : ContextPresentation C) {f : x.toInputs ⟶ y.toInputs}
    (hf : Inputs.Total f) (a) :
    F.familyMap x y f a = (F.totalMap x y hf).obj a :=
  F.mapObj_active (x.act y hf) _

theorem derivedEval_recast {p : C → D} (r : ChangeOfColors p)
    (G : SplitDiagram (TermContext D) DG.DGCat)
    (x y : ContextPresentation C) (f : x.toInputs ⟶ y.toInputs) (a) :
    G.familyMap (x.post p) (y.post p) (r.arrow f) a =
    (r.rename.preservesSlots.toPreservesCuts.pullObj G).familyMap x y f a := by
  erw [familyMap, contextMap_post x y r, familyMap, PreservesCuts.pull_mapObj]
  rfl

theorem mapObj_distinguishedObj {x y : TermContext C} (f : x ⟶ y) :
    F.mapObj f (F.distinguishedObj x) = F.distinguishedObj y := by
  rw [← F.map_distinguishedObj (LinearGrammar.active_vacuumMap x), ← F.mapObj_active,
      ← F.mapObj_comp,
      LinearGrammar.eq_vacuumMap (LinearGrammar.vacuumMap x ≫ f), F.mapObj_active (LinearGrammar.active_vacuumMap y), map_distinguishedObj]

theorem derivedEval_distinguishedObj (x y : ContextPresentation C) (f : x.toInputs ⟶ y.toInputs) :
    F.familyMap x y f (F.distinguishedObj x.ctx) = F.distinguishedObj y.ctx :=
  F.mapObj_distinguishedObj _

theorem splitSum_derivedEval (x y : ContextPresentation C) (a) :
    (F.splitSum x y).obj a =
    (F.familyMap (x.sum y) x (x.fst y) a, F.familyMap (x.sum y) y (x.snd y) a) :=
  F.split_mapObj ..

theorem componentAt_distinguishedObj (x : ContextPresentation C) (i : x.ι) :
    F.componentAt x i (F.distinguishedObj x.ctx) = F.distinguishedObj ctx⟦x.color i⟧ :=
  F.derivedEval_distinguishedObj ..

theorem componentAt_derivedEval (x y : ContextPresentation C) (f : x.toInputs ⟶ y.toInputs) (a)
    (i : y.ι) :
    F.componentAt y i (F.familyMap x y f a) =
      F.familyMap x (atom (y.color i)) (f ≫ y.projection i) a :=
  (F.derivedEval_comp ..).symm

theorem componentAt_recast {p : C → D} (r : ChangeOfColors p)
    (G : SplitDiagram (TermContext D) DG.DGCat)
    (x : ContextPresentation C) (i : x.ι) (a) :
    G.componentAt (x.post p) i a = (r.rename.preservesSlots.toPreservesCuts.pullObj G).componentAt x
      i a := by

  have e : r.arrow (x.projection i) = (x.post p).projection i := r.arrow_pick ..
  rw [componentAt, componentAt, ← derivedEval_recast, e]; rfl

theorem Hom.familyMap {F G : SplitDiagram (TermContext C) DG.DGCat} (t : F ⟶ G)
    (x y : ContextPresentation C) (f : x.toInputs ⟶ y.toInputs) (a) :
    G.familyMap x y f ((t.app x.ctx).obj a) =
      (t.app y.ctx).obj (F.familyMap x y f a) :=
  t.mapObj ..

theorem Hom.componentAt {F G : SplitDiagram (TermContext C) DG.DGCat} (t : F ⟶ G)
    (x : ContextPresentation C) (i : x.ι) (a) :
    G.componentAt x i ((t.app x.ctx).obj a) =
      (t.app ctx⟦x.color i⟧).obj (F.componentAt x i a) :=
  t.familyMap ..

end CategoryTheory.DG.SplitDiagram

end

end OAI
