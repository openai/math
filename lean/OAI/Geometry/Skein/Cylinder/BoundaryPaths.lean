import OAI.CategoryTheory.DG.PathColors
import OAI.Geometry.Skein.Cylinder.LabeledStacks

/-!
Paths of boundary labels induce paths of cylinder operations. Embedding the boundary data into the
cylinder diagram respects reversal.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open OAI.CategoryTheory.DG _root_.CategoryTheory OAI.CategoryTheory.DG.SubstitutionSystem
  OAI.CategoryTheory.DG.InputOrder
universe u

namespace LabeledBoundary
variable {H : Type} [Monoid H] [CouponArray.Separation H] [HeightReflection H]
variable {h : PhaseMode} {I : Type u} {S : I → Manifold.Collars.OrientedManifold 2}

theorem mirror_reverses : (mirror (H := H) (h := h) (S := S)).Reverses :=
  fun t => (read t).order_rev

variable (h S)

def mirrorUnspacedBoundaryDirect :
    OrderedContext (UnspacedBoundary h S) ⥤ OrderedContext (UnspacedBoundary h S) :=
  (SubstitutionMap.Reverses.maps _ mirror_reverses).on

def pathColor (i : I) (c : PathColor (SurfacePoints h (S i))) : UnspacedBoundary h S :=
  ⟨i, c.src, c.dst⟩

section
variable {h S} {i j : I}
variable {x y : TermContext (PathColor (SurfacePoints h (S i)))}
  {c : PathColor (SurfacePoints h (S i))}

private theorem walks (l : List x.Pos) (w : WordGrammar.Runs (PathColor.arc ∘ x.color) c.arc l) :
    ComposableAlong (fun k => (x.color k).src) (fun k => (x.color k).dst) c.src l c.dst := by
  induction l generalizing c with
  | nil => exact w
  | cons k l ih => exact ⟨w.1,ih (c:=PathColor.of _ _) w.2⟩

def stackFamilyPath (t : Term x c) : Term (x.post (pathColor h S i)) (pathColor h S i c) :=
  Composition.stackFamily (H := TrivialHeight) (fun k => (x.color k).src) (fun k => (x.color k).dst)
    (order t) (nodup t) (walks _ (PathColor.runs t)) (fun _ => 1)
    (List.pairwise_of_forall fun _ _ => trivial)

theorem tiles_stackFamilyPath (t : Term x c) :
    (read (stackFamilyPath t)).tiles = (order t).map (LabeledBoundary.InputRect.arg
        (H := TrivialHeight) (fun _ : x.Pos => S i)) := rfl

theorem order_stackFamilyPath (t : Term x c) :
    order (stackFamilyPath t) = order t := by
  change (read (stackFamilyPath t)).tiles.map InputRect.i = _
  rw [tiles_stackFamilyPath, List.map_map]
  exact List.map_id _

theorem stackFamilyPath_rev (t : Term x c) :
    mirror.term (stackFamilyPath t) = stackFamilyPath (PathColor.revTerm t) := by
  refine LabeledBoundary.Composition.ext ((show ((read (stackFamilyPath t)).tiles.reverse.map
          (InputRect.map roll)) =
    (read (stackFamilyPath (PathColor.revTerm t))).tiles from ?_))
  rw [tiles_stackFamilyPath, tiles_stackFamilyPath, PathColor.order_revTerm, ← List.map_reverse,
      List.map_map]
  rfl

/- Horizontal push comparison, on terms then all arrows. -/

def pushPath (f : Manifold.Collars.OrientedEmbedding (S i) (S j))
    (x : TermContext (PathColor (SurfacePoints h (S i)))) (k : x.Pos) :
    Term (x.post (pathColor h S i))
      (pathColor h S j (PathColor.changeColor (pushLabel f) (x.color k))) :=
  Composition.horizontal (X := fun _ : x.Pos => S i) TrivialHeight (fun k => (x.color k).src)
    (fun k => (x.color k).dst) k f

theorem used_pushPath (f : Manifold.Collars.OrientedEmbedding (S i) (S j))
    (x : TermContext (PathColor (SurfacePoints h (S i)))) (k : x.Pos) :
    used (pushPath f x k) = {k} :=
  Composition.used_horizontal ..

end

def path (i : I) : SubstitutionMap (pathColor h S i) where
  term := stackFamilyPath
  support t := by ext; rw [← mem_order,order_stackFamilyPath,mem_order]
  variable_eq x k := LabeledBoundary.Composition.ext ((tiles_stackFamilyPath _).trans (by rw [order_var]; rfl))
  substitution t f _ _ := by
    apply LabeledBoundary.Composition.ext
    refine (tiles_stackFamilyPath _).trans ?_
    rw [order_sub, List.map_flatMap]
    change _ = (read (stackFamilyPath t)).tiles.flatMap
      (fun v => (read (stackFamilyPath (f v.i))).tiles.map (LabeledBoundary.InputRect.post _ _))
    simp only [tiles_stackFamilyPath, List.flatMap_map, List.map_map]
    rfl

theorem keeps_path (i : I) : (path h S i).PreservesOrder := order_stackFamilyPath

def embed (i : I) :
    OrderedContext (PathColor (SurfacePoints h (S i))) ⥤ OrderedContext (UnspacedBoundary h S) :=
  (SubstitutionMap.PreservesOrder.maps (keeps_path h S i)).on

theorem embed_restrictBand (i : I) : StrictOnSlots (embed h S i) :=
  (SubstitutionMap.PreservesOrder.maps (keeps_path h S i)).strictOnSlots (path h S i).strictOnSlots

theorem embed_tight (i : I) : PreservesSlots (embed h S i) :=
  (embed_restrictBand h S i).preservesSlots

def pushRaw {i j : I} (f : Manifold.Collars.OrientedEmbedding (S i) (S j)) :
    (path h S i).raw ⟶ (PathColor.rename (pushLabel f)).raw ⋙ (path h S j).raw where
  app x := ⟨pushPath f x, by
    intro a b k
    dsimp only
    rw [used_pushPath, used_pushPath]
    rintro rfl rfl; rfl⟩
  naturality x y g := by
    apply TermContext.hom_ext
    intro k
    apply LabeledBoundary.Composition.ext
    change ([InputRect.mk (X := fun _ : y.Pos => S i) k f (1 : TrivialHeight)].flatMap fun v =>
      (read (stackFamilyPath (g.term v.i))).tiles.map (LabeledBoundary.InputRect.post v.f v.height)) =
      (read (stackFamilyPath ((PathColor.rename (pushLabel f)).term (g.term k)))).tiles.flatMap
        (fun v => [InputRect.mk (X := fun _ : x.Pos => S i) v.i f 1].map (LabeledBoundary.InputRect.post v.f v.height))
    rw [tiles_stackFamilyPath, PathColor.keeps]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, tiles_stackFamilyPath,
      List.flatMap_map, List.map_map, List.map_cons, List.map_nil]
    exact (ComposableAlong.extendedDecoration_singleton _ _).symm

def push {i j : I} (f : Manifold.Collars.OrientedEmbedding (S i) (S j)) :
    embed h S i ⟶ PathColor.change (pushLabel f) ⋙ embed h S j where
  app x := ⟨(pushRaw h S f).app x.obj, ⟨fun k => show [k].Pairwise _ by simp,
    by
      intro a b hab
      change ∀ v ∈ used (pushPath f x.obj a), ∀ w ∈ used (pushPath f x.obj b), _
      rw [used_pushPath, used_pushPath]
      rintro _ rfl _ rfl
      exact hab⟩⟩
  naturality _ _ g := ProjectionSubcategory.Mor.ext ((pushRaw h S f).naturality g.hom)

variable {h S} {i j : I}

theorem push_wire (f : Manifold.Collars.OrientedEmbedding (S i) (S j))
    (x : OrderedContext (PathColor (SurfacePoints h (S i)))) (k) :
    slotMap ((push h S f).app x) k = some k :=
  (TermContext.slotMap_some_iff ..).mpr
    (show k ∈ used (pushPath f x.obj k) by rw [used_pushPath]; rfl)

theorem push_active (f : Manifold.Collars.OrientedEmbedding (S i) (S j))
    (x : OrderedContext (PathColor (SurfacePoints h (S i)))) :
    Active ((push h S f).app x) :=
  fun k => ⟨k, push_wire _ _ _⟩

private theorem mapMirror {x y : TermContext (PathColor (SurfacePoints h (S i)))} (g : x ⟶ y) :
    (path h S i).raw.map (TermContext.mirror.map g) =
      TermContext.mirror.map ((path h S i).raw.map g) := by
  unfold TermContext.mirror
  dsimp only
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    SubstitutionMap.map_revInv, SubstitutionMap.map_revHom]
  rfl

theorem embed_reverse {x y : OrderedContext (PathColor (SurfacePoints h (S i)))} (g : x ⟶ y) :
    (embed h S i).map ((PathColor.reverse _).map g) =
      (mirrorUnspacedBoundaryDirect h S).map ((embed h S i).map g) := by
  apply ProjectionSubcategory.Mor.ext
  refine (mapMirror ((PathColor.reverseRename _).raw.map g.hom)).trans
    (congrArg (TermContext.mirror.map ·) ?_)
  exact TermContext.hom_ext fun k => (stackFamilyPath_rev _).symm

private theorem mirrorPush (f : Manifold.Collars.OrientedEmbedding (S i) (S j))
    (x : TermContext (PathColor (SurfacePoints h (S i)))) :
    (pushRaw h S f).app x.reverse = TermContext.mirror.map ((pushRaw h S f).app x) := by
  have e := (pushRaw h S f).naturality x.revIso.hom
  erw [SubstitutionMap.map_revHom, CategoryTheory.Functor.comp_map, SubstitutionMap.map_revHom] at e
  exact (Iso.eq_inv_comp _).mpr e

theorem push_reverse (f : Manifold.Collars.OrientedEmbedding (S i) (S j))
    (x : OrderedContext (PathColor (SurfacePoints h (S i)))) :
    (push h S f).app ((PathColor.reverse _).obj x) =
      (mirrorUnspacedBoundaryDirect h S).map ((push h S f).app x) :=
  ProjectionSubcategory.Mor.ext ((mirrorPush f (x.obj.post PathColor.rev)).trans
    (congrArg (TermContext.mirror.map ·) (TermContext.hom_ext fun _ => rfl)))

end LabeledBoundary

end

end OAI.Geometry.Skein.Cylinder
