import OAI.CategoryTheory.DG.PointedCospans
import OAI.Geometry.Skein.Cylinder.Generation
import OAI.Geometry.Skein.PairedProjections

/-!
A pointed cospan of spaced boundary labels has left and right projections. Forgetting the spacing
preserves both projections.
-/

namespace OAI.Geometry.Skein.CupDescent.PointedCospan

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  OAI.CategoryTheory.DG.PathColor CylinderReparam
universe u

variable {h : PhaseMode} {I : Type u} (Y : I → Manifold.Collars.OrientedManifold 2)

abbrev A := OrderedContext (LabeledBoundary.SpacedBoundary h Y (.op Topology.Prism.unit))

abbrev inSpacedLabels : A (h := h) Y ⥤ SpacedLabels h Y :=
  Grothendieck.fiberInclusion (preservesOrderedContexts
      (LabeledBoundary.SpacedBoundary h Y)).restriction (.op Topology.Prism.unit)

lemma inSpacedLabelsS : PreservesCuts (inSpacedLabels (h := h) Y) :=
  (Grothendieck.strictOnSlots_fiberInclusion _ _).preservesSlots.toPreservesCuts

variable (i : I) (s : SingleEdge (SurfacePoints h (Y i)))

def liftObject (x : OrderedContext (PathColor (SurfacePoints h (Y i)))) : A (h := h) Y :=
  ⟨x.obj.post (fun c => ⟨i, c.src, c.dst⟩), trivial⟩

abbrev source := liftObject Y i s.pointedCospan.src

abbrev target := liftObject Y i s.pointedCospan.tgt

abbrev base := liftObject Y i s.pointedCospan.base

abbrev positivePath := liftObject Y i ((plus _).obj s.vertexString)

abbrev negativePath := liftObject Y i ((PathColor.minus _).obj s.vertexString)

local notation "P" => source Y i s
local notation "Q" => target Y i s
local notation "B" => base Y i s
local notation "S" => positivePath Y i s
local notation "R" => negativePath Y i s

abbrev heights := StackFamily.heights Topology.Prism.unit OrderedPair.half

def concatMapTerm : SubstitutionSystem.Term (P).obj ((Q).obj.color (0 : Fin 1)) :=
  LabeledBoundary.Composition.stackFamily (s := s.tgt) (t := s.tgt)
    (fun j => ((P).obj.color j).s)
    (fun j => ((P).obj.color j).t)
    ([(0 : Fin 2), (1 : Fin 2)] : List (Fin 2))
    (show List.Nodup [(0 : Fin 2), 1] by decide)
    ⟨rfl, rfl, rfl⟩ heights (by
      change ([(0 : Fin 2), 1]).Pairwise _
      simp
      exact fun _ => OrderedPair.half.le)

def unitMapTerm : SubstitutionSystem.Term (B).obj ((Q).obj.color (0 : Fin 1)) :=
  LabeledBoundary.Composition.stackFamily (s := s.tgt) (t := s.tgt)
    (fun j => ((B).obj.color j).s)
    (fun j => ((B).obj.color j).t)
    [] (by simp) rfl (fun _ => 1) (by simp)

private lemma no (a b : Fin 1) : ¬ a < b := (not_lt_of_ge ((Subsingleton.elim a b).ge))

def concatMap : P ⟶ Q :=
  ⟨⟨fun _ => concatMapTerm Y i s, fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) ..⟩,
    ⟨fun _ => show ([(0 : Fin 2),1]).Pairwise (· < ·) by decide,fun e => (no _ _ e).elim⟩⟩

def unitMap : B ⟶ Q :=
  ⟨⟨fun _ => unitMapTerm Y i s, fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) ..⟩,
    ⟨fun _ => .nil, fun e => (no _ _ e).elim⟩⟩

def pointCospan : CategoryTheory.DG.PointedCospan (A (h := h) Y) where
  src := P
  tgt := Q
  base := B
  emptyBase := ⟨Fin.elim0⟩
  arrow := concatMap Y i s
  active j := ⟨(0 : Fin 1), (TermContext.slotMap_some_iff ..).mpr
    (show j ∈ [(0 : Fin 2),1] from (by decide : ∀ j : Fin 2, j ∈ [(0 : Fin 2),1]) j)⟩
  pointMap := unitMap Y i s

abbrev cospan : CategoryTheory.DG.PointedCospan (SpacedLabels h Y) :=
  (pointCospan Y i s).into (inSpacedLabelsS Y)

private lemma forgetSpacing_ext
    {x y : OrderedContext (PathColor (SurfacePoints h (Y i)))}
    {f : liftObject Y i x ⟶ liftObject Y i y} {g : x ⟶ y}
    (e : ∀ j, (LabeledBoundary.read (f.hom.term j)).erase.tiles =
      (InputOrder.order (g.hom.term j)).map (LabeledBoundary.InputRect.arg (H := LabeledBoundary.TrivialHeight) (fun _ => Y i))) :
    (forgetSpacing h Y).map ((inSpacedLabels Y).map f) = (pathEmbedding h Y i).map g := by
  refine Grothendieck.ext rfl ?_
  erw [eqToHom_refl, Category.id_comp]
  exact ProjectionSubcategory.Mor.ext (TermContext.hom_ext fun j => LabeledBoundary.Composition.ext
      (e j))

lemma forgetSpacing_concatMap :
    (forgetSpacing h Y).map (cospan Y i s).arrow = (pathEmbedding h Y i).map
      s.pointedCospan.arrow := by
  refine forgetSpacing_ext Y i (f := concatMap Y i s) fun j => ?_
  rw [SingleEdge.pointedCospan_order]
  rfl

lemma forgetSpacing_unitMap :
    (forgetSpacing h Y).map (cospan Y i s).pointMap = (pathEmbedding h Y i).map
      s.pointedCospan.pointMap := by
  refine forgetSpacing_ext Y i (f := unitMap Y i s) fun j => ?_
  rw [SingleEdge.unit_order]
  rfl

private lemma singleton_strict (k : Fin 2) : StrictMono (fun _ : Fin 1 => k) :=
  fun {_ _} e => (no _ _ e).elim

lemma rightColor (j : Fin 1) : (P).obj.color (1 : Fin 2) = (S).obj.color j := by
  rw [Subsingleton.elim j 0]
  rfl

lemma leftColor (j : Fin 1) : (P).obj.color (0 : Fin 2) = (R).obj.color j := by
  rw [Subsingleton.elim j 0]
  rfl

def west : P ⟶ S :=
  ⟨(P).obj.select (S).obj (fun _ => (1 : Fin 2)) (singleton_strict 1).injective
      (rightColor Y i s),
    InputOrder.proj (TermContext.projects_select _ (singleton_strict 1) _)⟩

def east : P ⟶ R :=
  ⟨(P).obj.select (R).obj (fun _ => (0 : Fin 2)) (singleton_strict 0).injective
      (leftColor Y i s),
    InputOrder.proj (TermContext.projects_select _ (singleton_strict 0) _)⟩

lemma west_east : Cuts (west Y i s) (east Y i s) := by
  refine ⟨TermContext.projects_select _ (singleton_strict 1) _,
    TermContext.projects_select _ (singleton_strict 0) _, ?_⟩
  change live (east Y i s).hom = (live (west Y i s).hom)ᶜ
  dsimp only [east, west]
  rw [TermContext.select_live, TermContext.select_live]
  change Set.range (fun _ : Fin 1 => (0 : Fin 2)) =
    (Set.range (fun _ : Fin 1 => (1 : Fin 2)))ᶜ
  ext j
  fin_cases j <;> simp

abbrev positiveObj := (inSpacedLabels Y).obj (positivePath Y i s)

abbrev forkL : (cospan Y i s).src ⟶ positiveObj Y i s :=
  (inSpacedLabels Y).map (west Y i s)

abbrev forkR : (cospan Y i s).src ⟶ (reflectSpaced h Y).obj (positiveObj Y i s) :=
  (inSpacedLabels Y).map (east Y i s)

lemma cuts : Cuts (forkL Y i s) (forkR Y i s) :=
  (inSpacedLabelsS Y).cuts (west_east Y i s)

lemma forgetSpacing_left :
    (forgetSpacing h Y).map (forkL Y i s) = (pathEmbedding h Y i).map (toPlus s.vertexString) := by
  refine forgetSpacing_ext Y i (f := west Y i s) fun j => ?_
  change Fin 1 at j
  rw [toPlus_order, Subsingleton.elim j 0]
  rfl

lemma forgetSpacing_right :
    (forgetSpacing h Y).map (forkR Y i s) = (pathEmbedding h Y i).map (toMinus s.vertexString) := by
  refine forgetSpacing_ext Y i (f := east Y i s) fun j => ?_
  change Fin 1 at j
  rw [toMinus_order, Subsingleton.elim j 0]
  rfl

end

end OAI.Geometry.Skein.CupDescent.PointedCospan
