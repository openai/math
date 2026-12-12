import OAI.Geometry.Skein.CollaredCut.Intervals
import OAI.Geometry.Skein.SingleSeamExcision

/-!
Strictly increasing heights on seam edges prescribe collar placements and lift word diagrams over
prisms.
-/

namespace OAI.Geometry.Skein.SeamGrammar.HeightDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Manifold.Gluing Manifold.Cutting
open CollaredCut

/-- Nodes are heights. No marks. -/
def heightGrammar : Seam where
  Node := Band
  Mark _ _ := Empty
  Closed := True

abbrev anchors := SingleSeam.anchorSystem heightGrammar

abbrev Color := heightGrammar.Color

abbrev closedColor : Color := .join trivial

lemma clear {x : TermContext Color} {d : Color} (t : Expr x d) :
    KeyFree t := by
  intro _ l _
  cases l.sym
  · exact ⟨_, _, rfl⟩
  · rename_i k
    exact Empty.elim k.name

def Increasing : Color → Prop
  | .arrow p q => (p : Band).val < (q : Band).val
  | _ => True

abbrev IncreasingCtx (x : TermContext Color) : Prop := ∀ i, Increasing (x.color i)

def height : Vertex Color → ℝ
  | Seam.BoundaryVertex.left => -1
  | .right => 1
  | .node p => (p : Band).val

variable {c d : Color}

def extent : {c : Color} → Increasing c → Edge c → CutInterval
  | .arrow p q, h, _ => .mid p q h
  | .bimodule _ q, _, false => .left q
  | .bimodule p _, _, true => .right p
  | .join _, _, _ => .full

lemma extent_a (hc : Increasing c) (e : Edge c) :
    (extent hc e).a = height (arc e).src := by cases c <;> cases e <;> rfl

lemma extent_b (hc : Increasing c) (e : Edge c) :
    (extent hc e).b = height (arc e).dst := by cases c <;> cases e <;> rfl

lemma extent_anchor (hc : Increasing c) (e : Edge c)
    (b : Bool) (h : anchors.Anchor e b) :
    (extent hc e).lip b = endpoint b := by
  cases c <;> cases e <;> cases b <;> cases h <;> rfl

lemma extent_width (hc : Increasing c) (e : Edge c) :
    (extent hc e).width = anchors.scale e := by
  cases c <;> cases e
  · exact CutInterval.width_mid _ _ hc
  · exact CutInterval.width_left _
  · exact CutInterval.width_right _
  · exact CutInterval.width_full

variable {x y : TermContext Color}

private lemma rise_letter (hx : IncreasingCtx x) (l : Letter x) :
    height l.profile.src ≤ height l.profile.dst := by
  change height l.sym.profile.src ≤ height l.sym.profile.dst
  cases l.sym with
  | var i e =>
    change height (arc e).src ≤ height (arc e).dst
    rw [← extent_a (hx i), ← extent_b (hx i)]
    exact (extent (hx i) e).lt.le
  | key k => exact Empty.elim k.name

private lemma rise_runs (hx : IncreasingCtx x) (w : List (Letter x)) {a b : Vertex Color}
    (h : Runs Letter.profile ⟨a, b⟩ w) :
    height a ≤ height b ∧
    (∀ l ∈ w, height a ≤ height l.profile.src ∧ height l.profile.dst ≤ height b) ∧
    w.Pairwise (fun l l' => height l.profile.dst ≤ height l'.profile.src) := by
  induction w generalizing a with
  | nil =>
    rw [show a = b from h]
    simp
  | cons l w ih =>
    obtain ⟨le', inside, ord⟩ := ih h.2
    rw [show a = l.profile.src from h.1]
    refine ⟨(rise_letter hx l).trans le', ?_, List.pairwise_cons.mpr
      ⟨fun _ m => (inside _ m).1, ord⟩⟩
    intro l' m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨le_rfl, le'⟩
    · exact ⟨(rise_letter hx l).trans (inside _ m).1, (inside _ m).2⟩

variable (t : Expr x d) (hx : IncreasingCtx x) (hd : Increasing d)

private lemma fits_word (f : Edge d) (l) (m : l ∈ t.word f) {i e}
    (h : l.sym = .var i e) :
    extent (hx i) e ≤ extent hd f := by
  have hh := (rise_runs hx (t.word f) (t.spans f).runs).2.1 l m
  rw [show l.profile = arc e from congrArg Symbol.profile h] at hh
  constructor
  · rw [extent_a, extent_a]; exact hh.1
  · rw [extent_b, extent_b]; exact hh.2

private lemma fits_occurrence (i hi e) :
    extent (hx i) e ≤ extent hd (occurrence t i hi e).1 :=
  fits_word t hx hd _ _ (List.get_mem _ (occurrence t i hi e).2) (occurrence_sym hi e)

private def edgeProfiles : EdgeProfiles t :=
  fun i hi e => CutInterval.sub (fits_occurrence t hx hd i hi e)

private lemma on_word (f : Edge d) (l) (m : l ∈ t.word f) {i e} (hi)
    (h : l.sym = .var i e) :
    edgeProfiles t hx hd i hi e = CutInterval.sub (fits_word t hx hd f l m h) := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp m
  have e : (occurrence t i hi e).1 = f :=
    congrArg Sigma.fst (occurrence_eq (t := t) (o := ⟨f, j⟩) hi h)
  subst f
  rfl

private lemma timely : (edgeProfiles t hx hd).Ordered := by
  intro f
  refine (rise_runs hx (t.word f) (t.spans f).runs).2.2.imp_of_mem ?_
  intro l l' m m' g i hi e i' hi' e' h h'
  rw [on_word t hx hd f l m hi h, on_word t hx hd f l' m' hi' h',
    CutInterval.sub_before, extent_a, extent_b]
  rw [show l.profile = arc e from congrArg Symbol.profile h,
    show l'.profile = arc e' from congrArg Symbol.profile h'] at g
  exact g

private lemma secure : (edgeProfiles t hx hd).PreservesEndScales anchors := by
  intro f l m i hi e h b k
  rw [on_word t hx hd f l m hi h, ← extent_width (hx i), ← extent_width hd]
  exact CutInterval.sub_fixesEnd_anchor _ _ (extent_anchor _ _ _ k)

def layout : Schedule anchors t :=
  .ofTimetable (clear t) (edgeProfiles t hx hd) (timely t hx hd) (secure t hx hd)

lemma absolute (i hi e) :
    (extent hd (((layout t hx hd).edgeLayout i hi).dest e)).strip *
      ((layout t hx hd).edgeLayout i hi).profiles e =
    (extent (hx i) e).strip :=
  CutInterval.strip_sub (fits_occurrence t hx hd i hi e)

lemma layout_eq (a : Schedule anchors t)
    (ha : ∀ i hi e,
      (extent hd ((a.edgeLayout i hi).dest e)).strip * (a.edgeLayout i hi).profiles e =
      (extent (hx i) e).strip) :
    layout t hx hd = a := by
  apply Schedule.ext_time
  funext i hi e
  apply CutInterval.sub_eq (fits_occurrence t hx hd i hi e)
  rw [← a.dest]
  exact ha i hi e

lemma layout_var (i : x.Pos) :
    layout (Expr.var x i) hx (hx i) = .var .. := by
  apply layout_eq
  intro j hj e
  cases show j = i from Finset.mem_singleton.mp hj
  rw [Schedule.var_edgeLayout]
  exact mul_one _

lemma layout_sub (hy : IncreasingCtx y) (f : ∀ i, Expr y (x.color i)) (hf) :
    layout (t.sub f hf) hy hd =
      (layout t hx hd).sub (fun i => layout (f i) hy (hx i)) hf := by
  apply layout_eq
  intro j hj e
  obtain ⟨i, h, k⟩ := Finset.mem_biUnion.mp hj
  rw [Schedule.sub_edgeLayout _ _ _ _ _ i h k]
  simp only [EdgeLayout.trans, ← mul_assoc]
  rw [absolute t hx hd]
  exact absolute (f i) hy (hx i) j k e

end

end OAI.Geometry.Skein.SeamGrammar.HeightDiagram

namespace OAI.Geometry.Skein.SeamGrammar.HeightDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Manifold.Gluing Manifold.Cutting
open CollaredCut

open EnhancedSewing Collar
open SeamAction (incidenceDiagram incidenceDiagramMarkingAssignment)

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}
  {σ : EnhancedSewing.Seam w Y}

abbrev Map (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) := Band → SurfacePoints h Y

def assign (φ : Map h Y) : heightGrammar.Change (incidenceDiagram h Y) where
  node := φ
  mark k := Empty.elim k
  closed _ := trivial

def nullLabeling (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) :
    Labeling h Y heightGrammar where
  label _ := 0
  markedTerm k := Empty.elim k

variable (s : σ.Split) (φ : Map h Y)

abbrev unlabeledRealization := s.realization (nullLabeling h Y)

abbrev labeledRealization := s.realization (incidenceDiagramMarkingAssignment h Y)

abbrev collar (d : Color) : CollaredRegion :=
  ((unlabeledRealization s).boundaryColor d).region

def labelsAt : (d : Color) → BoundaryData h (collar s d)
  | .arrow p q => intervalLabels (φ p) (φ q)
  | .bimodule p q => s.cutKeys (φ p) (φ q)
  | .join _ => σ.ambient.boundaryData

abbrev boundaryColorAt (d : Color) : BoundaryColor h :=
  ⟨collar s d, labelsAt s φ d⟩

lemma boundaryColorAt_eq (d : Color) :
    boundaryColorAt s φ d = (labeledRealization s).boundaryColor ((assign φ).color d) := by
  cases d <;> rfl

variable {c d : Color}

abbrev route (p : EdgeLayout anchors c d) : Embedding (collar s c) (collar s d) :=
  (unlabeledRealization s).embedding p

private lemma back_left (h' : (SingleSeam.anchorSystem _).Left ((assign φ).color c)) :
    anchors.Left c := by
  obtain ⟨e, h'⟩ := h'
  obtain ⟨e, rfl⟩ := ((assign φ).wordMap.edge c).surjective e
  exact ⟨e, ((SingleSeam.preservesAnchorsChange (assign φ)).anchor ..).mp h'⟩

lemma route_assign (p : EdgeLayout anchors c d) :
    HEq ((labeledRealization s).embedding (p.map (SingleSeam.preservesAnchorsChange (assign φ))))
      (route s p) := by
  cases c <;> cases d
  all_goals
    have h0 := (unlabeledRealization s).embedding_matches p
    exact heq_of_eq (((labeledRealization s).embedding_matches _).unique
      ⟨h0.core, h0.slot, fun l => h0.aux (back_left φ l)⟩)

end

end OAI.Geometry.Skein.SeamGrammar.HeightDiagram

namespace OAI.Geometry.Skein.SeamGrammar.HeightDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Manifold.Gluing Manifold.Cutting
open CollaredCut

open EnhancedSewing Collar
open SeamAction (incidenceDiagram incidenceDiagramMarkingAssignment)

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}
  {σ : EnhancedSewing.Seam w Y}

variable {s : σ.Split}

structure LabeledColor (s : σ.Split) (c : Color) where
  key : BoundaryData h (collar s c)
  increasing : Increasing c

variable {c d : Color} {x y z : TermContext Color}

abbrev LabeledColor.toColor (a : LabeledColor s c) : BoundaryColor h := ⟨_, a.key⟩

abbrev LabeledRow (s : σ.Split) (x : TermContext Color) := ∀ i, LabeledColor s (x.color i)

lemma tiled (a : LabeledRow s x) : IncreasingCtx x := fun i => (a i).increasing

abbrev colors (a : LabeledRow s x) : x.Pos → BoundaryColor h :=
  fun i => (a i).toColor

def RealizesTerm (a : LabeledRow s x) (b : LabeledColor s d) (t : Expr x d) : Prop :=
  ∃ r : ActivePlacement (fun i : t.used => colors a i) b.toColor,
    ∀ i, r.embeddings i = route s ((layout t (tiled a) b.increasing).edgeLayout i i.prop)

namespace RealizesTerm

variable {a : LabeledRow s x} {b : LabeledColor s d} {t : Expr x d}

def turn (l : RealizesTerm a b t) : ActivePlacement (fun i : t.used => colors a i) b.toColor :=
  l.choose

lemma turn_g (l : RealizesTerm a b t) (i) :
    l.turn.embeddings i = route s ((layout t (tiled a) b.increasing).edgeLayout i i.prop) :=
  l.choose_spec i

def placement (l : RealizesTerm a b t) : Placement (colors a) b.toColor := ⟨t.used, l.turn⟩

lemma placement_leg (l : RealizesTerm a b t) (i hi) :
    l.placement.leg (i := i) hi = route s ((layout t (tiled a) b.increasing).edgeLayout i hi) :=
  l.turn_g ⟨i, hi⟩

lemma produce (w : Placement (colors a) b.toColor)
    (e : w.used = t.used)
    (h : ∀ i hi hi', w.leg (i := i) hi = route s ((layout t (tiled a) b.increasing).edgeLayout i
          hi')) :
    ∃ l : RealizesTerm a b t, l.placement = w := by
  have l : RealizesTerm a b t := by
    cases w
    cases e
    exact ⟨_, fun i => h i i.prop i.prop⟩
  exact ⟨l, Placement.ext e.symm fun i hi hi' => (l.placement_leg i hi).trans (h i hi' hi).symm⟩

private lemma on_var (a : LabeledRow s x) (i) :
    ∃ l : RealizesTerm a (a i) (Expr.var x i), l.placement = Placement.var (colors a) i := by
  apply produce _ (Finset.coe_singleton i).symm
  intro j hj hj'
  cases show j = i from hj
  rw [layout_var, Schedule.var_edgeLayout]
  exact ((unlabeledRealization s).embedding_id _).symm

lemma var (a : LabeledRow s x) (i) : RealizesTerm a (a i) (Expr.var x i) :=
  (on_var a i).choose

lemma placement_var (a : LabeledRow s x) (i) : (var a i).placement = Placement.var (colors a) i :=
  (on_var a i).choose_spec

variable {u : LabeledRow s y} {f : ∀ i, Expr y (x.color i)}

private lemma on_sub (l : RealizesTerm a b t) (k : ∀ i, RealizesTerm u (a i) (f i)) (hf) :
    ∃ m : RealizesTerm u b (t.sub f hf), m.placement = l.placement.sub
      (fun i => (k i).placement) hf := by
  refine produce _ ?_ ?_
  · rw [Placement.used_sub]
    exact (Set.ext fun _ => Finset.mem_biUnion).symm
  intro j hj hj'
  obtain ⟨i, h, q⟩ := Finset.mem_biUnion.mp hj'
  rw [layout_sub t (tiled a), Schedule.sub_edgeLayout _ _ _ _ _ i h q]
  refine (l.placement.leg_sub _ hf (i := i) h (j := j) q).trans ?_
  rw [l.placement_leg, (k i).placement_leg]
  exact ((unlabeledRealization s).embedding_trans _ _).symm

lemma sub (l : RealizesTerm a b t) (k : ∀ i, RealizesTerm u (a i) (f i)) (hf) :
    RealizesTerm u b (t.sub f hf) :=
  (on_sub l k hf).choose

lemma placement_sub (l : RealizesTerm a b t) (k : ∀ i, RealizesTerm u (a i) (f i)) (hf) :
    (l.sub k hf).placement = l.placement.sub (fun i => (k i).placement) hf :=
  (on_sub l k hf).choose_spec

private lemma produce_heq {A : x.Pos → BoundaryColor h} {B : BoundaryColor h} (w : Placement A B)
    (ea : colors a = A) (eb : b.toColor = B)
    (e : w.used = t.used)
    (h : ∀ i hi hi', HEq (w.leg (i := i) hi) (route s ((layout t (tiled a) b.increasing).edgeLayout
            i hi'))) :
    ∃ l : RealizesTerm a b t, HEq l.placement w := by
  subst A B
  obtain ⟨l, eq⟩ := produce w e (fun i k r => eq_of_heq (h i k r))
  exact ⟨l, heq_of_eq eq⟩

lemma exists_realization (φ : Map h Y) (ha : ∀ i, (a i).key = labelsAt s φ _)
    (hb : b.key = labelsAt s φ _) :
    ∃ l : RealizesTerm a b t, HEq l.placement ((labeledRealization s).placement
      ((layout t (tiled a) b.increasing).map (SingleSeam.preservesAnchorsChange (assign φ)))) := by
  apply produce_heq
  · exact funext fun i =>
      (congrArg (BoundaryColor.mk _) (ha i)).trans (boundaryColorAt_eq s φ _)
  · exact (congrArg (BoundaryColor.mk _) hb).trans (boundaryColorAt_eq s φ _)
  · rfl
  · intro i _ _
    exact route_assign s φ _

end RealizesTerm

end

end OAI.Geometry.Skein.SeamGrammar.HeightDiagram

namespace OAI.Geometry.Skein.SeamGrammar.HeightDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Manifold.Gluing Manifold.Cutting
open CollaredCut

open EnhancedSewing Collar
open SeamAction (incidenceDiagram incidenceDiagramMarkingAssignment)

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}
  {σ : EnhancedSewing.Seam w Y}

open _root_.CategoryTheory

variable {s : σ.Split} {x y z : TermContext Color}

def RealizesMap (a : LabeledRow s x) (b : LabeledRow s y) (f : x ⟶ y) : Prop :=
  ∀ i, RealizesTerm a (b i) (f.term i)

abbrev laid (a : LabeledRow s x) : TermContext (GeometricColor h) :=
  ⟨x.len, fun i => ⟨(a i).toColor⟩⟩

namespace RealizesMap

variable {a : LabeledRow s x} {b : LabeledRow s y} {c : LabeledRow s z}
variable {f : x ⟶ y} {g : y ⟶ z}

lemma id (a : LabeledRow s x) : RealizesMap a a (𝟙 x) :=
  RealizesTerm.var a

lemma comp (lf : RealizesMap a b f) (lg : RealizesMap b c g) : RealizesMap a c (f ≫ g) :=
  fun i => (lg i).sub lf f.apart

def lift (lf : RealizesMap a b f) : laid a ⟶ laid b where
  term i := (lf i).placement.expression
  apart := (Placement.disjointUses_expression_iff (fun i => (lf i).placement)).mpr f.apart

lemma active (lf : RealizesMap a b f) (u : Active f) : Active lf.lift := by
  rw [TermContext.active_iff] at *
  intro j
  obtain ⟨i, h⟩ := u j
  use i
  change j ∈ (lf i).placement.expression.used
  rw [Placement.used_expression]
  exact h

lemma lift_id (a : LabeledRow s x) : (id a).lift = 𝟙 _ := by
  apply TermContext.hom_ext
  intro i
  exact (congrArg Placement.expression (RealizesTerm.placement_var a i)).trans
    (Placement.expression_var _ _)

lemma lift_comp (lf : RealizesMap a b f) (lg : RealizesMap b c g) :
    (lf.comp lg).lift = lf.lift ≫ lg.lift := by
  apply TermContext.hom_ext
  intro i
  exact (congrArg Placement.expression ((lg i).placement_sub lf f.apart)).trans
    (Placement.expression_sub _ _ _ lf.lift.apart)

lemma lift_congr {f' : x ⟶ y} (lf : RealizesMap a b f) (lf' : RealizesMap a b f')
    (h : f = f') : lf.lift = lf'.lift := by subst f'; rfl

end RealizesMap

def Follows (a : LabeledRow s x) (φ : Map h Y) : Prop :=
  ∀ i, (a i).key = labelsAt s φ (x.color i)

variable (s) in
abbrev interpret (φ : Map h Y) :=
  (assign φ).wordMap.rename.raw ⋙ s.cutLabeling.raw

namespace Follows
variable {a : LabeledRow s x} {b : LabeledRow s y} {φ : Map h Y}

lemma colors_eq (ha : Follows a φ) :
    colors a = ((interpret s φ).obj x).color := by
  funext i
  exact (congrArg (BoundaryColor.mk _) (ha i)).trans (boundaryColorAt_eq s φ _)

lemma erase_obj (ha : Follows a φ) :
    (erase h).raw.obj (laid a) = (interpret s φ).obj x :=
  congrArg (TermContext.mk _) ha.colors_eq

lemma realizesMap (ha : Follows a φ) (hb : Follows b φ) (f : x ⟶ y) :
    RealizesMap a b f :=
  fun i => (RealizesTerm.exists_realization φ ha (hb i)).choose

private lemma compare {i j : ℕ}
    {u u' : Fin i → BoundaryColor h} {v v' : Fin j → BoundaryColor h}
    (l : u = u') (r : v = v')
    (f : TermContext.mk _ u ⟶ TermContext.mk _ v) (g : TermContext.mk _ u' ⟶ TermContext.mk _ v')
    (e : ∀ i, HEq (f.term i) (g.term i)) :
    f ≫ eqToHom (by rw [r]) = eqToHom (by rw [l]) ≫ g := by
  subst u' v'
  have : f = g := TermContext.hom_ext fun i => eq_of_heq (e i)
  simp only [this, eqToHom_refl, Category.comp_id, Category.id_comp]

private lemma placement_cmp {ι : Type} [Finite ι] {u u' : ι → BoundaryColor h}
    {v v' : BoundaryColor h}
    (l : u = u') (r : v = v')
    {f : Placement u v} {g : Placement u' v'}
    (e : HEq f g) : HEq f.erase g.erase := by
  subst u' v'
  cases eq_of_heq e
  rfl

lemma erase_lift (ha : Follows a φ) (hb : Follows b φ) {f : x ⟶ y}
    (lf : RealizesMap a b f) :
    (erase h).raw.map lf.lift ≫ eqToHom hb.erase_obj =
      eqToHom ha.erase_obj ≫ (interpret s φ).map f := by
  apply compare ha.colors_eq hb.colors_eq
  intro i
  exact HEq.trans
    (placement_cmp ha.colors_eq (congrFun hb.colors_eq i) (RealizesTerm.exists_realization (t := f.term i) φ ha (hb i)).choose_spec)
    (heq_of_eq (s.erase_eq _ _))

end Follows

end

end OAI.Geometry.Skein.SeamGrammar.HeightDiagram

namespace OAI.Geometry.Skein.SeamGrammar.HeightDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Manifold.Gluing Manifold.Cutting
open CollaredCut

open EnhancedSewing Collar
open SeamAction (incidenceDiagram incidenceDiagramMarkingAssignment)

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}
  {σ : EnhancedSewing.Seam w Y}

open _root_.CategoryTheory SpatialAlgebra Opposite

abbrev place (h : PhaseMode) (P : Topology.Prism) :=
  (atPoint h (op P)).raw ⋙ ((realizeSpatial h).map (op P)).raw

abbrev stageShift (h : PhaseMode) :=
  IndexedSubstitution.indexedCat (ColorsOverPrism (allSignatures h))

abbrev fiberInclusion (h : PhaseMode) (P : Topology.Prism) :=
  Grothendieck.fiberInclusion (stageShift h) (op P)

lemma place_total (P : Topology.Prism) :
    place h P ⋙ fiberInclusion h P = Collar.constantFamily h (op P) ⋙ project h :=
  let e := (realizeSpatial h).change.totalMap_fiberInclusion (op P)
  congrArg ((atPoint h (op P)).raw ⋙ ·) e.symm

variable {s : σ.Split} {x y z : TermContext HeightDiagram.Color} {P Q : Topology.Prism}

structure RowFamily (s : σ.Split) (x : TermContext HeightDiagram.Color) (P : Topology.Prism) where
  rowAt : P → LabeledRow s x
  wide (i) : PiecewiseData (fun p => (rowAt p i).key)

def RowFamily.pull (a : RowFamily s x P) (r : Q ⟶ P) :
    RowFamily s x Q :=
  ⟨fun q => a.rowAt (r q), fun i => (a.wide i).reindex (Topology.Prism.piecewiseLinear _)⟩

abbrev RowFamily.context (a : RowFamily s x P) :
    TermContext (ColorsOverPrism (allSignatures h) (op P)) :=
  ⟨x.len, fun i => ⟨(collar s (x.color i)).chamber, fun p => (a.rowAt p i).toColor.background,
        fun _ => trivial,
    (a.wide i).background⟩⟩

abbrev constantFamily (P : Topology.Prism) (a : LabeledRow s x) : RowFamily s x P :=
  ⟨fun _ => a, fun _ => .const _⟩

abbrev FamilyMap (a : RowFamily s x P) (b : RowFamily s y P)
    (f : x ⟶ y) :=
  ∀ p, RealizesMap (a.rowAt p) (b.rowAt p) f

namespace FamilyMap
variable {a : RowFamily s x P} {b : RowFamily s y P} {c : RowFamily s z P}
    {f : x ⟶ y} {g : y ⟶ z}

lemma id (a : RowFamily s x P) : FamilyMap a a (𝟙 x) := fun _ => RealizesMap.id _

lemma comp (l : FamilyMap a b f) (k : FamilyMap b c g) :
    FamilyMap a c (f ≫ g) := fun p => (l p).comp (k p)

abbrev action (l : FamilyMap a b f) (i : y.Pos) (p : P) :=
  (l p i).turn

def operationAt (l : FamilyMap a b f) (i : y.Pos) :
    Operation a.context.color (b.context.color i) :=
  ⟨(f.term i).used, plainOperationFamily (fun p => (l.action i p).op) (by
    refine opPP _ (fun j => a.wide _) (b.wide _) (fun j => ?_)
    unfold action
    simp only [RealizesTerm.turn_g]
    exact .const (route s ((layout (f.term i) (tiled (a.rowAt P.point))
      (b.rowAt P.point i).increasing).edgeLayout j j.prop)))⟩

def showAt (l : FamilyMap a b f) : a.context ⟶ b.context where
  term := l.operationAt
  apart := f.apart

lemma active (l : FamilyMap a b f) (u : Active f) : Active l.showAt := by
  rw [TermContext.active_iff] at *
  exact u

lemma evaluate (l : FamilyMap a b f) (p : P) (Q : Topology.Prism) :
    ((stageShift h).act (Topology.Prism.const Q p).op).map l.showAt =
      (place h Q).map (l p).lift := by
  apply TermContext.hom_ext
  intro i
  exact (Placement.expression_operation Q (l p i).placement).symm

lemma show_constantFamily {a : LabeledRow s x} {b : LabeledRow s y} (lf : RealizesMap a b f)
    (P : Topology.Prism) :
    showAt (a := HeightDiagram.constantFamily P a) (b := HeightDiagram.constantFamily P b)
      (fun _ => lf) =
      (place h P).map lf.lift :=
  evaluate (a := HeightDiagram.constantFamily P a) (b := HeightDiagram.constantFamily P b)
    (fun _ => lf) P.point P

private lemma operation_ext_constPullback
    {ι : Type} {d : ι → ColorsOverPrism (allSignatures h) (op P)}
      {e : ColorsOverPrism (allSignatures h) (op P)}
    (u v : Operation d e)
    (h : ∀ p, u.pull (Topology.Prism.const P p) = v.pull (Topology.Prism.const P p)) :
    u = v := by
  have : u.used = v.used := by have k := congrArg Operation.used (h P.point); exact k
  obtain ⟨u, a⟩ := u
  obtain ⟨v, b⟩ := v
  cases this
  apply congrArg (Operation.mk u)
  apply OperationFamily.ext _ (funext fun _ => funext fun _ => Unit.ext ..)
  intro p
  have k := eq_of_heq (Operation.mk.inj (h p)).2
  have r := congrArg (fun m => OperationFamily.op m P.point) k
  exact r

private lemma ext_stage
    {d e : TermContext (ColorsOverPrism (allSignatures h) (op P))} (u v : d ⟶ e)
    (uEq : ∀ p, ((stageShift h).act (Topology.Prism.const P p).op).map u =
      ((stageShift h).act (Topology.Prism.const P p).op).map v) :
    u = v := by
  apply TermContext.hom_ext
  intro i
  apply operation_ext_constPullback
  intro p
  let g := (stageShift h).act (Topology.Prism.const P p).op
  have r := congrArg (fun m : g.obj d ⟶ g.obj e => m.term i) (uEq p)
  exact r

lemma show_id (a : RowFamily s x P) :
    (id a).showAt = 𝟙 _ := by
  apply ext_stage
  intro p
  rw [evaluate, RealizesMap.lift_id]
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

lemma show_comp (l : FamilyMap a b f) (k : FamilyMap b c g) :
    (l.comp k).showAt = l.showAt ≫ k.showAt := by
  apply ext_stage
  intro p
  rw [evaluate, Functor.map_comp, evaluate, evaluate, ← Functor.map_comp]
  exact congrArg _ ((l p).lift_comp (k p))

lemma show_congr {f' : x ⟶ y} (l : FamilyMap a b f) (l' : FamilyMap a b f')
    (e : f = f') : l.showAt = l'.showAt := by subst f'; rfl

end FamilyMap

end

end OAI.Geometry.Skein.SeamGrammar.HeightDiagram
