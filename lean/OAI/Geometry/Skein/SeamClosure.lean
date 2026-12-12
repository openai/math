import OAI.Geometry.Skein.SeamGrammar.GapLabels
import OAI.Geometry.Skein.SeamGrammar.Stacking
import OAI.Geometry.Skein.SingleSeamExcision

/-!
Closing a cut chamber defines a unary operation whose restriction recovers the prescribed diagram on
the cut pieces.
-/

namespace OAI.Geometry.Skein.EnhancedSewing.Seam.Split

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing Collar SeamGrammar
open _root_.CategoryTheory OAI.CategoryTheory.DG
open Set Function

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {w : PhasedSite h}
  {σ : EnhancedSewing.Seam w Y} (c : σ.Split)

universe u
variable {s : CategoryTheory.DG.Seam.{u}}

open OAI.CategoryTheory.DG.Seam OAI.CategoryTheory.DG.Seam.Color SeamGrammar.SingleSeam SeamAction

variable (a : Labeling h Y s)
  {x : TermContext s.Color} {d : s.Color}
  {g : ActiveCat.mk x ⟶ ActiveCat.mk ctx⟦d⟧}

abbrev render (k : Schedule (anchorSystem s) (expr g)) :=
  ((c.realization a).placement k).format

theorem render_mem (k : Schedule (anchorSystem s) (expr g)) (i) :
    i ∈ (c.render a k).used := expr_used g i

theorem map_render (k : Schedule (anchorSystem s) (expr g)) :
    (c.rename a).functor.map g.underlying =
      termArrow (x := (x.post (c.color a)).normalize) (c := c.color a d) (c.render a k).erase := by
  rw [← show termArrow (x := x) (c := d) (expr g) = g.underlying from (termArrow_eq ..).mpr rfl]
  exact (c.realization a).map_schedule (c.values a) k

abbrev fullClose (p : s.Node) (k : s.Closed) : Schedule (anchorSystem s) (expr (Seam.close p k)) :=
  SingleSeam.close p k halfProfile halfProfile_fixesEnd halfProfile_before

private lemma full_close_leg (p : s.Node) (k : s.Closed) :
    ((c.render a (fullClose p k)).leg (c.render_mem a _ (0 : Fin 1))).ambient.f = c.join.f :=
  (c.gluesProfiles_pass a ((fullClose p k).edgeLayout 0 (expr_used ..))).unique c.gluesProfiles_join

variable (p : SurfacePoints h Y)

def realizeClose : Placement ctx⟦c.cutColor p p⟧.color σ.ambient :=
  c.render (incidenceDiagramMarkingAssignment h Y) (fullClose (s := incidenceDiagram h Y) p trivial)

lemma realizeClose_mem (i) : i ∈ (c.realizeClose p).used :=
  c.render_mem ..

lemma realizeClose_leg :
    ((c.realizeClose p).leg (c.realizeClose_mem p (0 : Fin 1))).ambient.f = c.join.f :=
  c.full_close_leg (incidenceDiagramMarkingAssignment h Y) p trivial

lemma eq_realizeClose {t : Placement ctx⟦c.cutColor p p⟧.color σ.ambient}
    {m : (0 : Fin 1) ∈ t.used}
    (f : (t.leg m).ambient.f = c.join.f) :
    t = c.realizeClose p := by
  apply Placement.ext
  · ext i
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact iff_of_true m (c.realizeClose_mem ..)
  · intro i _ _
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact Embedding.ext (f.trans (c.realizeClose_leg p).symm)

lemma realizeClose_eq (p : s.Node) (k : s.Closed) :
    c.realizeClose (a.label p) = c.render a (fullClose p k) :=
  (c.eq_realizeClose _ (c.full_close_leg a p k)).symm

lemma map_close (p : s.Node) (k : s.Closed) :
    (c.rename a).functor.map (Seam.close p k).underlying =
      termArrow (x := ctx⟦c.cutColor (a.label p) (a.label p)⟧) (c := σ.ambient)
        (c.realizeClose (a.label p)).erase := by
  rw [c.realizeClose_eq a p k]
  exact c.map_render ..

def closeOperation : UnaryExpression (c.cutColor p p) σ.ambient :=
  ⟨(c.realizeClose p).expression, (c.realizeClose p).used_expression.trans
    (eq_univ_of_forall (c.realizeClose_mem p))⟩

lemma closeOperation_leg :
    (c.closeOperation p).uno.embedding.f = c.join.f := by
  rw [(c.closeOperation p).uno_e _ ((c.realizeClose p).has (c.realizeClose_mem p _))]
  exact c.realizeClose_leg p

lemma closeOperation_read :
    GapLabels (c.closeOperation p).expression σ.narrowBand p 0 := by
  apply (c.realization (incidenceDiagramMarkingAssignment h Y)).labels_at_gaps
    (fullClose (s := incidenceDiagram h Y) p trivial) () 0 1 _ p rfl
  refine ⟨fun _ => ?_, fun _ => ?_, rfl⟩
  · change halfProfile false 1 ≤ 0; norm_num [halfProfile_apply, endpoint]
  · change 0 ≤ halfProfile true (-1); norm_num [halfProfile_apply, endpoint]

end

end OAI.Geometry.Skein.EnhancedSewing.Seam.Split

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing Collar SeamGrammar
open _root_.CategoryTheory OAI.CategoryTheory.DG
open Set Function

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {w : PhasedSite h}
  {σ : EnhancedSewing.Seam w Y} (c : σ.Split)

universe u
variable {s : CategoryTheory.DG.Seam.{u}}

open OAI.CategoryTheory.DG.Seam.Color SeamAction

/-- Compression strips in the slots (identity at the other). -/
def SeamGrammar.SideAttachment.profiles : {b : Bool} → SideAttachment b → Bool → CollarProfile
  | true, s, i => cond i s.profile 1
  | false, s, i => cond i 1 s.profile

lemma SeamGrammar.SideAttachment.profiles_self {b} (u : SideAttachment b) :
    u.profiles b = u.profile := by
  cases b <;> rfl

lemma SeamGrammar.SideAttachment.profiles_opposite {b} (u : SideAttachment b) :
    u.profiles (!b) = 1 := by
  cases b <;> rfl

namespace EnhancedSewing.Seam.Split

structure InsertsCylinder {b : Bool} (u : SideAttachment b)
    (f : Y.X × Band → c.cutPiece.inside.X)
    (g : c.cutPiece.inside.X → c.cutPiece.inside.X) : Prop where
  slot_eq_reparametrized : f = c.slot b ∘ Prod.map id u.intervalProfile.bandMap
  reparametrization : c.Reparametrizes g u.profiles

lemma InsertsCylinder.fixes {c : σ.Split} {b} {u : SideAttachment b} {f g}
    (h : c.InsertsCylinder u f g) :
    EqOn g id (range (c.slot b))ᶜ :=
  h.reparametrization.fixes u.profiles_opposite

end EnhancedSewing.Seam.Split

namespace Collar.Placement

structure Both {x y z : BoundaryColor h}
    (t : Placement ctx⟦x, y⟧.color z)
    (R : (x.region.chamber.inside.X → z.region.chamber.inside.X) →
         (y.region.chamber.inside.X → z.region.chamber.inside.X) → Prop) : Prop where
  mem (i) : i ∈ t.used
  legs : R ((t.leg (mem (0 : Fin 2))).ambient.f) ((t.leg (mem (1 : Fin 2))).ambient.f)

namespace Both

variable {x y z : BoundaryColor h} {t t' : Placement ctx⟦x, y⟧.color z}
    {R : (x.region.chamber.inside.X → z.region.chamber.inside.X) →
         (y.region.chamber.inside.X → z.region.chamber.inside.X) → Prop}
    (hh : t.Both R)

include hh

theorem used : t.used = univ := eq_univ_of_forall hh.mem

theorem equal (h' : t'.Both R)
    (u : ∀ {f g f' g'}, R f g → R f' g' → f = f' ∧ g = g') : t = t' := by
  apply Placement.ext (hh.used.trans h'.used.symm)
  obtain ⟨l, r⟩ := u hh.legs h'.legs
  intro i hi hi'; fin_cases i
  · exact Embedding.ext l
  · exact Embedding.ext r

def unaryExpression : BinaryExpression x y z :=
  ⟨t.expression, t.used_expression.trans hh.used⟩

lemma two : R hh.unaryExpression.two.leftEmbedding.f hh.unaryExpression.two.rightEmbedding.f := by
  rw [hh.unaryExpression.two_l _ (t.has (hh.mem (0 : Fin 2))),
      hh.unaryExpression.two_r _ (t.has (hh.mem (1 : Fin 2)))]
  exact hh.legs

end Both
end Collar.Placement

namespace EnhancedSewing.Seam.Split

theorem InsertsCylinder.unique {b} {u : SideAttachment b} {f g f' g'}
    (h : c.InsertsCylinder u f g) (h' : c.InsertsCylinder u f' g') :
    f = f' ∧ g = g' :=
  ⟨h.slot_eq_reparametrized.trans h'.slot_eq_reparametrized.symm, h.reparametrization.unique h'.reparametrization⟩

variable (a : Labeling h Y s)

section
variable (p q r : SurfacePoints h Y) (u : SideAttachment true)

def realizeLeft :
    Placement ctx⟦intervalColor p q, c.cutColor q r⟧.color (c.cutColor p r) :=
  c.render (incidenceDiagramMarkingAssignment h Y) (@SingleSeam.left (incidenceDiagram h Y) p q r u)

lemma render_left (p q r : s.Node) :
    (c.render a (SingleSeam.left p q r u)).Both (c.InsertsCylinder u) := by
  let k := SingleSeam.left p q r u
  refine ⟨c.render_mem a k, ?_, c.reparametrizes_pass a (k.edgeLayout (1 : Fin 2) (expr_used ..))⟩
  have : (k.edgeLayout (0 : Fin 2) (expr_used ..)).dest () = true :=
    k.routed (L := .var 0 ()) 0 (expr_used ..) () true List.mem_cons_self rfl
  exact (c.place_cylinder a (k.edgeLayout (0 : Fin 2) (expr_used ..))).trans (by rw [this]; rfl)

lemma realizeLeft_both : (c.realizeLeft p q r u).Both (c.InsertsCylinder u) :=
  c.render_left (incidenceDiagramMarkingAssignment h Y) u p q r

lemma realizeLeft_eq (p q r : s.Node) :
    c.realizeLeft (a.label p) (a.label q) (a.label r) u =
      c.render a (SingleSeam.left p q r u) :=
  (c.realizeLeft_both ..).equal (c.render_left ..) (InsertsCylinder.unique c)

lemma map_left (p q r : s.Node) :
    (c.rename a).functor.map (Seam.left p q r).underlying =
      termArrow (x := ctx⟦intervalColor (a.label p) (a.label q),
          c.cutColor (a.label q) (a.label r)⟧)
        (c := c.cutColor (a.label p) (a.label r))
        (c.realizeLeft (a.label p) (a.label q) (a.label r) u).erase := by
  rw [c.realizeLeft_eq a]
  exact c.map_render ..

def leftOperation := (c.realizeLeft_both p q r u).unaryExpression

lemma leftOperation_insertsCylinder :
    c.InsertsCylinder u (c.leftOperation p q r u).two.leftEmbedding.f
      (c.leftOperation p q r u).two.rightEmbedding.f :=
  (c.realizeLeft_both ..).two

lemma leftOperation_read (t : Band) (l : u.intervalProfile 1 ≤ t.val)
    (r' : t.val ≤ u.profile (-1)) :
    GapLabels (c.leftOperation p q r u).expression (c.slot true) q t := by
  apply (c.realization (incidenceDiagramMarkingAssignment h Y)).labels_at_gaps
    (@SingleSeam.left (incidenceDiagram h Y) p q r u) true t 1 _ q rfl
  exact ⟨fun _ => l, fun _ => r', rfl⟩

end

variable (p q r : SurfacePoints h Y) (u : SideAttachment false)

def realizeRight :
    Placement ctx⟦intervalColor q r, c.cutColor p q⟧.color (c.cutColor p r) :=
  c.render (incidenceDiagramMarkingAssignment h Y) (@SingleSeam.right (incidenceDiagram h Y) p q r
      u)

lemma render_right (p q r : s.Node) :
    (c.render a (SingleSeam.right p q r u)).Both (c.InsertsCylinder u) := by
  let k := SingleSeam.right p q r u
  refine ⟨c.render_mem a k, ?_, c.reparametrizes_pass a (k.edgeLayout (1 : Fin 2) (expr_used ..))⟩
  have : (k.edgeLayout (0 : Fin 2) (expr_used ..)).dest () = false :=
    k.routed (L := .var 0 ()) 0 (expr_used ..) () false (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  exact (c.place_cylinder a (k.edgeLayout (0 : Fin 2) (expr_used ..))).trans (by rw [this]; rfl)

lemma realizeRight_both : (c.realizeRight p q r u).Both (c.InsertsCylinder u) :=
  c.render_right (incidenceDiagramMarkingAssignment h Y) u p q r

lemma realizeRight_eq (p q r : s.Node) :
    c.realizeRight (a.label p) (a.label q) (a.label r) u =
      c.render a (SingleSeam.right p q r u) :=
  (c.realizeRight_both ..).equal (c.render_right ..) (InsertsCylinder.unique c)

lemma map_right (p q r : s.Node) :
    (c.rename a).functor.map (Seam.right p q r).underlying =
      termArrow (x := ctx⟦intervalColor (a.label q) (a.label r),
          c.cutColor (a.label p) (a.label q)⟧)
        (c := c.cutColor (a.label p) (a.label r))
        (c.realizeRight (a.label p) (a.label q) (a.label r) u).erase := by
  rw [c.realizeRight_eq a]
  exact c.map_render ..

def rightOperation := (c.realizeRight_both p q r u).unaryExpression

lemma rightOperation_insertsCylinder :
    c.InsertsCylinder u (c.rightOperation p q r u).two.leftEmbedding.f
      (c.rightOperation p q r u).two.rightEmbedding.f :=
  (c.realizeRight_both ..).two

lemma rightOperation_read (t : Band) (l : u.profile 1 ≤ t.val)
    (r' : t.val ≤ u.intervalProfile (-1)) :
    GapLabels (c.rightOperation p q r u).expression (c.slot false) q t := by
  apply (c.realization (incidenceDiagramMarkingAssignment h Y)).labels_at_gaps
    (@SingleSeam.right (incidenceDiagram h Y) p q r u) false t 1 _ q rfl
  exact ⟨fun _ => l, fun _ => r', rfl⟩

end EnhancedSewing.Seam.Split

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.EnhancedSewing.Seam.Split

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing Collar SeamGrammar
open _root_.CategoryTheory OAI.CategoryTheory.DG
open Set Function

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {w : PhasedSite h}
  {σ : EnhancedSewing.Seam w Y} (c : σ.Split)

universe u
variable {s : CategoryTheory.DG.Seam.{u}}

open OAI.CategoryTheory.DG.Seam.Color SeamAction

structure ClosesWithCylinder (u : ClosingLayout)
    (f : Y.X × Band → w.piece.inside.X)
    (g : c.cutPiece.inside.X → w.piece.inside.X) : Prop where
  narrowBand_reparam : f = σ.narrowBand ∘ Prod.map id u.intervalProfile.bandMap
  reparametrization : c.GluesProfiles g u.profiles

lemma ClosesWithCylinder.unique {u : ClosingLayout} {f g f' g'}
    (h : c.ClosesWithCylinder u f g) (h' : c.ClosesWithCylinder u f' g') :
    f = f' ∧ g = g' :=
  ⟨h.narrowBand_reparam.trans h'.narrowBand_reparam.symm, h.reparametrization.unique h'.reparametrization⟩

variable (a : Labeling h Y s) (p q : SurfacePoints h Y) (u : ClosingLayout)

def realizeClip :
    Placement ctx⟦intervalColor p q, c.cutColor q p⟧.color σ.ambient :=
  c.render (incidenceDiagramMarkingAssignment h Y) (@SingleSeam.closingLayout
      (incidenceDiagram h Y) p q trivial u)

lemma render_clip (p q : s.Node) (e : s.Closed) :
    (c.render a (SingleSeam.closingLayout p q e u)).Both (c.ClosesWithCylinder u) :=
  let k := SingleSeam.closingLayout p q e u
  ⟨c.render_mem a k,
   c.embed_cylinder a (k.edgeLayout (0 : Fin 2) (expr_used ..)),
   c.gluesProfiles_pass a (k.edgeLayout (1 : Fin 2) (expr_used ..))⟩

lemma realizeClip_both : (c.realizeClip p q u).Both (c.ClosesWithCylinder u) :=
  c.render_clip (incidenceDiagramMarkingAssignment h Y) u p q trivial

lemma realizeClip_eq (p q : s.Node) (e : s.Closed) :
    c.realizeClip (a.label p) (a.label q) u = c.render a (SingleSeam.closingLayout p q e u) :=
  (c.realizeClip_both ..).equal (c.render_clip ..) (ClosesWithCylinder.unique c)

lemma map_clip (p q : s.Node) (e : s.Closed) :
    (c.rename a).functor.map (Seam.left p q p ≫ Seam.close p e).underlying =
      termArrow (x := ctx⟦intervalColor (a.label p) (a.label q), c.cutColor (a.label q)
          (a.label p)⟧) (c := σ.ambient)
        (c.realizeClip (a.label p) (a.label q) u).erase := by
  rw [c.realizeClip_eq a u p q e]
  exact c.map_render ..

def clipOperation := (c.realizeClip_both p q u).unaryExpression

lemma clipOperation_respectsRelations :
    c.ClosesWithCylinder u (c.clipOperation p q u).two.leftEmbedding.f
      (c.clipOperation p q u).two.rightEmbedding.f :=
  (c.realizeClip_both ..).two

end

end OAI.Geometry.Skein.EnhancedSewing.Seam.Split
