import OAI.Geometry.Skein.Collar.BinaryExpressions
import OAI.Geometry.Skein.Collar.UnaryExpressions
import OAI.Geometry.Skein.SeamGrammar.WordEvaluation

/-!
The gaps between scheduled letters determine the support of unary and binary operations at their
endpoints.
-/

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar TangleCategory EnhancedSewing Collar
  PhasedTangle FramedFamily
open Manifold.Gluing Manifold.Cutting

universe u
variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {a b w : BoundaryColor h}
  {ι : Type}

structure GapLabels {zs : ι → BoundaryColor h} (f : Expression zs w)
    (slot : Y.X × Band → w.region.chamber.inside.X) (p : PhasedPoints h Y.toOpenManifold)
      (t : Band) : Prop where
  localDiffeo (y) : LocalDiffeoAt (Y.toOpenManifold.prod openBand) w.region.chamber.inside.toOpenManifold slot (y, t)
  read (u y) :
    gaugePull (Y.toOpenManifold.prod openBand) slot 1 (f.actOnField u) (y, t) =
    gaugePull (Y.toOpenManifold.prod openBand) Prod.fst 1 (labelField p) (y, t)

namespace GapLabels

variable {slot : Y.X × Band → w.region.chamber.inside.X} {p : PhasedPoints h Y.toOpenManifold}
  {t : Band}

lemma retag [Finite ι] {xs xs' : ι → BoundaryColor h} {f : Collar.Placement xs w}
    (h : GapLabels f.expression slot p t) (e : ∀ i, xs i = xs' i) :
    GapLabels (f.retag e).expression slot p t := by cases funext e; exact h

lemma support {zs : ι → BoundaryColor h} {f : Expression zs w}
    (h : GapLabels f slot p t) (u y) :
    slot (y, t) ∈ TangleCategory.support (f.actOnField u).frame ↔ y ∈ p.points.sites := by
  have e : pullFrame (Y.toOpenManifold.prod openBand) slot (f.actOnField u).frame (y, t) =
      pullFrame (Y.toOpenManifold.prod openBand) Prod.fst p.points.w (y, t) :=
    congrArg Fiber.frame (h.read u y)
  rw [← (h.localDiffeo y).same e]
  change _ ↔ y ∈ (p.points.sites : Set Y.X)
  rw [← spot_support]
  exact not_congr (cancel_d (b' := 0) (by
    rw [d_fst]; exact fun x => ⟨(x, 0), rfl⟩))

lemma uno_field {f : UnaryExpression a w} (h : GapLabels f.expression slot p t)
    (x : EnhancedSewing.PhasedTangle a.site) (y) :
    gaugePull (Y.toOpenManifold.prod openBand) slot 1 (decoratedTangle (f.uno.obj x)).field (y, t) =
    gaugePull (Y.toOpenManifold.prod openBand) Prod.fst 1 (labelField p) (y, t) := by
  rw [f.uno_act x (Fin.cases (decoratedTangle x).field (fun i => Fin.elim0 i)) rfl]
  exact h.read ..

lemma two_field {f : BinaryExpression a b w} (h : GapLabels f.expression slot p t)
    (x : EnhancedSewing.PhasedTangle a.site) (m : EnhancedSewing.PhasedTangle b.site) (y) :
    gaugePull (Y.toOpenManifold.prod openBand) slot 1 (decoratedTangle (f.two.obj x m)).field
      (y, t) =
    gaugePull (Y.toOpenManifold.prod openBand) Prod.fst 1 (labelField p) (y, t) := by
  rw [f.two_act x m (BinaryExpression.includePair (decoratedTangle x).field
        (decoratedTangle m).field) rfl rfl]
  exact h.read ..

lemma uno_supp {f : UnaryExpression a w} (h : GapLabels f.expression slot p t) (x y) :
    slot (y, t) ∈ TangleCategory.support (f.uno.underlying.obj x).w ↔ y ∈ p.points.sites := by
  rw [f.uno_raw x (Fin.cases (makeField x.w 1) (fun i => Fin.elim0 i)) rfl]
  exact h.support ..

lemma two_supp {f : BinaryExpression a b w} (h : GapLabels f.expression slot p t) (x m y) :
    slot (y, t) ∈ TangleCategory.support (f.two.underlying.obj x m).w ↔ y ∈ p.points.sites := by
  rw [f.two_raw x m (BinaryExpression.includePair (makeField x.w 1) (makeField m.w 1)) rfl rfl]
  exact h.support ..

end GapLabels

variable {C : Type u} [WordGrammar C] {r : AnchorSystem C} {c : C} {x : TermContext C}
variable {e : Expr x c}

lemma Realization.labels_at_gaps (G : Realization r h) (k : Schedule r e)
    (f : Edge c) (t : Band) (n : ℕ) (hg : k.gap f t n)
    (p : PhasedPoints h G.Y.toOpenManifold) (he : G.vertexField (gapVertex e f n) = labelField p) :
    GapLabels (G.placement k).format.expression (G.port f).slot p t := by
  apply GapLabels.retag
  refine ⟨fun y => ((G.colorModel c).positive f).regular _, ?_⟩
  intro u y
  rw [G.look_gap k f t n hg y u, he]

end

end OAI.Geometry.Skein.SeamGrammar
