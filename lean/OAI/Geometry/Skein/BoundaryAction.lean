import OAI.Geometry.Skein.BoundaryAction.CollarFilter
import OAI.Geometry.Skein.CylinderMovie.GradedEvaluation
import OAI.Geometry.Skein.EnhancedSewing.Excision
import OAI.Geometry.Skein.FramedOverlays

/-!
Inserting a movie into a collar acts on a filling. Evaluation along a cut must respect the actions
on both sides.
-/

/-! ## Sheets for wall action -/

namespace OAI.Geometry.Skein.BoundaryAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open EnhancedSewing hiding chargeDifference
open FramedFamily hiding derivAt
open BallGerm CylinderMovie PhasedTangle Skein TangleCategory

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}

abbrev Interior (W : Manifold.Collars.CompactPiece 3) := W.toCollaredPiece.inside

abbrev BoundaryChamber (W : Manifold.Collars.CompactPiece 3) :=
  W.toCollaredPiece.orientedBoundary.withoutBoundary

abbrev stripLook (A : Field (Inner W.toCollaredPiece)) :=
  gaugePull (CollarDomain W.toCollaredPiece) W.toCollaredPiece.body.innerCollar 1 A

abbrev wallLook (d : OpenUnit) (A : Field (Inner W.toCollaredPiece)) :=
  gaugePull (CollarDomain W.toCollaredPiece) (reversedCollar W d) 1 A

abbrev productBoundary (x : EnhancedSewing.PhasedTangle (boundarySite h W)) :=
  still (decoratedTangle x)

abbrev UnrestrictedSheet (K : BallOperations) (W : Manifold.Collars.CompactPiece 3) :=
  GermDiagram K (Interior W)

variable {x y z : EnhancedSewing.PhasedTangle (boundarySite h W)}

lemma nearBoundary_eq : startFilter = inwardGerm :=
  Filter.ext fun _ => eventually_startFilter.trans inwardGerm_iff.symm

scoped instance : NeBot startFilter := by rw [nearBoundary_eq]; exact inferInstanceAs (NeBot (atBot : Filter OpenUnit))

lemma eventually_nearBoundary_down {p : OpenUnit → Prop} (h : ∀ᶠ t in startFilter, p t) :
    ∀ᶠ d in startFilter, ∀ t ≤ d, p t := by
  rw [nearBoundary_eq] at *
  exact inwardGerm_down h

lemma eventually_edge_iff {n} {M : Manifold.Collars.CollaredPiece n}
    {p : M.bd.X × OpenUnit → Prop} :
    (∀ᶠ z in nearBoundary M, p z) ↔ ∀ᶠ t in startFilter, ∀ x, p (x, t) :=
  ⟨fun ⟨d, h⟩ => eventually_startFilter.mpr ⟨d, fun t ht x => h (x, t) ht⟩, fun h =>
    let ⟨d, hd⟩ := eventually_startFilter.mp h; ⟨d, fun z hz => hd z.2 hz z.1⟩⟩

lemma atInfinity_compactPiece {n} (W : Manifold.Collars.CompactPiece n) : atInfinity W.toCollaredPiece = ⊥ := by
  have : CompactSpace W.toCollaredPiece.X := W.cell.compact
  simp [atInfinity]

lemma eventually_cocompact_iff_collar {n} (W : Manifold.Collars.CompactPiece n) {p : W.toCollaredPiece.inside.X →
      Prop} :
    (∀ᶠ x in cocompact _, p x) ↔
      ∀ᶠ d in startFilter, ∀ x, p (W.toCollaredPiece.body.innerCollar (x, d)) :=
  ⟨fun h => eventually_edge_iff.mp ((nearBoundary_tends W.toCollaredPiece).eventually h),
    fun h => off_compact _ (by simp [atInfinity_compactPiece]) (eventually_edge_iff.mpr h)⟩

def Ends (x : EnhancedSewing.PhasedTangle (boundarySite h W))
    (A : Field (Inner W.toCollaredPiece)) :=
  ∀ᶠ d in startFilter, ∀ u, stripLook A (u, d) = productBoundary x (u, d)

def scope (x : EnhancedSewing.PhasedTangle (boundarySite h W)) :
    BoundaryCondition h (Interior W) where
  L := 1
  base := .one
  ends := Ends x
  change hx hy := ((eventually_cocompact_iff_collar W).mp hy.symm |>.and hx).mono fun _ h u =>
    (gaugePull_mono (h.1 u)).trans (h.2 u)
  agreeAtInfinity hx hy := (eventually_cocompact_iff_collar W).mpr <|
    ((show Ends x _ from hx).and hy).mono fun _ h u =>
      (gaugePull_cancel (strip_here W.toCollaredPiece _).bij.2).mp ((h.1 u).trans (h.2 u).symm)

abbrev Sheet (K : BallOperations) (x : EnhancedSewing.PhasedTangle (boundarySite h W)) :=
  BallGerm.Generator K (scope x)

abbrev Sheet.thick (w : Sheet K x) : Admissible h 1 w.val := w.property.1

abbrev Sheet.ends (w : Sheet K x) : Ends x w.val.field := w.property.2

def AtDepth (x : EnhancedSewing.PhasedTangle (boundarySite h W)) (w : UnrestrictedSheet K W)
    (d : OpenUnit) :=
  (∀ u, stripLook w.field (u, d) = productBoundary x (u, d)) ∧
  (∀ u, W.toCollaredPiece.body.innerCollar (u, d) ∉ w.centers)

def CollaredThrough (w : Sheet K x) (d : OpenUnit) :=
  ∃ e : OpenUnit, d < e ∧ ∀ t < e, AtDepth x w.val t

variable {d : OpenUnit} {w : Sheet K x}

lemma CollaredThrough.mono (h : CollaredThrough w d) {t : OpenUnit} (ht : t ≤ d) :
    CollaredThrough w t :=
  let ⟨_, he, ha⟩ := h; ⟨_, ht.trans_lt he, ha⟩

lemma CollaredThrough.spec (h : CollaredThrough w d) : AtDepth x w.val d :=
  let ⟨_, he, ha⟩ := h; ha d he

lemma CollaredThrough.get (h : CollaredThrough w d) {t} (ht : t ≤ d) : AtDepth x w.val t :=
  (h.mono ht).spec

lemma tips_finite {U : Manifold.Collars.OrientedManifold 4} (l : List (LabeledGerm K U)) :
    (centers l).Finite :=
  ((List.finite_toSet l).image LabeledGerm.center).subset (by
    rintro _ ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩)

lemma collaredThrough (w : Sheet K x) : ∀ᶠ d in startFilter, CollaredThrough w d := by
  have hdots :
      ∀ᶠ d in startFilter, ∀ u, W.toCollaredPiece.body.innerCollar (u, d) ∉ w.val.centers :=
    (eventually_cocompact_iff_collar W).mp (tips_finite _).isCompact.compl_mem_cocompact
  obtain ⟨e, h⟩ := eventually_startFilter.mp (w.ends.and hdots)
  exact eventually_startFilter.mpr ⟨e, fun _ hd => ⟨e, hd, h⟩⟩

namespace CollarContraction

def pull (d t : OpenUnit) : OpenUnit := ⟨d.val*(1-t.val),
    mul_pos d.2.1 (sub_pos.mpr t.2.2),
    lt_trans (by nlinarith [d.2.1,t.2.1] :
      d.val*(1-t.val) < d.val) d.2.2⟩

lemma pull_lt (d t) : pull d t < d := by
  change d.val*(1-t.val) < d.val
  nlinarith [d.2.1, t.2.1]

lemma anti (d : OpenUnit) : StrictAnti (pull d) := by
  intro a b h
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (show a.val < b.val from h) _) d.2.1

lemma range_pull (d) : range (pull d) = Iio d := by
  ext t
  constructor
  · rintro ⟨u, rfl⟩; exact pull_lt ..
  · intro h
    refine ⟨⟨1-t.val/d.val, sub_pos.mpr ((div_lt_one d.2.1).mpr h),
      sub_lt_self 1 (div_pos t.2.1 d.2.1)⟩, Subtype.ext ?_⟩
    dsimp [pull]; have := d.2.1; field_simp; ring

lemma negative (d : OpenUnit) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation.neg (pull d) := by
  refine Manifold.Orientation.positive_pos_val.neg.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_pos_val.comp
    (Manifold.Orientation.negative_real (f := fun t => d.val * (1-t)) (by fun_prop) ?_))
  intro t
  rw [deriv_const_mul_field, deriv_const_sub, deriv_id'']
  simpa using d.2.1

variable (W d) in
abbrev send : (CollarDomain W.toCollaredPiece).X → (CollarDomain W.toCollaredPiece).X :=
  Prod.map id (pull d)

lemma pos_send (W d) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withOpenInterval W.outward)
      (Manifold.Orientation.withOpenInterval W.outward).neg (send W d) := by
  rw [Manifold.Orientation.withOpenInterval_eq, ← Manifold.Orientation.rightFirst_neg_right]
  exact (Manifold.Orientation.PreservesOrientation.identity _).prod (negative d)

end CollarContraction

lemma high_wall (W : Manifold.Collars.CompactPiece 3) (d : OpenUnit) (z) :
    W.toCollaredPiece.interiorDepth (reversedCollar W d z) = (CollarContraction.pull d z.2).val :=
  W.toCollaredPiece.interiorDepth_innerCollar ..

lemma mem_wall_iff {u} :
    u ∈ range (reversedCollar W d) ↔ W.toCollaredPiece.interiorDepth u < d.val := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [high_wall]
    exact CollarContraction.pull_lt ..
  · intro h
    obtain ⟨v, t, rfl⟩ := W.toCollaredPiece.interiorDepth_low (h.trans d.2.2)
    rw [W.toCollaredPiece.interiorDepth_innerCollar] at h
    obtain ⟨a, rfl⟩ := (CollarContraction.range_pull d).ge (show t ∈ Iio d from h)
    exact ⟨(v, a), rfl⟩

def collarEmbedding (W : Manifold.Collars.CompactPiece 3) (d : OpenUnit) :
    Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder (BoundaryChamber W))
      (Interior W) where
  f := reversedCollar W d
  preservesOrientation := (CollarContraction.pos_send W d).comp (Manifold.Orientation.positive_innerCollar _ W.cell.orientation)
  inj := W.toCollaredPiece.innerCollar_embedding.injective.comp <| injective_id.prodMap (CollarContraction.anti d).injective

section Look
variable {i j k l : ℕ} {A : OpenManifold i} {B : OpenManifold j} {C : OpenManifold k}
  {D : OpenManifold l}

theorem through {f : A.X → B.X} {g : B.X → C.X} {x}
    (hf : SmoothAt A B f x) (hg : SmoothAt B C g (f x)) (c : Field C) :
    gaugePull A f 1 (gaugePull B g 1 c) x = gaugePull A (g ∘ f) 1 c x := by
  rw [gaugePull_comp hf hg, mul_one]
  rfl

theorem cancel {f : A.X → B.X} {x} (hf : LocalDiffeoAt A B f x) {a b : Field B} :
    gaugePull A f 1 a x = gaugePull A f 1 b x ↔ a (f x) = b (f x) :=
  gaugePull_cancel hf.bij.2

end Look

namespace CollarContraction

lemma send_here (W : Manifold.Collars.CompactPiece 3) (d z) :
    LocalDiffeoAt (CollarDomain W.toCollaredPiece) (CollarDomain W.toCollaredPiece) (send W d) z :=
  (pos_send W d).regular z

lemma wallLook_eq (W : Manifold.Collars.CompactPiece 3) (d) (a : Field (Inner W.toCollaredPiece)) :
    wallLook d a = gaugePull (CollarDomain W.toCollaredPiece) (send W d) 1 (stripLook a) :=
  funext fun _ => (through (send_here ..).smoothAt (strip_here ..).smoothAt a).symm

lemma wire (d) (x : EnhancedSewing.PhasedTangle (boundarySite h W)) :
    gaugePull (CollarDomain W.toCollaredPiece) (send W d) 1 (productBoundary x) =
      productBoundary x :=
  funext fun _ => through (send_here ..).smoothAt smoothAt_fst _

end CollarContraction

theorem wall_here (W : Manifold.Collars.CompactPiece 3) (d z) :
    LocalDiffeoAt (CollarDomain W.toCollaredPiece) (Inner W.toCollaredPiece)
      (reversedCollar W d) z :=
  place_here (collarEmbedding W d) z

theorem wallLook_wire_iff {a : Field (Inner W.toCollaredPiece)} {u} {t} :
    wallLook d a (u, t) = productBoundary x (u, t) ↔
      stripLook a (u, CollarContraction.pull d t) = productBoundary x
        (u, CollarContraction.pull d t) := by
  rw [CollarContraction.wallLook_eq]
  exact (iff_of_eq (congrArg
    (fun b => gaugePull (CollarDomain W.toCollaredPiece) (CollarContraction.send W d) 1 (stripLook a) (u, t) = b)
    (congrFun (CollarContraction.wire d x).symm (u, t)))).trans (cancel (CollarContraction.send_here ..))

theorem CollaredThrough.frameData (h : CollaredThrough w d) :
    wallLook d w.val.field = productBoundary x :=
  funext fun z => wallLook_wire_iff.mpr ((h.get (CollarContraction.pull_lt d z.2).le).1 z.1)

theorem CollaredThrough.disj (h : CollaredThrough w d) :
    Disjoint (range (reversedCollar W d)) w.val.centers := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨u, t⟩, rfl⟩
  exact (h.get (CollarContraction.pull_lt d t).le).2 u

structure Inserted (d : OpenUnit) (a : Movie K (decoratedTangle x) (decoratedTangle y))
    (w : Sheet K x) (v : Sheet K y) : Prop where
  collaredThrough : CollaredThrough w d
  frameData : wallLook d v.val.field = a.val.field
  pins : v.val.labeledGerms = a.val.labeledGerms.map (LabeledGerm.map _ (reversedCollar W d)) ++ w.val.labeledGerms
  out : EqOn v.val.field w.val.field (range (reversedCollar W d))ᶜ

theorem Inserted.unique {a : Movie K (decoratedTangle x) (decoratedTangle y)} {v v' : Sheet K y}
    (h : Inserted d a w v) (j : Inserted d a w v') : v = v' := by
  refine Subtype.ext (GermDiagram.ext (funext fun u => ?_) (h.pins.trans j.pins.symm))
  by_cases hu : u ∈ range (reversedCollar W d)
  · obtain ⟨u, rfl⟩ := hu
    exact (cancel (wall_here ..)).mp (congrFun (h.frameData.trans j.frameData.symm) u)
  exact (h.out hu).trans (j.out hu).symm

/-- Smooth family of sheets over varying exterior wires. -/
structure SheetFamily {k : ℕ} (P : OpenManifold k) (s : Set P.X)
    {x : P.X → EnhancedSewing.PhasedTangle (boundarySite h W)} (w : ∀ p, Sheet K (x p)) : Prop where
  boundary : DecoratedTangleFamilyOn P s (decoratedTangle ∘ x)
  spread : DiagramFamily h P s (fun _ => 1) (fun p => (w p).val)
  ends : ∀ᶠ d in startFilter, ∀ p ∈ s, ∀ u, stripLook (w p).val.field (u, d) = productBoundary (x p) (u, d)

lemma SheetFamily.motion {w : ℝ → Sheet K x} (hw : SheetFamily R unitIntervalSet w) :
    Motion h 1 (w 0).val (w 1).val :=
  ⟨_, rfl, rfl, hw.spread, (eventually_cocompact_iff_collar W).mpr (hw.ends.mono fun _ hd u p hp =>
    (cancel (strip_here ..)).mp ((hd p hp u).trans (hd 0 ⟨le_rfl, zero_le_one⟩ u).symm))⟩

end

end OAI.Geometry.Skein.BoundaryAction

namespace OAI.Geometry.Skein.BoundaryAction

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open EnhancedSewing hiding chargeDifference
open FramedFamily hiding derivAt
open BallGerm CylinderMovie PhasedTangle Skein TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {r : PhasedCategories} {K : BallOperations} {R : FilmEvaluation K r}
variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode}
  {H : Morita.LeftModule (r.C (boundarySite h W))}
variable {x y z : EnhancedSewing.PhasedTangle (boundarySite h W)}

set_option genInjectivity false

structure SheetEvaluation (K : BallOperations) (H : Morita.LeftModule (r.C (boundarySite h W)))
    (x : EnhancedSewing.PhasedTangle (boundarySite h W)) where
  eval : Sheet K x → H.cohomology x ()
  honest : BallGerm.RespectsRelations eval
  degree (w : Sheet K x) : Morita.Homogeneous w.val.degree (eval w)

abbrev SheetEvaluation.linear (q : SheetEvaluation K H x) := q.honest.lift

variable [HasMovieOperations] (P : GradedEvaluation R)

def SheetEvaluation.PreservesInsertion (f : SheetEvaluation K H x) (g : SheetEvaluation K H y)
    (a : WireMovie K x y) (w : Sheet K x) :=
  ∃ d, CollaredThrough w d ∧ ∀ v, Inserted d a w v → g.eval v = P.evaluate a ▷ f.eval w

lemma SheetEvaluation.preservesInsertion_of_nearBoundary {f : SheetEvaluation K H x}
    {g : SheetEvaluation K H y} {a : WireMovie K x y}
    {w : Sheet K x}
    (h : ∀ᶠ d in startFilter, ∀ v, Inserted d a w v → g.eval v = P.evaluate a ▷ f.eval w) :
    PreservesInsertion P f g a w :=
  ((collaredThrough w).and h).exists

structure BoundaryEvaluation (P : GradedEvaluation R) (W : Manifold.Collars.CompactPiece 3)
    (H : Morita.LeftModule (r.C (boundarySite h W))) where
  sheetEvaluation (x : EnhancedSewing.PhasedTangle (boundarySite h W)) : SheetEvaluation K H x
  eval_inserted {x y : EnhancedSewing.PhasedTangle (boundarySite h W)} {d} {a : WireMovie K x y} {w v} :
    Inserted d a w v → (sheetEvaluation y).eval v = P.evaluate a ▷ (sheetEvaluation x).eval w

variable {P}

abbrev BoundaryEvaluation.eval (T : BoundaryEvaluation P W H) (w : Sheet K x) : H.cohomology x () :=
  (T.sheetEvaluation x).eval w

def LocalEvaluation (T : BoundaryEvaluation P W H) (t : FillingEvaluation R W H) :=
  ∀ ⦃x : EnhancedSewing.PhasedTangle (boundarySite h W)⦄ (w : Sheet K x) (p : PhasedFilling K W x),
    RepresentsGerms w.val p.toPhasedDiagram → T.eval w = t.eval p

variable {b : OpenManifold 2} {L M : Manifold.Collars.OrientedBody b}

abbrev CutEvaluation (K : BallOperations) (c : Gluing)
    (s : Manifold.Collars.OrientedCut W.toCollaredPiece.orientedBoundary L M)
    (H : Morita.LeftModule (r.C (boundarySite h W))) :=
  (p : PhasedPoints h b) → (l : EnhancedSewing.PhasedTangle (endAt L p)) →
    (m : EnhancedSewing.PhasedTangle (endAt M p)) →
    SheetEvaluation K H (c.join s p l m)

variable {c : Gluing} {s : Manifold.Collars.OrientedCut W.toCollaredPiece.orientedBoundary L M}

def Agrees (D : CutEvaluation K c s H) (T : BoundaryEvaluation P W H) :=
  ∀ p l m w, T.eval w = (D p l m).eval w

variable (P)

def RespectsChangeOfCut (D : CutEvaluation K c s H) :=
  ∀ p l m q l' m' a w, SheetEvaluation.PreservesInsertion P (D p l m) (D q l' m') a w

structure RespectsSideActions (D : CutEvaluation K c s H) : Prop where
  left (p l l' m) (a : WireMovie K l l') (w) :
    SheetEvaluation.PreservesInsertion P (D p l m) (D p l' m) (leftWire (c.pair s p) m a) w
  right (p l m m') (a : WireMovie K m m') (w) :
    SheetEvaluation.PreservesInsertion P (D p l m) (D p l m') (rightWire (c.pair s p) l a) w

end

end OAI.Geometry.Skein.BoundaryAction

/-!
## Action and extension

Abstract the action laws to make algebra independent of insertion construction.
-/

namespace OAI.Geometry.Skein.BoundaryAction

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open EnhancedSewing hiding chargeDifference
open FramedFamily hiding derivAt
open BallGerm CylinderMovie PhasedTangle Skein TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {r : PhasedCategories} {K : BallOperations} {R : FilmEvaluation K r}
variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode}
  {H : Morita.LeftModule (r.C (boundarySite h W))}
variable {x y z : EnhancedSewing.PhasedTangle (boundarySite h W)}

abbrev module (K : BallOperations) (x : EnhancedSewing.PhasedTangle (boundarySite h W)) :=
  BallGerm.SkeinModule K (scope x)

variable [HasMovieOperations]
set_option genInjectivity false

structure MovieAction (K : BallOperations) (h : PhaseMode)
    (W : Manifold.Collars.CompactPiece 3) where
  push {x y : EnhancedSewing.PhasedTangle (boundarySite h W)} :
    CylinderMovie.SkeinModule K (decoratedTangle x) (decoratedTangle y) →ₗ[ℂ] module K x →ₗ[ℂ] module K y
  fill {x y : EnhancedSewing.PhasedTangle (boundarySite h W)} (a : WireMovie K x y) (w : Sheet K x) (d) :
    CollaredThrough w d → ∃ v, Inserted d a w v
  inserts {x y : EnhancedSewing.PhasedTangle (boundarySite h W)} {d} {a : WireMovie K x y} {w v} :
    Inserted d a w v → classOf v = push (classOf a) (classOf w)
  degree {x y : EnhancedSewing.PhasedTangle (boundarySite h W)} {d} {a : WireMovie K x y} {w v} :
    Inserted d a w v → v.val.degree = CylinderMovie.degree a + w.val.degree
  comp {x y z : EnhancedSewing.PhasedTangle (boundarySite h W)} (a : WireMovie K y z) (b : WireMovie K x y)
      (w : Sheet K x) :
    push (classOf (splice a b)) (classOf w) = push (classOf a) (push (classOf b) (classOf w))

theorem CollaredThrough.stationary {w : Sheet K x} {d} (hd : CollaredThrough w d) :
    Inserted d (idle K (decoratedTangle x)) w w :=
  ⟨hd, hd.frameData, rfl, eqOn_refl ..⟩

namespace MovieAction

variable (I : MovieAction K h W)

theorem issue (a : WireMovie K x y) (w : Sheet K x) :
    ∃ v : Sheet K y, classOf v = I.push (classOf a) (classOf w) ∧
      v.val.degree = CylinderMovie.degree a + w.val.degree := by
  obtain ⟨d, hd⟩ := (collaredThrough w).exists
  obtain ⟨v, hv⟩ := I.fill a w d hd
  exact ⟨v, I.inserts hv, I.degree hv⟩

theorem then_push (a : WireMovie K y z) (b : WireMovie K x y) (u : module K x) :
    I.push (classOf (splice a b)) u = I.push (classOf a) (I.push (classOf b) u) := by
  have : I.push (classOf (splice a b)) = (I.push (classOf a)).comp (I.push (classOf b)) :=
    skeinModule_ext (I.comp a b)
  exact DFunLike.congr_fun this u

theorem push_idle (x : EnhancedSewing.PhasedTangle (boundarySite h W)) (u : module K x) :
    I.push (classOf (idle K (decoratedTangle x))) u = u := by
  have : I.push (classOf (idle K (decoratedTangle x))) = LinearMap.id := skeinModule_ext fun w =>
    let ⟨_, hd⟩ := (collaredThrough w).exists
    (I.inserts hd.stationary).symm
  exact DFunLike.congr_fun this u

end MovieAction

namespace SheetEvaluation

omit [HasMovieOperations] in
theorem linear_evaluates (f : SheetEvaluation K H x) (w : Sheet K x) :
    f.linear (classOf w) = f.eval w :=
  f.honest.lift_classOf w

variable (I : MovieAction K h W) {P : GradedEvaluation R}
variable {f : SheetEvaluation K H x} {g : SheetEvaluation K H y} {j : SheetEvaluation K H z}
variable {a b : WireMovie K x y} {w : Sheet K x}

theorem preservesInsertion_iff :
    PreservesInsertion P f g a w ↔
      g.linear (I.push (classOf a) (classOf w)) = P.evaluate a ▷ f.eval w := by
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨v, hv⟩ := I.fill a w d hd
    rw [← I.inserts hv, linear_evaluates]
    exact h v hv
  · intro h
    obtain ⟨d, hd⟩ := (collaredThrough w).exists
    refine ⟨d, hd, fun v hv => ?_⟩
    rw [← h, ← I.inserts hv, linear_evaluates]

include I

theorem PreservesInsertion.eval_inserted (ha : PreservesInsertion P f g a w) {d v} (hv : Inserted d a w v) :
    g.eval v = P.evaluate a ▷ f.eval w := by
  rw [← (preservesInsertion_iff I).mp ha, ← I.inserts hv, linear_evaluates]

theorem linear_preservesInsertion_iff :
    (∀ v, PreservesInsertion P f g a v) ↔
    ∀ u : module K x, g.linear (I.push (classOf a) u) = P.evaluate a ▷ f.linear u := by
  constructor
  · intro ha
    have : g.linear.comp (I.push (classOf a)) =
        (H.leftAction (P.evaluate a)).comp f.linear := by
      refine skeinModule_ext fun v => ?_
      simp only [LinearMap.comp_apply, linear_evaluates]
      exact (preservesInsertion_iff I).mp (ha v)
    exact DFunLike.congr_fun this
  · intro ha v
    rw [preservesInsertion_iff I, ha, linear_evaluates]

theorem PreservesInsertion.splice {b : WireMovie K y z}
    (ha : PreservesInsertion P f g a w)
    (hb : ∀ v, PreservesInsertion P g j b v) :
    PreservesInsertion P f j (splice b a) w := by
  rw [preservesInsertion_iff I, I.comp, (linear_preservesInsertion_iff I).mp hb,
      (preservesInsertion_iff I).mp ha, P.splice, Morita.leftAction_assoc]

theorem PreservesInsertion.smul (ha : PreservesInsertion P f g a w) {c : ℂ}
    (hb : classOf b = c • classOf a) :
    PreservesInsertion P f g b w := by
  have h : P.evaluate b = c • P.evaluate a := by
    rw [← P.linear_classOf, hb, map_smul, P.linear_classOf]
  rw [preservesInsertion_iff I, hb, map_smul, LinearMap.smul_apply, map_smul,
    (preservesInsertion_iff I).mp ha, h, map_smul, LinearMap.smul_apply]

end SheetEvaluation

structure InvertibleMovie (K : BallOperations) (x y : EnhancedSewing.PhasedTangle
      (boundarySite h W)) where
  forward : WireMovie K x y
  back : WireMovie K y x
  degrees : CylinderMovie.degree back + CylinderMovie.degree forward = 0
  leftInverse : classOf (splice back forward) = classOf (idle K (decoratedTangle x))

namespace InvertibleMovie

variable (I : MovieAction K h W) (P : GradedEvaluation R)
variable (d : InvertibleMovie K x y)

theorem push_undo (u : module K x) :
    I.push (classOf d.back) (I.push (classOf d.forward) u) = u := by
  rw [← I.then_push, d.leftInverse, I.push_idle]

theorem eval_undo (v : H.cohomology x ()) :
    P.evaluate d.back ▷ P.evaluate d.forward ▷ v = v := by
  rw [← Morita.leftAction_assoc, ← P.splice, ← P.linear_classOf, d.leftInverse, P.linear_classOf, P.idle,
      Morita.one_leftAction]

omit [HasMovieOperations] in
private theorem map_evaluates {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : module K x →ₗ[ℂ] V) :
    BallGerm.RespectsRelations (fun w => f (classOf w)) where
  motion h := by rw [classOf_respectsRelations.motion h]
  swap h := by rw [classOf_respectsRelations.swap h,map_smul]
  edit h := by rw [classOf_respectsRelations.edit h,map_add]; simp only [map_smul]

def restore (q : SheetEvaluation K H y) : SheetEvaluation K H x where
  eval w := P.evaluate d.back ▷ q.linear (I.push (classOf d.forward) (classOf w))
  honest := map_evaluates ((H.leftAction (P.evaluate d.back)).comp (q.linear.comp (I.push (classOf d.forward))))
  degree w := by
    obtain ⟨v, hv, hc⟩ := I.issue d.forward w
    rw [← hv, q.linear_evaluates]
    have h := (P.grading d.back).leftAction (q.degree v)
    rwa [hc, ← add_assoc, d.degrees, zero_add] at h

theorem natural {x' y' : EnhancedSewing.PhasedTangle (boundarySite h W)}
    (d' : InvertibleMovie K x' y')
    (q : SheetEvaluation K H y) (q' : SheetEvaluation K H y')
    (h : ∀ (b : WireMovie K y y') v, SheetEvaluation.PreservesInsertion P q q' b v)
    {a : WireMovie K x x'} {w w' t} (hi : Inserted t a w w') :
    (d'.restore I P q').eval w' = P.evaluate a ▷ (d.restore I P q).eval w := by
  have e :=
    (SheetEvaluation.linear_preservesInsertion_iff I).mp (h (splice d'.forward (splice a d.back)))
    (I.push (classOf d.forward) (classOf w))
  rw [I.then_push, I.then_push, d.push_undo I, P.splice, P.splice, Morita.leftAction_assoc,
      Morita.leftAction_assoc] at e
  unfold restore
  change P.evaluate d'.back ▷ _ = _
  rw [I.inserts hi, e, d'.eval_undo P]

theorem restore_eval (f : SheetEvaluation K H x) (g : SheetEvaluation K H y) (w)
    (h : SheetEvaluation.PreservesInsertion P f g d.forward w) :
    (d.restore I P g).eval w = f.eval w := by
  change P.evaluate d.back ▷ _ = _
  rw [(SheetEvaluation.preservesInsertion_iff I).mp h, d.eval_undo P]

end InvertibleMovie

variable {b : OpenManifold 2} {L M : Manifold.Collars.OrientedBody b} {c : Gluing}
  {s : Manifold.Collars.OrientedCut W.toCollaredPiece.orientedBoundary L M}

def FactorsThroughCut (K : BallOperations) (h : PhaseMode) (c : Gluing)
    (s : Manifold.Collars.OrientedCut W.toCollaredPiece.orientedBoundary L M) :=
  ∀ x : EnhancedSewing.PhasedTangle (boundarySite h W), ∃ p l m,
    Nonempty (InvertibleMovie K x (c.join s p l m))

theorem RespectsChangeOfCut.agrees (I : MovieAction K h W) {P : GradedEvaluation R}
    (hp : FactorsThroughCut K h c s) {D : CutEvaluation K c s H} (h : RespectsChangeOfCut P D) :
    ∃ T : BoundaryEvaluation P W H, Agrees D T := by
  choose p l m d using hp
  let q := fun x => D (p x) (l x) (m x)
  exact ⟨⟨fun x => (d x).some.restore I P (q x), fun hi =>
    InvertibleMovie.natural I P _ _ _ _ (h _ _ _ _ _ _) hi⟩,
    fun _ _ _ _ => InvertibleMovie.restore_eval I P _ _ _ _ (h ..)⟩

end

end OAI.Geometry.Skein.BoundaryAction

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm CylinderMovie
  PrismEvaluation

variable {h : PhaseMode} {K : BallOperations}

namespace CylinderMovie

lemma UnaryPlaced.overlay {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M}
    {c : Background h N}
    {F : Unary b c} {a : Picture K M} {z : Picture K N}
    (p : UnaryPlaced F a z) (hg : F.gauges () = 1) (x : DecoratedTangle b) :
    Overlay (U := CylinderMovie.cylinder M) (W := CylinderMovie.cylinder N)
      (Prod.map (F.placements ()).f id) (still x) a
      (constantPicture K (applyUnary F x)) z where
  before := by
    have k := look_still F (fun _ => x) ()
    rw [hg] at k
    exact k
  after := by
    have k := p.field
    rw [hg] at k
    exact k
  marks := by rw [p.pins]; simp [constantPicture]
  out := by
    rintro ⟨u, t⟩ h
    apply p.out x
    show u ∉ range (F.placements ()).f
    rintro ⟨v, rfl⟩
    exact h ⟨(v, t), rfl⟩

variable [HasMovieOperations] {s t u : PhasedSite h}

lemma overlay_leftWire (f : BinaryOp s t u) {x x' : EnhancedSewing.PhasedTangle s}
    (y : EnhancedSewing.PhasedTangle t) (a : WireMovie K x x') :
    Overlay (U := CylinderMovie.cylinder s.piece) (W := CylinderMovie.cylinder u.piece)
      (Prod.map f.leftEmbedding.f id) (still (decoratedTangle x)) a.val
      (constantPicture K (decoratedTangle (f.obj x y))) (leftWire f y a).val :=
  (placeBinary_spec (phasedBinary f) a (idle K (decoratedTangle y))).unaryPlacedL.overlay rfl
    (decoratedTangle x)

lemma overlay_rightWire (f : BinaryOp s t u) (x : EnhancedSewing.PhasedTangle s)
    {y y' : EnhancedSewing.PhasedTangle t} (a : WireMovie K y y') :
    Overlay (U := CylinderMovie.cylinder t.piece) (W := CylinderMovie.cylinder u.piece)
      (Prod.map f.rightEmbedding.f id) (still (decoratedTangle y)) a.val
      (constantPicture K (decoratedTangle (f.obj x y))) (rightWire f x a).val :=
  (placeBinary_spec (phasedBinary f) (idle K (decoratedTangle x)) a).unaryPlacedR.overlay rfl
    (decoratedTangle y)

end CylinderMovie

namespace BoundaryAction

lemma Inserted.overlay {W : Manifold.Collars.CompactPiece 3} {d : OpenUnit}
    {x y : EnhancedSewing.PhasedTangle (boundarySite h W)}
    {a : WireMovie K x y} {w w'} (p : Inserted d a w w') :
    Overlay (U := CylinderMovie.cylinder (BoundaryChamber W)) (W := Interior W)
      (reversedCollar W d) (still (decoratedTangle x)) a.val w.val w'.val :=
  ⟨p.collaredThrough.frameData, p.frameData, p.pins, p.out⟩

end BoundaryAction

end

end OAI.Geometry.Skein
