import OAI.CategoryTheory.DG.SeamTerms
import OAI.Geometry.Skein.Cylinder.BoundaryLabels
import OAI.Geometry.Skein.SeamGrammar.Interpretation

/-!
Explicit schedules realize the unit and stacking operations for a single labeled seam.
-/

/-! ## `ArrowColor` signature -/

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter
open scoped _root_.Topology

open EnhancedSewing OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Collar PhasedTangle
  FramedFamily

universe u v
variable {C : Type u} [WordGrammar C] {r : AnchorSystem C} {c d : C} {x : TermContext C}

open TangleCategory

structure Labeling (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) (s : Seam.{u}) where
  label : s.Node → SurfacePoints h Y
  markedTerm {p q : s.Node} :
    s.Mark p q → SubstitutionSystem.Term TermContext.nil (intervalColor (label p) (label q))

variable {Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode}

def intervalColorPort (Y : Manifold.Collars.OrientedManifold 2) :
    Port Y.toOpenManifold (bandRegion Y) :=
  ⟨id, injective_id, fun _ => localDiffeoAt_id⟩

theorem no_core (x : (bandRegion Y).core) : False :=
  x.2 ⟨_, rfl⟩

def ColorModel.labeling (g : SeamGrammar.Background (C := C)) (p q : SurfacePoints h g.Y)
    (e : Edge c)
    (only : ∀ e', e' = e)
    (light : ¬r.Anchored c)
    (paint : ∀ b, g.vertexField (endAt e b) = labelField (cond b q p)) :
    ColorModel r g h c where
  toBoundaryColor := intervalColor p q
  port _ := intervalColorPort g.Y
  aux l := (light ⟨_, _, l.choose_spec⟩).elim
  positive _ := Manifold.Orientation.PreservesOrientation.identity (g.Y.cylinder.inside.orientation)
  cover x := .inl ⟨e, x, rfl⟩
  disj _ _ ne := (ne ((only _).trans (only _).symm)).elim
  disjAux _ l := (light ⟨_, _, l.choose_spec⟩).elim
  anchor _ _ _ := iff_of_false id (fun k => light ⟨_, _, k⟩)
  anchorAux l := (light ⟨_, _, l.choose_spec⟩).elim
  field_port e' y b := by
    cases only e'
    rw [paint]
    exact (send_id ..).symm
  field_aux l := (light ⟨_, _, l.choose_spec⟩).elim
  coreAddress x := (no_core x).elim
  inj := fun x => (no_core x).elim

def intervalColorAnchorSystem (s : Seam.{u}) : AnchorSystem s.ArrowColor where
  flag _ := none
  points := by simp
  single h := by cases h

def intervalColorKeyColors (s : Seam.{u}) : KeyColors s.ArrowColor where
  free := rfl
  color m := ⟨Seam.Generator.src m, Seam.Generator.dst m⟩
  edge _ := ()
  only _ e := by cases e; rfl
  path _ _ := rfl

theorem not_anchored_intervalColor {s : Seam.{u}} (c : s.ArrowColor) :
    ¬(intervalColorAnchorSystem s).Anchored c := by
  rintro ⟨_, _, k⟩; cases k

namespace Labeling
variable {s : Seam.{u}} (A : Labeling h Y s)

abbrev color (c : s.ArrowColor) := intervalColor (A.label c.src) (A.label c.dst)

def realization : Realization (intervalColorAnchorSystem s) h where
  Y := Y
  B := Y.toOpenManifold
  CoreAddress := Unit
  vertexField p := labelField (A.label p)
  auxiliaryField _ := 0
  anchorAux _ _ := False
  colorModel c := ColorModel.labeling _ (A.label c.src) (A.label c.dst) ()
    (by intro e; cases e; rfl) (not_anchored_intervalColor c) (by rintro (_|_) <;> rfl)
  share {c d} {x} {_} _ := (no_core x).elim
  hasBridge k := (not_anchored_intervalColor _ k).elim

abbrev values : Values A.color (intervalColorKeyColors s) :=
  fun k => A.markedTerm (Seam.Generator.name k)

def intervalColorRename : SubstitutionMap A.color :=
  A.realization.rename A.values

variable {z : TermContext s.ArrowColor} {d : s.ArrowColor} {t : Expr z d}

theorem leg (a : Schedule (intervalColorAnchorSystem s) t) (i) (hi : i ∈ t.support) :
    ((A.realization.placement a).leg hi).ambient.f =
      Prod.map id ((a.time i hi ()).bandMap) := by
  ext1 ⟨y, u⟩
  exact (A.realization.embedding_matches (a.edgeLayout i hi)).slot () y u

theorem erase (a : Schedule (intervalColorAnchorSystem s) t) :
    (A.realization.placement a).erase = A.intervalColorRename.term t :=
  A.realization.erase_eq A.values a

theorem cutHeight (k : s.Generator) (z : TermContext s.ArrowColor) :
    A.intervalColorRename.term ((intervalColorKeyColors s).key k z) =
      Inset.weakenClosed (z.post _) (A.markedTerm k.name) :=
  A.realization.rename_key A.values k z

end Labeling

end

end OAI.Geometry.Skein.SeamGrammar

/-! `ArrowColor` unit and stacking operations. -/

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter
open scoped _root_.Topology

open EnhancedSewing OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Collar PhasedTangle
  FramedFamily

universe u v
variable {C : Type u} [WordGrammar C] {r : AnchorSystem C} {c d : C} {x : TermContext C}

abbrev Times (x : TermContext C) := ∀ (i : x.Pos), Edge (x.color i) → CollarProfile

inductive BeforeWord (T : Times x) (p : CollarProfile) : Word x → Prop
 | nil : BeforeWord T p []
 | cons {i e l} (head : p.Before (T i e)) (tail : BeforeWord T p l) :
     BeforeWord T p (.var i e :: l)

inductive FitsWord (r : AnchorSystem C) (T : Times x) (f : Edge c) : Word x → Prop
 | nil : FitsWord r T f []
 | cons {i e l}
    (hold : ∀ b, r.Anchor e b →
      (T i e).FixesEnd b (r.scale e / r.scale f))
    (before : BeforeWord T (T i e) l)
    (tail : FitsWord r T f l) :
      FitsWord r T f (.var i e :: l)

section
variable {T : Times x} {p : CollarProfile} {f : Edge c} {l : Word x}

theorem BeforeWord.at_mem (h : BeforeWord T p l) :
    ∀ a ∈ l, ∀ i e, a.sym = .var i e → p.Before (T i e) := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    intro a m
    rcases List.mem_cons.mp m with rfl | m
    · intro _ _ eq; cases eq; exact head
    · exact ih _ m

theorem FitsWord.order (h : FitsWord r T f l) :
    l.Pairwise fun a b => ∀ i e j d,
      a.sym = .var i e → b.sym = .var j d → (T i e).Before (T j d) := by
  induction h with
  | nil => simp
  | cons _ before _ ih =>
    refine .cons ?_ ih
    intro _ m _ _ _ _ eq eq'
    cases eq
    exact before.at_mem _ m _ _ eq'

theorem FitsWord.each (h : FitsWord r T f l) :
    ∀ a ∈ l, ∃ i e, a.sym = .var i e ∧ ∀ b, r.Anchor e b →
      (T i e).FixesEnd b (r.scale e / r.scale f) := by
  induction h with
  | nil => simp

  | cons hold _ _ ih =>
    intro a m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, _, rfl, hold⟩
    · exact ih _ m

end

def Schedule.ofEdgeProfiles {t : Expr x c} (T : Times x)
    (h : ∀ f, FitsWord r T f (t.word f)) : Schedule r t := by
  refine .ofTimetable ?_ (fun i _ => T i) ?_ ?_
  · intro f a m
    obtain ⟨_, _, e, -⟩ := (h f).each _ m
    exact ⟨_, _, e⟩
  · intro f
    exact (h f).order.imp fun k i _ e j _ d => k i e j d
  · intro f a m i _ e eq
    obtain ⟨_, _, k, hg⟩ := (h f).each _ m
    cases k.symm.trans eq
    exact hg

namespace VerticalStack

structure Pair where
  lowerProfile : CollarProfile
  upperProfile : CollarProfile
  before : lowerProfile.Before upperProfile

variable {s : Seam.{u}} (p q t : s.Node)

abbrev cell : s.ArrowColor := ⟨p, q⟩

def nullaryRealizable : Expr ctx⟦⟧ (cell p p) where
  support := ∅
  word _ := []
  spans _ := ⟨rfl, by simp, by simp⟩
  linear _ _ := by simp

def nullaryRealizableSchedule : Schedule (intervalColorAnchorSystem s) (nullaryRealizable p) where
  keyFree := by intro _ _; simp [nullaryRealizable]
  edgeLayout i := Fin.elim0 i
  routed i := Fin.elim0 i
  order f := List.Pairwise.nil

abbrev pair := ctx⟦cell p q, cell q t⟧

def stack : Expr (pair p q t) (cell p t) where
  support := Finset.univ
  word _ := [.var (0 : Fin 2) (), .var (1 : Fin 2) ()]
  spans _ := {
    runs := ⟨rfl, rfl, rfl⟩
    fits := fun _ _ => trivial
    order := List.pairwise_of_forall (fun _ _ => trivial)
  }
  linear w _ := by
    erw [Fintype.sum_unique (ι := Unit), Fin.sum_univ_two,
      Fintype.sum_unique (ι := Unit), Fintype.sum_unique (ι := Unit)]
    rw [weight_cons, weight_cons, weight_nil, add_zero]

def pairTime (P : Pair) : Times (pair p q t) :=
  fun i _ => if i.val = 0 then P.lowerProfile else P.upperProfile

def stackSchedule (P : Pair) :
    Schedule (intervalColorAnchorSystem s) (stack p q t) :=
  Schedule.ofEdgeProfiles (pairTime p q t P) (fun _ => .cons
    (by intros; contradiction)
    (.cons P.before .nil)
    (.cons (by intros; contradiction) .nil .nil))

end VerticalStack

end

end OAI.Geometry.Skein.SeamGrammar

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter
open scoped _root_.Topology

open EnhancedSewing OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Collar PhasedTangle
  FramedFamily

universe u v
variable {C : Type u} [WordGrammar C] {r : AnchorSystem C} {c d : C} {x : TermContext C}

namespace SingleSeam

open OAI.CategoryTheory.DG.Seam OAI.CategoryTheory.DG.Seam.Color

variable (s : Seam.{u})

def keyColors : KeyColors s.Color where
  free := rfl
  color m := arrow (Generator.src m) (Generator.dst m)
  edge _ := ()
  only _ e := by cases e; rfl
  path _ _ := rfl

def flag : s.BoundaryVertex → Option Bool
  | .left => some false
  | .right => some true
  | .node _ => none

def anchorSystem : AnchorSystem s.Color where
  flag := flag s
  points := by
    intro c e b i h
    cases c <;> cases e <;> cases b <;> cases h <;> rfl
  single := by
    intro c e f b h k
    cases c <;> cases e <;> cases f <;> cases b <;> cases h <;> cases k <;> rfl

theorem preservesAnchors_arrowColorWordMap :
    PreservesAnchors (intervalColorAnchorSystem s) (anchorSystem s) (arrowColorWordMap s) :=
  fun _ => rfl

variable {s}

theorem preservesAnchorsChange {u : Seam.{v}} (f : s.Change u) :
    PreservesAnchors (anchorSystem s) (anchorSystem u) f.wordMap := by
  intro v; cases v <;> rfl

variable {p q : s.Node}

private theorem fixesEnd_of_anchor {e : WordGrammar.Edge (arrow p q)}
    (a : CollarProfile) (d : ℝ) (b : Bool) (h : (anchorSystem s).Anchor e b) :
    a.FixesEnd b d := by
  cases e; cases b <;> cases h

theorem anchor_M {e : Bool} {b : Bool} :
    (anchorSystem s).Anchor (c := bimodule p q) e b ↔ e = b := by
  cases e <;> cases b
  · exact iff_of_true rfl rfl
  · exact iff_of_false (by intro h; cases h) (by decide)
  · exact iff_of_false (by intro h; cases h) (by decide)
  · exact iff_of_true rfl rfl

theorem scale_M (e : WordGrammar.Edge (bimodule p q)) : (anchorSystem s).scale e = 1 / 2 := by
  cases e <;> rfl

theorem scale_Z {k : s.Closed} (f : WordGrammar.Edge (join k)) :
    (anchorSystem s).scale f = 1 := by cases f; rfl

private theorem toM {p' q' : s.Node}
    {e : WordGrammar.Edge (bimodule p q)} {f : WordGrammar.Edge (bimodule p' q')}
    {a : CollarProfile} (h : a.FixesEnd e 1) :
    ∀ b, (anchorSystem s).Anchor e b →
      a.FixesEnd b ((anchorSystem s).scale e / (anchorSystem s).scale f) := by
  intro b hb
  rw [←anchor_M.mp hb, scale_M, scale_M, div_self (by norm_num)]
  exact h

private theorem toZ {k : s.Closed}
    {e : WordGrammar.Edge (bimodule p q)} {f : WordGrammar.Edge (join k)}
    {a : CollarProfile} (h : a.FixesEnd e (1/2)) :
    ∀ b, (anchorSystem s).Anchor e b →
      a.FixesEnd b ((anchorSystem s).scale e / (anchorSystem s).scale f) := by
  intro b hb
  rw [←anchor_M.mp hb, scale_M, scale_Z, div_one]
  exact h

end SingleSeam

open _root_.CategoryTheory Category

abbrev expr {c : C} (g : ActiveCat.mk x ⟶ ActiveCat.mk ctx⟦c⟧) : Expr x c :=
  g.underlying.term (0 : Fin 1)

theorem expr_used (g : ActiveCat.mk x ⟶ ActiveCat.mk ctx⟦c⟧) (i : x.Pos) :
    i ∈ (expr g).support := by
  obtain ⟨j, h⟩ := (TermContext.active_iff _).mp g.active i
  have e : j = (0 : Fin 1) := (Subsingleton.elim (α := Fin 1) _ _)
  subst j
  exact h

def oneTime (a : Edge c → CollarProfile) : Times ctx⟦c⟧ :=
  Fin.cases a (fun i => Fin.elim0 i)

def twoTimes (a : Edge c → CollarProfile) (b : Edge d → CollarProfile) :
    Times ctx⟦c, d⟧ :=
  Fin.cases a (Fin.cases b (fun i => Fin.elim0 i))

namespace SingleSeam
open OAI.CategoryTheory.DG.Seam OAI.CategoryTheory.DG.Seam.Color

variable {s : Seam.{u}}
variable (p q t : s.Node)

def leftBusy (s : SideAttachment true) (idle : CollarProfile) (h : idle.FixesEnd false 1) :
    Schedule (anchorSystem _) (expr (Seam.left p q t)) :=
  Schedule.ofEdgeProfiles (twoTimes (fun _ => s.intervalProfile) (fun b => cond b s.profile idle)) <| by
    intro f
    cases f
    · exact .cons (toM h) .nil .nil
    · exact .cons (fixesEnd_of_anchor _ _) (.cons s.east .nil) (.cons (toM s.fixesEnd) .nil .nil)

def rightBusy (s : SideAttachment false) (idle : CollarProfile) (h : idle.FixesEnd true 1) :
    Schedule (anchorSystem _) (expr (Seam.right p q t)) :=
  Schedule.ofEdgeProfiles (twoTimes (fun _ => s.intervalProfile) (fun b => cond b idle s.profile)) <| by
    intro f
    cases f
    · exact .cons (toM s.fixesEnd) (.cons s.west .nil) (.cons (fixesEnd_of_anchor _ _) .nil .nil)
    · exact .cons (toM h) .nil .nil

abbrev left (s : SideAttachment true) :=
  leftBusy p q t s 1 (CollarProfile.fixesEnd_one false)

abbrev right (s : SideAttachment false) :=
  rightBusy p q t s 1 (CollarProfile.fixesEnd_one true)

def close (k : s.Closed) (r : Bool → CollarProfile)
    (h : ∀ b, (r b).FixesEnd b (1/2)) (o : (r false).Before (r true)) :
    Schedule (anchorSystem s) (expr (Seam.close p k)) :=
  .ofEdgeProfiles (oneTime r) (fun _ => .cons
    (toZ (h false)) (.cons o .nil) (.cons (toZ (h true)) .nil .nil))

def closingLayout (k : s.Closed) (r : ClosingLayout) :
    Schedule (anchorSystem s) (expr (Seam.left p q p ≫ Seam.close p k)) :=
  .ofEdgeProfiles (twoTimes (fun _ => r.intervalProfile) r.profiles) (fun _ => .cons
    (toZ (r.fixesEnd false))
    (.cons r.west (.cons r.before .nil))
    (.cons (fixesEnd_of_anchor _ _) (.cons r.east .nil)
      (.cons (toZ (r.fixesEnd true)) .nil .nil)))

end SingleSeam

end

end OAI.Geometry.Skein.SeamGrammar
