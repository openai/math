module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Motor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Assignment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Deck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Bare
public import OAI.NumberTheory.Langlands.SingularNumbers
import OAI.NumberTheory.Langlands.ScoreTensorSpace
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.RankHomScore

/-!
# Generic deck calls

A Motor models valid looms as objects in a tensor category. We paint
the leaves with L² scores; calls use the singular laws of modeled arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open scoped Ac NNReal
open Filter

variable {I : Type} {c : Clock I}
variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]
variable {k : Kit C} {F : Frame c D} {M : Motor k F}
variable {H K : Type}


abbrev Pigment (M : Motor k F) := (x : Jug (marks c k)) → ℝ≥0 → Score2 (Sb (M.vert x))

@[ext]
structure Ink (M : Motor k F) (H : Type) where
  vert : Pigment M
  hor : H → Assignment F

namespace Ink

open Probability.Langlands

/-- Recursively paint a loom. -/
def atNode (d : Ink M H) (X : Arbor c k) :
    X.val.Palette H → Score2 (Sb (M.obj X)) :=
  Node.ind (motive := fun X ↦ X.val.Palette H → Score2 (Sb (M.obj X)))
    (fun _ ↦ 0) (fun a y ↦ (d.hor y).flag a.wire) d.vert
    (fun _ _ f g p ↦ (f p.1).tensor (g p.2)) X

variable (d : Ink M H)

def paint (A : Rack I C H) (ha : A.Valid c.timer k) :=
  d.atNode (node A ha) A.color

lemma paint_pair {A B : Rack I C H} (ha : A.Valid c.timer k) (hb : B.Valid c.timer k) :
    d.paint (A.pair B) (ha.pair hb) =
      (d.paint A ha).tensor (d.paint B hb) := rfl

instance : Zero (Ink M H) := ⟨⟨fun _ _ ↦ 0, fun _ ↦ 0⟩⟩
instance : Add (Ink M H) :=
  ⟨fun a b ↦ ⟨fun x s ↦ a.vert x s + b.vert x s, fun y ↦ a.hor y + b.hor y⟩⟩

def scale (t : ℝ) : Ink M H :=
  ⟨fun x s ↦ (d.vert x s).scale t, fun y ↦ (d.hor y).scale t⟩

lemma paint_add (e : Ink M H) (A : Rack I C H) (ha : A.Valid c.timer k) :
    (d+e).paint A ha = d.paint A ha + e.paint A ha := by
  induction A using Rack.ind with
  | one =>
    change (0 : Score2 (Sb (tUnit D))) = 0 + 0
    exact Score2.toScore_injective (zero_add (0 : Score (Sb (tUnit D)))).symm
  | hor => rfl
  | vert => rfl
  | pair A B ih jh =>
    rw [paint_pair _ ha.fst ha.snd, paint_pair _ ha.fst ha.snd, paint_pair _ ha.fst ha.snd,
      ih, jh]
    exact IndepPair.tensor2_add ..

lemma paint_scale (t : ℝ) (A : Rack I C H) (ha : A.Valid c.timer k) :
    (d.scale t).paint A ha = (d.paint A ha).scale t := by
  induction A using Rack.ind with
  | one =>
    change (0 : Score2 (Sb (tUnit D))) = Score2.scale 0 _
    exact Score2.toScore_injective (Score.zero_scale t).symm
  | hor => rfl
  | vert => rfl
  | pair A B ih jh =>
    rw [paint_pair _ ha.fst ha.snd, paint_pair _ ha.fst ha.snd, ih, jh]
    exact IndepPair.tensor2_scale ..

lemma paint_zero (A : Rack I C H) (ha : A.Valid c.timer k) :
    (0 : Ink M H).paint A ha = 0 := by
  induction A using Rack.ind with
  | one => rfl
  | hor => rfl
  | vert => rfl
  | pair A B ih jh =>
    rw [paint_pair _ ha.fst ha.snd, ih, jh]
    unfold Score2.tensor
    simp
    exact Score2.toScore_injective (RankHom.mapScore_zero _)

/-- Pull a palette change into assignments rather than changing rack. -/
def pull (p : ℝ≥0 → ℝ≥0) (u : K → H) : Ink M K :=
  ⟨fun x s ↦ d.vert x (p s), d.hor ∘ u⟩

lemma paint_place (p : ℝ≥0 → ℝ≥0) (u : K → H) (A : Rack I C K)
    (ha : A.Valid c.timer k) :
    d.paint (A.place p u) ha = (d.pull p u).paint A ha := by
  induction A using Rack.ind with
  | one => rfl
  | hor => rfl
  | vert => rfl
  | pair A B ih jh =>
    rw [paint_pair _ ha.fst ha.snd, ← ih, ← jh]
    rfl

lemma paint_bare (e : Ink M H) (h : d.hor = e.hor) (A : Rack I C H)
    (ha : A.Valid c.timer k) (ba : A.Bare) :
    d.paint A ha = e.paint A ha := by
  induction A using Rack.ind with
  | one => rfl
  | hor x t y =>
    exact congrArg (fun a : H → Assignment F ↦
      (a y).flag (Cable.wire ⟨x, t, ha⟩)) h
  | vert => exact False.elim ba
  | pair A B ih jh =>
    rw [paint_pair _ ha.fst ha.snd, paint_pair _ ha.fst ha.snd, ih _ ba.1, jh _ ba.2]

lemma paint_flat [Zero H] (e : Ink M H) (h : d.vert = e.vert)
    (he : d.hor 0 = e.hor 0) (A : Rack I C H) (ha : A.Valid c.timer k) (fa : A.Flat) :
    d.paint A ha = e.paint A ha := by
  induction A using Rack.ind with
  | one => rfl
  | hor x t y =>
    change y = 0 at fa
    subst y
    exact congrArg (fun a : Assignment F ↦
      a.flag (Cable.wire ⟨x, t, ha⟩)) he
  | vert x t s =>
    exact congrArg (fun v : Pigment M ↦ v ⟨x, t, ha⟩ s) h
  | pair A B ih jh =>
    rw [paint_pair _ ha.fst ha.snd, paint_pair _ ha.fst ha.snd, ih _ fa.1, jh _ fa.2]

/-- Generic singular-number recipe applied to an arrow. -/
def law (A B : Rack I C H) (ha : A.Valid c.timer k) (hb : B.Valid c.timer k)
    (f : Arr A.obj B.obj) :=
  singLaw (d.paint A ha).toScore (d.paint B hb).toScore
    (M.send (node A ha) (node B hb) f)

open Classical in
def deck (o : Observation I C) : Deck I C H where
  obs := o
  call A B f :=
    if h : A.Valid c.timer k ∧ B.Valid c.timer k then
      callPayoff (d.law A B h.1 h.2 f)
    else 0

variable {o : Observation I C} {A B : Rack I C H}

lemma call (ha : A.Valid c.timer k) (hb : B.Valid c.timer k) (f : Arr A.obj B.obj) :
    (d.deck o).call A B f = callPayoff (d.law A B ha hb f) := by
  simp [deck, ha, hb]

lemma call_place {A B : Rack I C K} (p : ℝ≥0 → ℝ≥0) (u : K → H)
    (ha : A.Valid c.timer k) (hb : B.Valid c.timer k) (f : Arr A.obj B.obj) :
    (d.deck o).call (A.place p u) (B.place p u) f =
      callPayoff ((d.pull p u).law A B ha hb f) := by
  rw [d.call (A := A.place p u) (B := B.place p u) ha hb]
  unfold law
  rw [paint_place, paint_place]

end Ink

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
