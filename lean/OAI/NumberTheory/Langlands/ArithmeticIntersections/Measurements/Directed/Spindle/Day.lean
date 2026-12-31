module
import OAI.NumberTheory.Langlands.ScoreAlgebra
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Brook
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Ink
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith
variable {I : Type} {c : Clock I}
variable {A : Arith} {R : I → Arith} {S : Arith}
variable {J : Ribbon A.B} {G : ∀ i, TFun A.B (R i).B} {p : Passage c.U R S}
variable {F : Frame c S.B}

open scoped NNReal
variable [BandAPI A] [Coherent S] {W : Set A.Place} {b : Brook J G p F}
local notation "T" => Arbor c (genKit W)
local notation "Fg" => F.push S.genT

structure Day (b : Brook J G p F) : Prop where
  l2 x : (Bundle.hn (b.leaf x)).L2
  unit : Bundle.hn (tUnit S.B) = 0
  hor (x : PureWire c) : Bundle.hn (F x) = 0
  tensor (X Y : S.B) : Bundle.hn (X ⊗ₒ Y) = (Bundle.hn X).tensor (Bundle.hn Y)

namespace Day

variable (a : Day b) (j : Gush W b)

abbrev hour (x) : Score2 (Sb (S.gen (b.leaf x))) :=
  ⟨_, a.l2 x⟩

def sky : Pigment j.motor := fun x r => (a.hour x).scale r

lemma linear x r t : a.sky j x (t*r) = (a.sky j x r).scale t := by
  apply Score2.ext
  change ((a.hour x).toScore.scale (↑(t*r))).ge = (((a.hour x).toScore.scale r).scale t).ge
  simp [Score.scale_scale]


variable {H K : Type}

def sun : Ink j.motor H := ⟨fun x _ => a.hour x, fun _ => 0⟩

private lemma light (X : T) (r) :
    ((a.sun (H := H) j).atNode X r).toScore = Bundle.hn (b.bed X) := by
  induction X using Node.ind with
  | one => exact a.unit.symm
  | hor x => exact (a.hor x.wire).symm
  | vert => rfl
  | pair X Y hx hy =>
    exact (congrArg₂ Score.tensor (hx r.1) (hy r.2)).trans (a.tensor _ _).symm


lemma tint (d : Ink j.motor H) (hd : d.vert = a.sky j) (y : K → H) (t : ℝ≥0)
    (x : Rack I (A.boundCat W) K) (hx : x.Valid c.timer (genKit W)) :
    ((d.pull (fun _ => t) y).paint x hx).toScore =
      Add.add ((d.pull (fun _ => 0) y).paint x hx).toScore
        ((Bundle.hn (b.bed (node x hx))).scale t) := by
  have e : d.pull (fun _ => t) y = d.pull (fun _ => 0) y + (a.sun j).scale t := by
    apply Ink.ext
    · funext v w
      change d.vert v t = Add.add (d.vert v 0) ((a.hour v).scale t)
      rw [hd]
      apply Score2.ext
      change _ = ((a.hour v).toScore.scale ↑(0:ℝ≥0) + ((a.hour v).toScore.scale t)).ge
      rw [NNReal.coe_zero, Score.scale_zero, zero_add]
      rfl
    · funext v
      change d.hor (y v) = d.hor (y v) + (0 : Assignment Fg).scale t
      apply Assignment.ext; intro X; apply Score2.ext
      change _ = (((d.hor (y v)).flag X).toScore + Score.scale 0 t).ge
      rw [Score.zero_scale, add_zero]
  rw [e, Ink.paint_add, Ink.paint_scale, ← a.light j (node x hx) x.color]
  rfl

end Day
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
