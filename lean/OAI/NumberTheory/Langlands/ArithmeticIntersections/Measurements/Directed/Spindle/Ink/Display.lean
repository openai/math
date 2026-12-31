module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Ink.Deck
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Natural
import OAI.NumberTheory.Langlands.KraftPack

/-!
# The wire flag displayed by a loom

Computes calls on any horizontal assembly, after conjugating
to a pure wire. In particular, motion of any gate.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open scoped Ac NNReal
open Filter

variable {I : Type} {c : Clock I}
variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]
variable {k : Kit C} {F : Frame c D} {M : Motor k F}
variable {H K : Type}


namespace Ink

open CategoryTheory.Langlands Probability.Langlands

variable [QLinear C] (d : Ink M H) (h : F.Law) (l : M.Law)
variable {X Y : PureWire c} {A B : Rack I C H}

/-- Flag on the panel's wire, by carrying through its conjugation. -/
public def display (A : Rack I C H) (ha : A.Valid c.timer k) (p : Panel (node A ha) X) :
    F.Flag X :=
  carry (p.toWire h l) (d.paint A ha)

public lemma display_leaf (m : ∀ i, Box.Model (X.idx i))
    (s : WireSize c.timer (fun i ↦ (m i).box) X.energy) (y : H)
    (hy : (d.hor y).Charge) :
    d.display h l _ (Rack.valid_hor k s y) (Panel.leaf k X m s) =
      (d.hor y).flag X := by
  rw [display, Panel.toWire_leaf]
  exact hy.iso _

variable {ha : A.Valid c.timer k} {hb : B.Valid c.timer k}

public lemma display_pair (p : Panel (node A ha) X) (q : Panel (node B hb) Y) :
    d.display h l (A.pair B) (ha.pair hb) (p.pair q) =
      F.pack X Y (d.display h l A ha p) (d.display h l B hb q) := by
  unfold display
  rw [Panel.toWire_pair, paint_pair d ha hb]
  refine (carry_trans ((p.toWire h l).tensor (q.toWire h l)) _ _).trans ?_
  rw [carry_tensor]
  rfl

variable [SingAPI D] (o : Observation I C)

public lemma call_gate (p : Panel (node A ha) X) (q : Panel (node B hb) Y)
    (e : X.energy = Y.energy) (m : X.Mat Y) :
    (d.deck o).call A B (p.gate q m) =
      singCall (d.display h l A ha p).toScore (d.display h l B hb q).toScore
        (F.map X Y m) := by
  rw [d.call ha hb]
  unfold singCall
  congr 1
  have e' : (p.toWire h l).inv ≫ₐ M.send _ _ (p.gate q m) ≫ₐ (q.toWire h l).hom =
      F.map X Y m := by rw [p.toWire_map h l q e]; simp
  rw [← e']
  exact (singLaw_iso (d.paint A ha).toScore (d.paint B hb).toScore
    (p.toWire h l) (q.toWire h l) _).symm

public lemma call_iso (p : Panel (node A ha) X) (q : Panel (node B hb) Y)
    (e : X.energy = Y.energy) (m : X.Mat Y)
    (g : IsoA (F X) (F Y)) (hg : g.hom = F.map X Y m) :
    (d.deck o).call A B (p.gate q m) =
      callPayoff (((carry g (d.display h l A ha p)).pairLaw (d.display h l B hb q)).map
        (fun z ↦ z.1 - z.2)) := by
  rw [d.call_gate h l o p q e m, ← hg]
  unfold singCall singLaw
  rw [pairSingLaw_iso]
  rfl

end Ink

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
