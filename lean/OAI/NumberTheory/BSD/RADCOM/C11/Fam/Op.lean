module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Frame

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open AG CategoryTheory

variable {k : Type} [Field k] {X : Space k}

/-- An operator point without the action. -/
structure Spot (X : Space k) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra k A]
  y : Spec k A ⟶ X
  ff : (Spec k A).FF

attribute [instance] Spot.ring Spot.algebra

variable {C : Sheet} [C.Linear k]

/-- An operator point, or generic family. -/
structure Op (W : C.Ob) (X : Space k) extends Spot X where
  act : A →ₐ[k] W.End

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Spot
variable (P : Spot X)

/-- Affine of the actor algebra. -/
abbrev aff : Space k := Spec k P.A

/-- Predicate on a frame matrix. -/
abbrev Frame (V : Bundle X ι) (e : Matrix ι ι P.aff.Fn) : Prop :=
  (V.pull P.y).Frame e

/-- Default frame (can use any). -/
def frame (V : Bundle X ι) : Matrix ι ι P.aff.Fn :=
  (P.ff (V.pull P.y)).choose

theorem frame_spec (V : Bundle X ι) : P.Frame V (P.frame V) :=
  (P.ff (V.pull P.y)).choose_spec

/-- Predicate on a line frame. -/
abbrev LFrame (L : Line X) (s : P.aff.Fn) : Prop :=
  (L.pull P.y).Frame s

/-- Default line frame. -/
def lframe (L : Line X) : P.aff.Fn :=
  (P.ff.line (L.pull P.y)).choose

theorem lframe_spec (L : Line X) : P.LFrame L (P.lframe L) :=
  (P.ff.line (L.pull P.y)).choose_spec

/-- Evaluation in the actor ring, given two frames. -/
def readMat (e : Matrix ι ι P.aff.Fn) (e' : Matrix κ κ P.aff.Fn) (f : Matrix κ ι X.Fn) :
    Matrix κ ι P.A :=
  ((e')⁻¹ * f.map P.y.comap * e).map Spec.coeff

/-- Evaluation scalar. For f ∈ (L'-L).sects and frames of L,L'. -/
def readVal (s t : P.aff.Fn) (f : X.Fn) : P.A :=
  Spec.coeff (Ring.inverse t * P.y.comap f * s)

end Spot

namespace Op
variable {W : C.Ob} (P : Op W X)

/-- Operator evaluation matrix of f in frames e and e'. -/
def mat (e : Matrix ι ι P.aff.Fn) (e' : Matrix κ κ P.aff.Fn) (f : Matrix κ ι X.Fn) :
    Matrix κ ι W.End :=
  (P.readMat e e' f).map P.act

/-- Operator evaluation of multiplier f in frames s and t. -/
def val (s t : P.aff.Fn) (f : X.Fn) : W.End :=
  P.act (P.readVal s t f)

/-- An operator commutes with the actors. -/
def Centralizes (q : W.End) : Prop := ∀ a, Commute q (P.act a)

/-- A cut is stable by the actors. -/
def Stable (U : C.Cut) : Prop := ∀ a, (P.act a).arr.map U ≤ U

/-- The action reflects units. -/
def Reflects : Prop := ∀ a, IsUnit (P.act a) → IsUnit a

end Op

end OAI.NumberTheory.BSD.RADCOM.C11
