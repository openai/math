module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Pins

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I I' : Type}

/-- A partition by embeddings. -/
structure Split {J K L : Type} (f : J ↪ L) (g : K ↪ L) : Prop where
  disj : ∀ j k, f j ≠ g k
  cover : ∀ l, l ∈ Set.range f ∨ l ∈ Set.range g

/-- Pins made up of two parts, on common anchors. -/
@[ext] structure PinSplit (P R Q : Pins I) [Finite I] where
  left : PinEmb P Q
  right : PinEmb R Q
  left_anc : left.anc = .refl I
  right_anc : right.anc = .refl I
  pin : Split left.pin right.pin

attribute [simp] PinSplit.left_anc PinSplit.right_anc

/-- All pins on the right. -/
def PinSplit.all [Finite I] (P : Pins I) : PinSplit (.empty I) P P where
  left := ⟨.refl _, show Empty ↪ _ from Function.Embedding.ofIsEmpty,
    QMat.ext fun _ j => Empty.elim j⟩
  right := .refl P
  left_anc := rfl
  right_anc := rfl
  pin := ⟨fun j => Empty.elim j, fun k => .inr ⟨k, rfl⟩⟩

structure Desk where
  /-- All anchors (displayed and additional). -/
  I : Type
  [fin : Fintype I]
  shade : I ↪ ℕ
  /-- All pins (displayed and hidden). -/
  P : Pins I
  paint : P.J ↪ ℕ

attribute [instance] Desk.fin

namespace Desk

/-- Color-preserving embedding. -/
@[ext] structure Emb (d d' : Desk) extends PinEmb d.P d'.P where
  shade_eq (i) : d'.shade (anc i) = d.shade i
  paint_eq (j) : d'.paint (pin j) = d.paint j

attribute [simp] Emb.shade_eq Emb.paint_eq

/-- Disjoint union of desks with literal colors. -/
structure Sum (a b d : Desk) where
  left : Emb a d
  right : Emb b d
  anc : Split left.anc right.anc
  pin : Split left.pin right.pin

/-- Isomorphism (not requiring preservation of colors). -/
@[ext] structure Iso (d d' : Desk) extends PinEmb d.P d'.P where
  anc_surj : Function.Surjective anc
  pin_surj : Function.Surjective pin

end Desk

/-- A realization, including placement of displayed anchors and pins.
No positivity assumed. -/
structure Ctx {ι : Type} (P₀ : Pins ι) [Finite ι] extends Desk where
  incl : PinEmb P₀ P

variable [Finite I] [Finite I'] {P : Pins I} {P' : Pins I'}

namespace Ctx

/-- Composing embeddings to realize a smaller context. -/
@[instance_reducible]
def restrict (c : Ctx P') (f : PinEmb P P') : Ctx P where
  toDesk := c.toDesk
  incl := f.trans c.incl

/-- Colors on displayed pins in this realization. -/
def colors (c : Ctx P) : P.J ↪ ℕ := c.incl.pin.trans c.paint

/-- No pin has any of these colors. -/
def Fresh (c : Ctx P) {J : Type} (t : J ↪ ℕ) : Prop :=
  ∀ j k, c.paint j ≠ t k

/-- All pins with colors in this set are displayed. -/
def Uses (c : Ctx P) (S : Finset ℕ) : Prop :=
  ∀ j, c.paint j ∈ S → j ∈ Set.range c.incl.pin

@[ext] structure Iso (c c' : Ctx P) extends Desk.Iso c.toDesk c'.toDesk where
  comm : c.incl.trans toPinEmb = c'.incl

/-- The positivity and independence requirements, and displayed covariance value
(after all pins installed). The strict-floor condition of `P.Legal X`
is separate. -/
structure Weighs (c : Ctx P) (X : HMat I) : Prop where
  pos : c.P.base.PosDef
  free : c.incl.Free
  covariance : ∃ Y : HMat c.I, c.P.base.mat * Y.mat = 1 ∧ X = Y.select c.incl.anc

end Ctx

/-- Installation pair: add the specified pins (only) on the displayed anchors.
Realized anchors correspond bijectively. Colors preserved literally.
This does not require any covariance conditions. -/
structure PinSplit.Pair {R Q : Pins I} (t : PinSplit P R Q)
    (α : R.J ↪ ℕ) (c : Ctx P) (c' : Ctx Q) extends Desk.Emb c.toDesk c'.toDesk where
  anc_surj : Function.Surjective anc
  comm : c.incl.trans toPinEmb = t.left.trans c'.incl
  split : Split pin (t.right.pin.trans c'.incl.pin)
  colors : α = t.right.pin.trans c'.colors

end OAI.NumberTheory.BSD.RADCOM.C10
