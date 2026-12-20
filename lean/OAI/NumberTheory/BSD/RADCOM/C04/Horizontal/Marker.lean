module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Defs
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Bridge
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral

/-!
# Horizontal substitutions and marker pencil

Data. See the corresponding service APIs for usage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet CategoryTheory AG.Space

variable (W : Coh) [W.Coords] (E : Curve)

/-- Substitution along B; use for A and A.pull B positive definite
on sets with same cardinality; B integral, preserving colors. -/
def hpull (A : HMat ℕ) (B : QMat ℕ ℕ) : W.C.Arr :=
  W.lift (W.horiz E A) (W.horiz E (A.pull B)) <|
    W.hsend E A (A.pull B) fun D => E.widthPull kbI color color (D^2 • A) B

/-- Deck shift (section at x+t becomes section at x); use for t torsion. -/
def deck (A : HMat ℕ) (t : pt KB ⟶ E.world) : W.C.Arr :=
  W.lift (W.horiz E A) (W.horiz E A) <|
    W.hsend E A A fun D => E.deck kbI color (D^2 • A) t

/-- Renaming; use for f injective and color-preserving on the support. -/
def hren (A : HMat ℕ) (f : ℕ → ℕ) : W.C.Arr :=
  W.lift (W.horiz E A) (W.horiz E (A.ren f)) <|
    W.η.arr (W.hpull E A (.selectOn (Classical.epsilon A.PD) f))

variable (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.CoreBridge]

def mark (A B : HMat ℕ) (s : T.A) : W.C.Arr :=
  W.lift (W.horiz T.E A) (W.horiz T.E B) <|
    W.act T.E A B (T.baseMult (B-A) s)

lemma hpull_on (A B) :
    W.hpull E A B :ₒ W.horiz E A ⟶ W.horiz E (A.pull B) := W.lift_on ..

@[simp, wt] lemma src_hpull (A B) :
    (W.hpull E A B).src = W.horiz E A := (W.hpull_on ..).src

@[simp, wt] lemma tgt_hpull (A B) :
    (W.hpull E A B).tgt = W.horiz E (A.pull B) := (W.hpull_on ..).tgt

lemma deck_on (A t) :
    W.deck E A t :ₒ W.horiz E A ⟶ W.horiz E A := W.lift_on ..

@[simp, wt] lemma src_deck (A t) :
    (W.deck E A t).src = W.horiz E A := (W.deck_on ..).src

@[simp, wt] lemma tgt_deck (A t) :
    (W.deck E A t).tgt = W.horiz E A := (W.deck_on ..).tgt

lemma hren_on (A f) :
    W.hren E A f :ₒ W.horiz E A ⟶ W.horiz E (A.ren f) := W.lift_on ..

@[simp, wt] lemma src_hren (A f) :
    (W.hren E A f).src = W.horiz E A := (W.hren_on ..).src

@[simp, wt] lemma tgt_hren (A f) :
    (W.hren E A f).tgt = W.horiz E (A.ren f) := (W.hren_on ..).tgt

lemma mark_on (A B s) :
    W.mark T A B s :ₒ W.horiz T.E A ⟶ W.horiz T.E B := W.lift_on ..

@[simp, wt] lemma src_mark (A B s) :
    (W.mark T A B s).src = W.horiz T.E A := (W.mark_on ..).src

@[simp, wt] lemma tgt_mark (A B s) :
    (W.mark T A B s).tgt = W.horiz T.E B := (W.mark_on ..).tgt

/-- Marker pencil. -/
def marker (s : Finset ℕ) : Pen T W.C where
  supp := s
  dom := Pen.pdDom s
  obj := W.horiz T.E
  map := W.mark T
  map_on := W.mark_on T

lemma marker_supp (s) : (W.marker T s).supp = s := rfl
lemma marker_dom (s) : (W.marker T s).dom = Pen.pdDom s := rfl
lemma marker_obj (s) : (W.marker T s).obj = W.horiz T.E := rfl
lemma marker_map (s) : (W.marker T s).map = W.mark T := rfl

end OAI.NumberTheory.BSD.RADCOM.Coh
