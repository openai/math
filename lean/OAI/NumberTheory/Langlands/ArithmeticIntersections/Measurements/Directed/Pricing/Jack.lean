module

public import OAI.NumberTheory.Langlands.ShapeBatch
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Polarized gate algebra

A jack has a directed wire attached on the output or the input, depending
on polarity. This lets us treat operations with input panels and output
panels uniformly.

```
     out −                 in  +
  Y    A                    Y
  \   /                     |
   [x]                     [x]
    |                      / \
    X                     X   A
```
Here "out" means the jack emits on a wire (thus corresponding to the
*input* ports of the pricing problem). Direction of composition as usual
is left-to-right algebraically (`f ≫ₐ g` means f then g).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open scoped Ac

inductive Pole
  | send
  | take

abbrev Pole.other : Pole → Pole
  | .send => .take
  | .take => .send

variable {C : Ac.{0}} [Tensor C]

/-- `arm d X A` adjoins A to X in the `take` polarity only. -/
abbrev Pole.arm : Pole → C → C → C
  | .send => fun X _ => X
  | .take => fun X A => X ⊗ₒ A

/-- A jack between baths X and Y, over wire A. -/
abbrev Jack (d : Pole) (X Y A : C) :=
  Mor (d.arm X A) (d.other.arm Y A)

namespace Pole

variable {X X' A A' : C}

/-- Apply maps to bath and (if present) wire. -/
def map (d : Pole) (f : Mor X X') (e : Mor A A') :
    Mor (d.arm X A) (d.arm X' A') :=
  match d with
  | .send => f
  | .take => f ⊗ₐ e

def join (d : Pole) (X A X' A' : C) :
    IsoA (d.arm X A ⊗ₒ d.arm X' A') (d.arm (X ⊗ₒ X') (A ⊗ₒ A')) :=
  match d with
  | .send => .refl _
  | .take => tInterchange ..

def tack (d : Pole) (X X' A : C) :
    IsoA (X ⊗ₒ d.arm X' A) (d.arm (X ⊗ₒ X') A) :=
  match d with
  | .send => .refl _
  | .take => (tAssoc ..).symm

end Pole

namespace Jack

variable {d : Pole} {X Y X' Y' A A' : C}

def one (d : Pole) : Jack d (tUnit C) (tUnit C) (tUnit C) :=
  match d with
  | .send => (tLUnit _).inv
  | .take => (tLUnit _).hom

def pair (x : Jack d X Y A) (y : Jack d X' Y' A') :
    Jack d (X ⊗ₒ X') (Y ⊗ₒ Y') (A ⊗ₒ A') :=
  (d.join ..).inv ≫ₐ x ⊗ₐ y ≫ₐ (d.other.join ..).hom

/-- Prepend an ordinary arrow. -/
def prepend (f : Mor X' Y') (x : Jack d X Y A) :
    Jack d (X' ⊗ₒ X) (Y' ⊗ₒ Y) A :=
  (d.tack ..).inv ≫ₐ f ⊗ₐ x ≫ₐ (d.other.tack ..).hom

/-- Compatibility over the three arrows. -/
def Tie (e : Mor A A') (f : Mor X X') (g : Mor Y Y')
    (x : Jack d X Y A) (y : Jack d X' Y' A') : Prop :=
  x ≫ₐ d.other.map g e = d.map f e ≫ₐ y

/-- Close up a payload with jacks. -/
def attach (f : Mor A A') (x : Jack .send X Y A) (y : Jack .take X' Y' A') :
    Mor (X ⊗ₒ X') (Y ⊗ₒ Y') :=
  x ▷ₐ X' ≫ₐ (tAssoc ..).hom ≫ₐ
    Y ◁ₐ ((tBraid ..).hom ≫ₐ X' ◁ₐ f ≫ₐ y)

end Jack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

/-!
# Tied jacks

Naturality lemmas via pasting squares.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open scoped Ac

variable {C : Ac.{0}} {X X' X'' Y Y' Y'' A A' A'' B B' D D' : C}

/-- A commutative square with vertical sides f, g. -/
def Sq (f : Mor X X') (g : Mor Y Y') (x : Mor X Y) (y : Mor X' Y') : Prop :=
  x ≫ₐ g = f ≫ₐ y

namespace Sq

variable {f : Mor X X'} {g : Mor Y Y'} {x : Mor X Y} {x' : Mor X' Y'}

lemma flip (h : Sq f g x x') : Sq x x' f g := Eq.symm h

lemma id (f : Mor X X') : Sq f f (aid _) (aid _) :=
  (Mor.aid_seq f).trans (Mor.seq_aid f).symm

lemma seq {e : Mor A A'} {y y'} (h : Sq f g x x') (k : Sq g e y y') :
    Sq f e (x ≫ₐ y) (x' ≫ₐ y') := by
  unfold Sq at *
  rw [Mor.seq_assoc,k,← Mor.seq_assoc,h,Mor.seq_assoc]

lemma trans {f' : Mor X' X''} {g' : Mor Y' Y''} {x''}
    (h : Sq f g x x') (k : Sq f' g' x' x'') :
    Sq (f ≫ₐ f') (g ≫ₐ g') x x'' :=
  (h.flip.seq k.flip).flip

lemma inv {e : IsoA X Y} {e' : IsoA X' Y'} (h : Sq f g e.hom e'.hom) :
    Sq g f e.inv e'.inv := by
  unfold Sq at *
  rw [eq_comm, ← e.hom_seq_eq_iff, ← Mor.seq_assoc, h, Mor.seq_assoc, e'.hom_inv, Mor.seq_aid]

lemma symm {f : IsoA X X'} {g : IsoA Y Y'} (h : Sq f.hom g.hom x x') :
    Sq f.inv g.inv x' x :=
  h.flip.inv.flip

variable [Tensor C]

lemma tensor {a : Mor A A'} {b : Mor B B'} {y y'}
    (h : Sq f g x x') (k : Sq a b y y') :
    Sq (f ⊗ₐ a) (g ⊗ₐ b) (x ⊗ₐ y) (x' ⊗ₐ y') :=
  (tMap_seq ..).symm.trans ((congrArg₂ tMap h k).trans (tMap_seq ..))

lemma assoc (f : Mor X X') (g : Mor Y Y') (a : Mor A A') :
    Sq ((f ⊗ₐ g) ⊗ₐ a) (f ⊗ₐ g ⊗ₐ a) (tAssoc ..).hom (tAssoc ..).hom :=
  (tAssoc_nat ..).symm

lemma braid (f : Mor X X') (g : Mor Y Y') :
    Sq (f ⊗ₐ g) (g ⊗ₐ f) (tBraid ..).hom (tBraid ..).hom :=
  (tBraid_nat ..).symm

lemma interchange (f : Mor X X') (g : Mor Y Y') (a : Mor A A') (b : Mor B B') :
    Sq ((f ⊗ₐ g) ⊗ₐ (a ⊗ₐ b)) ((f ⊗ₐ a) ⊗ₐ (g ⊗ₐ b))
      (tInterchange ..).hom (tInterchange ..).hom :=
  (assoc ..).seq <|
  ((id f).tensor ((assoc ..).inv.seq (((braid ..).tensor (id b)).seq (assoc ..)))).seq
    (assoc ..).inv

end Sq

variable [Tensor C]

namespace Pole

lemma map_id (d : Pole) (X A : C) :
    d.map (aid X) (aid A) = aid _ := by
  cases d
  · rfl
  · exact tMap_aid ..

lemma map_seq (d : Pole) (f : Mor X X') (f' : Mor X' X'') (e : Mor A A') (e' : Mor A' A'') :
    d.map (f ≫ₐ f') (e ≫ₐ e') = d.map f e ≫ₐ d.map f' e' := by
  cases d
  · rfl
  · exact tMap_seq ..

def iso (d : Pole) (f : IsoA X X') (e : IsoA A A') :
    IsoA (d.arm X A) (d.arm X' A') where
  hom := d.map f.hom e.hom
  inv := d.map f.inv e.inv
  hom_inv := by rw [← map_seq,f.hom_inv,e.hom_inv,map_id]
  inv_hom := by rw [← map_seq,f.inv_hom,e.inv_hom,map_id]

lemma sq_join (d : Pole) (f : Mor X X') (a : Mor A A') (g : Mor Y Y') (b : Mor B B') :
    Sq (d.map f a ⊗ₐ d.map g b) (d.map (f ⊗ₐ g) (a ⊗ₐ b))
      (d.join ..).hom (d.join ..).hom := by
  cases d
  · exact Sq.id _
  · exact Sq.interchange ..

lemma sq_tack (d : Pole) (f : Mor X X') (g : Mor Y Y') (a : Mor A A') :
    Sq (f ⊗ₐ d.map g a) (d.map (f ⊗ₐ g) a)
      (d.tack ..).hom (d.tack ..).hom := by
  cases d
  · exact Sq.id _
  · exact (Sq.assoc ..).inv

end Pole

namespace Jack.Tie

variable {U U' V V' : C}
variable {d : Pole} {f : Mor X X'} {g : Mor Y Y'} {a : Mor A A'}
variable {x : Jack d X Y A} {x' : Jack d X' Y' A'}

lemma sq (h : Tie a f g x x') : Sq (d.map f a) (d.other.map g a) x x' := h

lemma refl (x : Jack d X Y A) : Tie (aid A) (aid X) (aid Y) x x := by
  rw [Tie,Pole.map_id,Pole.map_id,Mor.aid_seq,Mor.seq_aid]

lemma trans {b : Mor A' A''} {f' : Mor X' X''} {g' : Mor Y' Y''} {x''}
    (h : Tie a f g x x') (k : Tie b f' g' x' x'') :
    Tie (a ≫ₐ b) (f ≫ₐ f') (g ≫ₐ g') x x'' := by
  rw [Tie,Pole.map_seq,Pole.map_seq]
  exact h.sq.trans k.sq

lemma symm {a : IsoA A A'} {f : IsoA X X'} {g : IsoA Y Y'}
    (h : Tie a.hom f.hom g.hom x x') :
    Tie a.inv f.inv g.inv x' x :=
  Sq.symm (f := d.iso f a) (g := d.other.iso g a) h.sq

lemma pair {b : Mor B B'} {p : Mor U U'} {q : Mor V V'}
    {y : Jack d U V B} {y'}
    (h : Tie a f g x x') (k : Tie b p q y y') :
    Tie (a ⊗ₐ b) (f ⊗ₐ p) (g ⊗ₐ q) (x.pair y) (x'.pair y') :=
  (d.sq_join ..).inv.seq ((h.sq.tensor k.sq).seq (d.other.sq_join ..))

lemma prepend {p : Mor U U'} {q : Mor V V'} {m m'}
    (h : Tie a f g x x') (k : Sq p q m m') :
    Tie a (p ⊗ₐ f) (q ⊗ₐ g) (x.prepend m) (x'.prepend m') :=
  (d.sq_tack ..).inv.seq ((k.tensor h.sq).seq (d.other.sq_tack ..))

lemma attach {b : Mor B B'} {p : Mor U U'} {q : Mor V V'}
    {x : Jack .send X Y A} {x'} {y : Jack .take U V B} {y'} {m m'}
    (h : Tie a f g x x') (k : Tie b p q y y') (z : Sq a b m m') :
    Sq (f ⊗ₐ p) (g ⊗ₐ q) (attach m x y) (attach m' x' y') :=
  (h.sq.tensor (.id p)).seq <|
  (Sq.assoc g a p).seq <|
  (Sq.id g).tensor ((Sq.braid a p).seq (((Sq.id p).tensor z).seq k.sq))

end Jack.Tie

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
