module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Leg
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Drive

/-!
# Wing — kernel action interface

Over a pair of piers (plain era, pin era, comparison), track raw actions
on both sides in the possibly finer target U, and kernel actions after
evaluation into Y. These will bridge the sensor travel proof (joint
era coefficient acts on raw slots) and the pin descent proof (travels
to full palette).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

open _root_.CategoryTheory DG DG.Brand Carousel

structure Wing (r : Type) [SmallCategory r] [Preadditive r] [Linear ℚ r]
    (K : DGCat.{0}) (X U Y : Pier) where
  k : Act (cpx r) X.A U.A
  h : Act (cpx r) X.O U.O
  stitch : Brand (Act (cpx r) X.A U.O)
  markA : r → Brand (Enh X.A U.A)
  markO : r → Brand (Enh X.O U.O)
  bodyA : Act K X.A Y.A
  bodyO : Act K X.O Y.O
  wordA : Brand (Act (cpx r) X.A Y.A)
  wordO : Brand (Act (cpx r) X.O Y.O)

namespace Wing

variable {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]
    {K : DGCat.{0}} {X U Y : Pier} (b : Wing r K X U Y)

def cell (q : r) : Leg X U where
  a := (cells b.k).obj q
  o := (cells b.h).obj q
  tag := vertex (cpx.single r q) b.stitch

def paysA (e : Leg U Y) (q : r) : Brand (Enh X.A Y.A) :=
  vertex (cpx.single r q) b.wordA * post e.a (b.markA q)

def paysO (e : Leg U Y) (q : r) : Brand (Enh X.O Y.O) :=
  vertex (cpx.single r q) b.wordO * post e.o (b.markO q)

section
variable (a : r → Brand (Enh X.A U.A)) (o : r → Brand (Enh X.O U.O))

def rebase : Wing r K X U Y :=
  { b with
    markA := fun q => b.markA q * a q
    markO := fun q => b.markO q * o q
  }

lemma paysA_rebase (e : Leg U Y) (q : r) :
    (b.rebase a o).paysA e q = b.paysA e q * post e.a (a q) := by
  simp only [paysA, rebase, map_mul, mul_assoc]

lemma paysO_rebase (e : Leg U Y) (q : r) :
    (b.rebase a o).paysO e q = b.paysO e q * post e.o (o q) := by
  simp only [paysO, rebase, map_mul, mul_assoc]
end

variable [Stable Y.A] [Stable Y.O]

structure Flies (d : r → Leg X U) (e : Leg U Y)
    (S : Diag seq (cpx r) → Prop) (j : Enh (cpx r) K)
    (pa : Price Y.A.triCat) (po : Price Y.O.triCat) : Prop where
  stitch : b.stitch.Fits (send U.η b.k) (pull X.η b.h)
  legs (q : r) : (b.cell q).Compares (d q) (b.markA q) (b.markO q)
  lapA : Lap S j pa e.a b.k b.bodyA b.wordA
  lapO : Lap S j po e.o b.h b.bodyO b.wordO

namespace Flies

variable {b} {d d' : r → Leg X U} {e : Leg U Y}
    {S : Diag seq (cpx r) → Prop} {j : Enh (cpx r) K}
    {pa : Price Y.A.triCat} {po : Price Y.O.triCat}
    (h : b.Flies d e S j pa po)
include h

lemma cell (q) : (b.cell q).Fits := h.stitch.vertex (cpx.single r q)

lemma fits (q) : (d q).Fits := (h.legs q).fits (h.cell q)

lemma paysA (q) :
    (b.paysA e q).Fits (b.bodyA.ob (j.ob (cpx.single r q))) (e.comp (d q)).a :=
  (h.lapA.matchAt.vertex (cpx.single r q)).trans ((h.legs q).left.post e.a)

lemma paysO (q) :
    (b.paysO e q).Fits (b.bodyO.ob (j.ob (cpx.single r q))) (e.comp (d q)).o :=
  (h.lapO.matchAt.vertex (cpx.single r q)).trans ((h.legs q).right.post e.o)

lemma rebase {a : r → Brand (Enh X.A U.A)} {o : r → Brand (Enh X.O U.O)}
    (t : ∀ q, (d q).Compares (d' q) (a q) (o q)) :
    (b.rebase a o).Flies d' e S j pa po :=
  ⟨h.stitch, fun q => (h.legs q).trans (t q), h.lapA, h.lapO⟩

end Flies
end Wing
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
