module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Printable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RedPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BoundCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic

/-! Action of printable arrows on windows. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

open Rendering

namespace Place
variable (v : R.Place) (a b : ℝ) {A B C : R.Bundle} {f : Mor A.gen B.gen}

def printMap (A B : R.Bundle) (f : Mor A.gen B.gen) :
    Mor (v.reduce a b A.obj) (v.reduce a b B.obj) :=
  showArrow (v.red a b) A B f

lemma print_map (A B : R.Bundle) (g : Mor A.obj B.obj) :
    v.printMap a b A B (A.map B g) = (v.reduce a b).map g :=
  showArrow_integral (v.red a b) g

lemma print_aid (A : R.Bundle) : v.printMap a b A A (aid _) = aid _ := by
  rw [← Bundle.map_aid A, print_map, AF.map_aid]

variable {v}

lemma opens_red {D : R.Twist} (d : D.Away v) : Opens (v.red a b) D :=
  ⟨d.nonneg,fun A => d.iso A a b⟩

lemma Printable.can (h : v.Printable A B f) : Can (v.red a b) A B f := by
  obtain ⟨_,d,k⟩ := h
  exact ⟨_,opens_red _ _ d,k⟩

lemma print_seq {g : Mor B.gen C.gen} (h : v.Printable A B f) (k : v.Printable B C g) :
    v.printMap a b A C (f ≫ₐ g) = v.printMap a b A B f ≫ₐ v.printMap a b B C g :=
  showArrow_seq (h.can ..) (k.can ..)

lemma print_add {g : Mor A.gen B.gen} (h : v.Printable A B f) (k : v.Printable A B g) :
    v.printMap a b A B (f + g) = v.printMap a b A B f + v.printMap a b A B g :=
  showArrow_add (h.can ..) (k.can ..)

lemma Printable.print_square (h : v.Printable A B f) (C : R.Bundle)
    {i : Mor B.obj C.obj} {j : Mor A.obj C.obj}
    (w : f ≫ₐ B.map C i = A.map C j) :
    v.printMap a b A B f ≫ₐ (v.reduce a b).map i = (v.reduce a b).map j :=
  (h.can a b).works C i j w

lemma Printable.present (h : v.Printable A B f) :
    ∃ (C : R.Bundle) (i : Mor B.obj C.obj) (j : Mor A.obj C.obj),
      (B.map C i).IsIso ∧ (∀ a b, ((v.reduce a b).map i).IsIso) ∧
      f ≫ₐ B.map C i = A.map C j := by
  obtain ⟨_,d,k⟩ := h
  refine ⟨_,B.grow d.nonneg,k.lift,?_,d.iso B,?_⟩
  · rw [Bundle.map_grow]
    exact (IsoA.refl _).hom_isIso
  · rw [Bundle.map_grow,k.map_lift,Mor.seq_aid]

lemma Printable.rational_push (h : v.Printable A B f) {X} (k : A.Rational X) :
    B.Rational (f.push X) := by
  obtain ⟨C,i,j,m,_,sq⟩ := h.present
  rw [← m.monic.pull_push (f.push X), ← Mor.seq_push,sq]
  exact (k.push C j).pull B i

lemma Printable.rational_pull (h : v.Printable A B f) {Y} (k : B.Rational Y) :
    A.Rational (f.pull Y) := by
  obtain ⟨C,i,j,m,_,sq⟩ := h.present
  rw [← m.monic.pull_push Y, ← Mor.seq_pull,sq]
  exact (k.push C i).pull A j

def Mirror.printIso {e : IsoA A.gen B.gen} (h : v.Mirror A B e) :
    IsoA (v.reduce a b A.obj) (v.reduce a b B.obj) :=
  ⟨v.printMap a b A B e.hom,v.printMap a b B A e.inv,
    by rw [← print_seq a b h.hom h.inv,e.hom_inv,print_aid],
    by rw [← print_seq a b h.inv h.hom,e.inv_hom,print_aid]⟩

end Place

namespace Specialization
variable {v : R.Place} (s : Specialization v) [s.Good] (a b : ℝ)
variable {A B : R.Bundle} {f : Mor A.gen B.gen}

lemma print_sp_le (h : v.Printable A B f) {X Y} (k : f.push X ≤ Y) :
    (v.printMap a b A B f).push (s.sp a b A X) ≤ s.sp a b B Y := by
  obtain ⟨C,i,j,_,mi,sq⟩ := h.present
  have m := (mi a b).monic
  rw [← m.push_le_push, ← Mor.seq_push,h.print_square a b C sq,s.push_sp_monic a b B C m]
  exact s.push_sp_le a b A C j (by rw [←sq,Mor.seq_push]; exact Mor.push_mono _ k)

lemma print_sp_monic (h : v.Printable A B f)
    (k : (v.printMap a b A B f).Monic) (X : A.Cut) :
    (v.printMap a b A B f).push (s.sp a b A X) = s.sp a b B (f.push X) :=
  s.push_exact a b X k (s.print_sp_le a b h le_rfl)

lemma mirror_sp {e : IsoA A.gen B.gen} (h : v.Mirror A B e) (X) :
    (h.printIso a b).hom.push (s.sp a b A X) = s.sp a b B (e.hom.push X) :=
  s.print_sp_monic a b h.hom (h.printIso a b).hom_monic X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
