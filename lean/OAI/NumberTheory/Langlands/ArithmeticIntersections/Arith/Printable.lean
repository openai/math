module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist

/-!
# Generic arrows integral up to an away twist

Such arrows act on all windows, see `PrintMap`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}


variable (v : R.Place) {A B C H : R.Bundle}

namespace Place

/-- An arrow with an away budget. -/
def Printable (A B : R.Bundle) (f : Mor A.gen B.gen) :=
  ∃ D : R.Twist, D.Away v ∧ A.Budget B f D

/-- A generic iso printable in both directions. -/
structure Mirror (A B : R.Bundle) (e : IsoA A.gen B.gen) : Prop where
  hom : v.Printable A B e.hom
  inv : v.Printable B A e.inv

end Place

variable {f : Mor A.gen B.gen}

lemma Bundle.Integral.printable (h : A.Integral B f) : v.Printable A B f :=
  ⟨_,Twist.away_zero,h.budget⟩

lemma Bundle.Budget.printable {v : R.Place} {D : R.Twist}
    (h : A.Budget B f D) (d : D.Split v 0) : v.Printable A B f := by
  obtain ⟨E,F,e,k,l⟩ := d
  rw [Place.twist_zero,zero_add] at l
  exact ⟨E,e,h.mono ((le_add_of_nonneg_right k.nonneg).trans l.le)⟩

namespace Place

lemma printable_map (A B : R.Bundle) (g : Mor A.obj B.obj) :
    v.Printable A B (A.map B g) := (A.integral_map B g).printable _

lemma printable_aid (A : R.Bundle) : v.Printable A A (aid _) := by
  simpa only [Bundle.map_aid] using v.printable_map A A (aid _)

variable {v}

lemma Printable.seq {g : Mor B.gen C.gen} (h : v.Printable A B f) (k : v.Printable B C g) :
    v.Printable A C (f ≫ₐ g) := by
  obtain ⟨_,d,b⟩ := h
  obtain ⟨_,e,c⟩ := k
  exact ⟨_,d.add e,b.seq c⟩

lemma Printable.tensor {g : Mor C.gen H.gen} (h : v.Printable A B f) (k : v.Printable C H g) :
    v.Printable (A.tensor C) (B.tensor H) (f ⊗ₐ g) := by
  obtain ⟨_,d,b⟩ := h
  obtain ⟨_,e,c⟩ := k
  exact ⟨_,d.add e,b.tensor c⟩

lemma Printable.add {g : Mor A.gen B.gen} (h : v.Printable A B f) (k : v.Printable A B g) :
    v.Printable A B (f + g) := by
  obtain ⟨_,d,b⟩ := h
  obtain ⟨_,e,c⟩ := k
  exact ⟨_,d.add e,(b.mono (le_add_of_nonneg_right e.nonneg)).add
    (c.mono (le_add_of_nonneg_left d.nonneg))⟩

namespace Mirror

variable {i : IsoA A.gen B.gen}

lemma refl (v : R.Place) (A : R.Bundle) : v.Mirror A A (.refl _) :=
  ⟨v.printable_aid _,v.printable_aid _⟩

lemma symm (h : v.Mirror A B i) : v.Mirror B A i.symm := ⟨h.inv,h.hom⟩

lemma trans {j : IsoA B.gen C.gen} (h : v.Mirror A B i) (k : v.Mirror B C j) :
    v.Mirror A C (i.trans j) := ⟨h.hom.seq k.hom,k.inv.seq h.inv⟩

lemma tensor {j : IsoA C.gen H.gen} (h : v.Mirror A B i) (k : v.Mirror C H j) :
    v.Mirror (A.tensor C) (B.tensor H) (i.tensor j) :=
  ⟨h.hom.tensor k.hom,h.inv.tensor k.inv⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Mirror
