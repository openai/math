module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.L

/-! # Arithmetic bounded maps: typed operations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
open scoped Ac

variable {R : Arith} (v : R.Place) [v.Central] {A B E : R.Bundle}

/-- Bounded maps. -/
abbrev Lhom (v : R.Place) [v.Central] (A B : R.Bundle) :=
  Mor (v.atL A.inB) (v.atL B.inB)

@[instance_reducible] def toBF (f : v.Lhom A B) :
    Mor (bd _ (v.formal A)) (bd _ (v.formal B)) := f

/-- Integral formal arrows are bounded. -/
@[instance_reducible] def formalToL (p : Mor (v.formal A) (v.formal B)) : v.Lhom A B :=
  (bd _).map p

@[instance_reducible] def ambToL (p : Mor A.obj B.obj) : v.Lhom A B :=
  v.atL.map (show Mor A.inB B.inB from p)

/-- Formal arrow read in an arithmetic window. -/
def readTail (d : ℝ) (p : Mor (v.formal A) (v.formal B)) :
    Mor (v.reduce (-d) 0 A.obj) (v.reduce (-d) 0 B.obj) :=
  (win d).map p

theorem readTail_seq (d : ℝ) (p : Mor (v.formal A) (v.formal B))
    (q : Mor (v.formal B) (v.formal E)) :
    v.readTail d (p ≫ₐ q) = v.readTail d p ≫ₐ v.readTail d q := rfl

theorem readTail_aid (d : ℝ) (A : R.Bundle) :
    v.readTail d (aid (v.formal A)) = aid _ := rfl

theorem readTail_epic (d : ℝ) (p : IsoA (v.formal A) (v.formal B)) :
    (v.readTail d p.hom).Epic :=
  ((win d).iso p).hom_epic

variable {v} {f : v.Lhom A B} {t : ℝ}

namespace HasBound

theorem toBF (h : v.HasBound f t) : BF.Bound (v.toBF f) t := h

/-- Integral lift. -/
def costLift (h : v.HasBound f t) : Mor (v.formal A) (v.formal B) := h.toBF.lift

theorem costLift_eq (h : v.HasBound f t) (p : Mor (v.formal A) (v.formal B)) :
    h.costLift = p ↔ (bd _).map p = v.toBF f ≫ₐ (tauIso t _).hom :=
  h.toBF.lift_eq p

/-- Image of integral lift in a window as arithmetic subobject. -/
def costImage (h : v.HasBound f t) (d : ℝ) : Sb (v.reduce (-d) 0 B.obj) :=
  (v.readTail d h.costLift).range

end HasBound
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
