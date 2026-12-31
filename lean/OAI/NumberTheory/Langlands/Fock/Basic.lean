module

public import Mathlib.Data.Finset.Basic
public import OAI.NumberTheory.Langlands.BiAF

/-!
# Tensor categories graded by finite sets

Graded *families* of additive categories. Exterior products only on
disjoint nonempty grades. To avoid casts, use relational composition rather than
a binary operation on grades.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

variable {ι : Type} {I J K L : Finset ι}

/-- Cut of `K` into left and right children `I`, `J`. -/
structure Cut (I J K : Finset ι) : Prop where
  disjoint : Disjoint I J
  mem : ∀ {x}, x ∈ K ↔ x ∈ I ∨ x ∈ J

namespace Cut

theorem flip (p : Cut I J K) : Cut J I K :=
  ⟨p.disjoint.symm, p.mem.trans or_comm⟩

theorem left (p : Cut I J K) : I ⊆ K :=
  fun _ h => p.mem.mpr (.inl h)

theorem right (p : Cut I J K) : J ⊆ K :=
  p.flip.left

theorem union [DecidableEq ι] (h : Disjoint I J) : Cut I J (I ∪ J) :=
  ⟨h, Finset.mem_union⟩

theorem lunit (I : Finset ι) : Cut ∅ I I := by
  constructor <;> simp

theorem runit (I : Finset ι) : Cut I ∅ I :=
  (lunit I).flip

theorem unique (p : Cut I J K) (q : Cut I J L) : K = L :=
  Finset.ext fun _ => p.mem.trans q.mem.symm

theorem eq_union [DecidableEq ι] (p : Cut I J K) : K = I ∪ J :=
  p.unique (.union p.disjoint)

end Cut

/-- Cut with both inputs nonempty. -/
structure PCut (I J K : Finset ι) : Prop extends Cut I J K where
  fst : I.Nonempty
  snd : J.Nonempty

namespace PCut

theorem flip (p : PCut I J K) : PCut J I K :=
  ⟨p.toCut.flip, p.snd, p.fst⟩

theorem pos (p : PCut I J K) : K.Nonempty :=
  p.fst.mono p.toCut.left

end PCut

/-- Multiplication operation. -/
abbrev GrMul (C : Finset ι → Ac) :=
  ∀ {a b c}, PCut a b c → BiAF (C a) (C b) (C c)

variable {C : Finset ι → Ac}

/-- Symmetric semigroupal structure data. -/
structure GrSym (mul : GrMul C) where
  assoc : ∀ {a b c ab bc abc} (p : PCut a b ab) (q : PCut ab c abc)
    (r : PCut b c bc) (s : PCut a bc abc) (X Y Z),
    IsoA (mul q (mul p X Y) Z) (mul s X (mul r Y Z))
  braid : ∀ {a b c} (p : PCut a b c) (X Y),
    IsoA (mul p X Y) (mul p.flip Y X)

namespace GrSym

variable {μ : GrMul C}

/-- Symmetric semigroupal axioms. -/
structure Coherent (T : GrSym μ) : Prop where
  assoc_nat : ∀ {a b c ab bc abc} (p : PCut a b ab) (q : PCut ab c abc)
    (r : PCut b c bc) (s : PCut a bc abc)
    {X X' Y Y' Z Z'} (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z'),
    (μ q).map ((μ p).map f g) h ≫ₐ (T.assoc p q r s _ _ _).hom =
    (T.assoc p q r s _ _ _).hom ≫ₐ (μ s).map f ((μ r).map g h)
  braid_nat : ∀ {a b c} (p : PCut a b c) {X X' Y Y'} (f : Mor X X') (g : Mor Y Y'),
    (μ p).map f g ≫ₐ (T.braid p _ _).hom =
    (T.braid p _ _).hom ≫ₐ (μ p.flip).map g f
  pentagon : ∀ {a b c d ab bc cd abc bcd abcd}
    (p : PCut a b ab) (q : PCut b c bc) (r : PCut c d cd)
    (s : PCut ab c abc) (t : PCut a bc abc) (u : PCut bc d bcd) (v : PCut b cd bcd)
    (x : PCut abc d abcd) (y : PCut ab cd abcd) (z : PCut a bcd abcd)
    (W X Y Z),
    (μ x).map (T.assoc p s q t W X Y).hom (aid Z) ≫ₐ
      (T.assoc t x u z W _ Z).hom ≫ₐ (μ z).map (aid W) (T.assoc q u r v X Y Z).hom =
    (T.assoc s x r y _ Y Z).hom ≫ₐ (T.assoc p y v z W X _).hom
  hexagon : ∀ {a b c ab bc ac abc} (p : PCut a b ab) (q : PCut ab c abc)
    (r : PCut b c bc) (s : PCut a bc abc) (t : PCut a c ac) (u : PCut b ac abc)
    (X Y Z),
    (T.assoc p q r s X Y Z).hom ≫ₐ (T.braid s X _).hom ≫ₐ
      (T.assoc r s.flip t.flip u Y Z X).hom =
    (μ q).map (T.braid p X Y).hom (aid Z) ≫ₐ
      (T.assoc p.flip q t u Y X Z).hom ≫ₐ (μ u).map (aid Y) (T.braid t X Z).hom
  symmetry : ∀ {a b c} (p : PCut a b c) (X Y),
    (T.braid p X Y).hom ≫ₐ (T.braid p.flip Y X).hom = aid _

end GrSym

end OAI.NumberTheory.Langlands.Fock
