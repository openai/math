module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalSquareAPI.SquareAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Induced
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

/-!
# Comparison on bundles for a square of diagonal and induced maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Square

open scoped Ac


variable {I : Type} {U : UFrame I} {R S T T' : Arith} {p : Passage U (fun _ => R) T}
  {q : Passage U (fun _ => S) T'}

open Bridge

theorem bridge_tensor {a : Map R T} (d : Diagonal p a) (X Y : R.Bundle) :
    ((d.bridge X).tensor (d.bridge Y)).mor (d.bridge (X.tensor Y)) (fun _ => aid _) =
      (a.tc.mul _ _).hom := by
  rw [d.tensor, ← comp_hom, comp_via]

theorem bridge_unit {a : Map R T} (d : Diagonal p a) :
    p.unit.mor (d.bridge R.unit) (fun _ => aid _) = a.tc.unit.hom := by
  rw [d.unit, ← comp_hom, comp_via]

variable {a : Map R S} {b : Map R T} {c : Map S T'} {m : Map T T'}
  (d : Diagonal p b) (d' : Diagonal q c) (u : Induced (fun _ => a) p q m)

def cmp (X : R.Bundle) :
    IsoA (m.c (b.c X.obj)) (c.c (a.c X.obj)) :=
  (u.bridge (d.bridge X)).comp (d'.bridge (a.bundle X))

theorem natural (X Y : R.Bundle) (f : Mor X.obj Y.obj) :
    m.c.map (b.c.map f) ≫ₐ (cmp d d' u Y).hom =
      (cmp d d' u X).hom ≫ₐ c.c.map (a.c.map f) := by
  rw [← d.mor X Y f, ← u.mor, ← d'.mor (a.bundle X) (a.bundle Y),
    cmp, cmp, comp_hom, comp_hom, ← mor_seq, ← mor_seq]
  simp only [Mor.seq_aid, Mor.aid_seq]

theorem mul (X Y : R.Bundle) :
    (m.tc.mul _ _).hom ≫ₐ m.c.map (b.tc.mul _ _).hom ≫ₐ
      (cmp d d' u (X.tensor Y)).hom =
      (cmp d d' u X).hom ⊗ₐ (cmp d d' u Y).hom ≫ₐ (c.tc.mul _ _).hom ≫ₐ
        c.c.map (a.tc.mul _ _).hom := by
  erw [← u.tensor (d.bridge X) (d.bridge Y), ← bridge_tensor d X Y,
    ← u.mor, ← bridge_tensor d' (a.bundle X) (a.bundle Y),
    ← d'.mor ((a.bundle X).tensor (a.bundle Y)) (a.bundle (X.tensor Y)),
    cmp, cmp, cmp, comp_hom, comp_hom, comp_hom, ← mor_tMap,
    ← mor_seq, ← mor_seq, ← mor_seq, ← mor_seq]
  apply congrArg
  funext
  erw [AF.map_aid, Mor.seq_aid, tMap_aid, Mor.aid_seq, Mor.aid_seq, Mor.seq_aid]

theorem unit :
    m.tc.unit.hom ≫ₐ m.c.map b.tc.unit.hom ≫ₐ (cmp d d' u R.unit).hom =
      c.tc.unit.hom ≫ₐ c.c.map a.tc.unit.hom := by
  erw [← u.unit, ← bridge_unit d, ← u.mor, ← bridge_unit d',
    ← d'.mor S.unit (a.bundle R.unit), cmp, comp_hom,
    ← mor_seq, ← mor_seq, ← mor_seq]
  apply congrArg
  funext
  erw [AF.map_aid, Mor.seq_aid, Mor.aid_seq, Mor.seq_aid]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Square
