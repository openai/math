module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.DisjSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Present
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Notations for fresh specialization -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

abbrev Ash (R : Arith) := (Map.id R).Disj

abbrev ashInc (R : Arith) := (Map.id R).disjIncl

/-- Fresh object extended by a coherent factor, in literal coordinates. -/
abbrev pad (z : Ash R) (X : R.C) : Ash R :=
  (Map.id R).disjAction z X

abbrev padMap (z : Ash R) := (Map.id R).disjAction.left z
abbrev padBy (X : R.C) := (Map.id R).disjAction.right X

theorem ash_len (z : Ash R) : len _ z = R.deg (ashInc R z) := rfl

theorem ash_exact : (ashInc R).Exact := (Map.id R).freshSub.incl_exact

theorem ash_co {z w : Ash R} (f : Mor z w) :
    R.deg (co ((ashInc R).map f)) = len _ w - (len _).rk f := by
  rw [R.deg_iso (((present f).map ash_exact.rightExact).iso), ← ash_len]
  exact eq_sub_of_add_eq' ((len _).sb_add_quot f.range)

namespace Ash

variable (s : (Map.id R).Spec)
    (z : Ash R) {X Y P : R.C}

def read (f : Mor (R.η X) (R.η Y)) : Mor (pad z X) (pad z Y) :=
  (s.move z X).inv ≫ₐ (s.act.left z).map f ≫ₐ (s.move z Y).hom


theorem read_move (f : Mor (R.η X) (R.η Y)) :
    (s.act.left z).map f ≫ₐ (s.move z Y).hom = (s.move z X).hom ≫ₐ read s z f := by
  simp [read]

theorem move_integral (f : Mor X Y) :
    (s.act.left z).map (R.η.map f) ≫ₐ (s.move z Y).hom =
      (s.move z X).hom ≫ₐ (padMap z).map f :=
  s.natural (aid z) f

theorem read_integral (f : Mor X Y) :
    read s z (R.η.map f) = (padMap z).map f := by
  rw [read,move_integral,IsoA.inv_hom_seq]

theorem read_seq (f : Mor (R.η X) (R.η Y)) (g : Mor (R.η Y) (R.η P)) :
    read s z (f ≫ₐ g) = read s z f ≫ₐ read s z g := by
  simp [read]

theorem read_add (f g : Mor (R.η X) (R.η Y)) :
    read s z (f + g) = read s z f + read s z g := by
  simp [read,Mor.add_seq,Mor.seq_add]

theorem read_iso {f : Mor (R.η X) (R.η Y)} (h : f.IsIso) : (read s z f).IsIso :=
  (IsoA.inv_isIso _).seq (((s.act.left z).map_isIso h).seq (IsoA.hom_isIso _))


theorem read_roof {f : Mor (R.η X) (R.η Y)} {d : Mor P X} {a : Mor P Y}
    (h : R.η.map d ≫ₐ f = R.η.map a) :
    (padMap z).map d ≫ₐ read s z f = (padMap z).map a := by
  rw [← read_integral s, ← read_seq,h,read_integral]

def byIso (X : R.C) : AI (s.act.right (R.η X)) (padBy X) where
  app z := s.move z X
  natural f := by
    have h := s.natural f (aid X)
    rw [AF.map_aid] at h
    exact h

include s

theorem pad_iso {f : Mor X Y} (h : (R.η.map f).IsIso) : ((padMap z).map f).IsIso := by
  rw [← read_integral s]
  exact read_iso s z h

theorem by_scales (X : R.C) : (padBy X).Scales (R.rk X) :=
  (s.measured.right_scales _).of_iso (byIso s X)

theorem pad_len (X : R.C) : len _ (pad z X) = R.rk X * len _ z :=
  (by_scales s X).len_mul z

end Ash
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
