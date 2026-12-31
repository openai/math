module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowOrthogonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSize

/-!
# Cutting a window cylinder by a specialized rational cut

We get the full tensor expression with the saturated bundle,
giving exact behavior under arrows on the window axis, and
giving the length identity.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]
variable (a b c d : ℝ) (A B C : R.Bundle)

lemma lft_inf_sp {Y : B.Cut} (h : B.Rational Y) (X) :
    v.lft a b A B X ⊓ v.rgt a b A B (s.sp a b B Y) =
      ((v.reduce a b).map (A.obj ◁ₐ (B.sat Y).incl)).push
        (v.lft a b A h.subbundle X) := by
  have : IsBundle (B.sat Y).quot := h.isSat.2
  rw [← v.pull_lft_short a b A h.subbundle B (B.sat Y).short X,
    Mor.push_pull, s.sp_of_sat a b h]
  have eq := v.rgtMap_range A h.subbundle B
    ((v.reduce a b).map (B.sat Y).incl)
  rw [v.rgtMap_reduce] at eq
  exact congrArg (_ ⊓ ·) eq.symm

lemma rgt_inf_sp {Y : A.Cut} (h : A.Rational Y) (X) :
    v.rgt a b A B X ⊓ v.lft a b A B (s.sp a b A Y) =
      ((v.reduce a b).map ((A.sat Y).incl ▷ₐ B.obj)).push
        (v.rgt a b h.subbundle B X) := by
  have : IsBundle (A.sat Y).quot := h.isSat.2
  rw [← v.pull_rgt_short a b h.subbundle B A (A.sat Y).short X,
    Mor.push_pull, s.sp_of_sat a b h]
  have eq := v.lftMap_range h.subbundle B A
    ((v.reduce a b).map (A.sat Y).incl)
  rw [v.lftMap_reduce] at eq
  exact congrArg (_ ⊓ ·) eq.symm

lemma lftMap_inf_sp {Y : B.Cut} (h : B.Rational Y)
    (f : Mor (v.reduce a b A.obj) (v.reduce c d C.obj)) (X) :
    (v.lftMap A B C f).push (v.lft a b A B X ⊓ v.rgt a b A B (s.sp a b B Y)) =
      v.lft c d C B (f.push X) ⊓ v.rgt c d C B (s.sp c d B Y) := by
  rw [s.lft_inf_sp _ _ _ _ h, s.lft_inf_sp _ _ _ _ h, ← Mor.seq_push,
    v.lftMap_natural a b c d A h.subbundle C B (B.sat Y).incl f,
    Mor.seq_push,v.lftMap_push]

lemma rk_lft_inf_sp {Y : B.Cut} (h : B.Rational Y) (X) :
    rk (v.lft a b A B X ⊓ v.rgt a b A B (s.sp a b B Y)) =
      rk Y * rk X := by
  have mi : ((v.reduce a b).map (A.obj ◁ₐ (B.sat Y).incl)).Monic := by
    rw [← v.rgtMap_reduce a b A h.subbundle B]
    exact (IsoA.inv_monic _).seq
      (((R.exact_left _).map_monic
        (v.monic_reduce_incl _ _ _ h.isSat.2)).seq (IsoA.hom_monic _))
  rw [s.lft_inf_sp _ _ _ _ h,rk_sb,R.deg_push_of_monic mi]
  exact v.rk_lft ..

lemma rgtMap_inf_sp {Y : A.Cut} (h : A.Rational Y)
    (f : Mor (v.reduce a b B.obj) (v.reduce c d C.obj)) (X) :
    (v.rgtMap A B C f).push (v.rgt a b A B X ⊓ v.lft a b A B (s.sp a b A Y)) =
      v.rgt c d A C (f.push X) ⊓ v.lft c d A C (s.sp c d A Y) := by
  rw [s.rgt_inf_sp _ _ _ _ h, s.rgt_inf_sp _ _ _ _ h, ← Mor.seq_push,
    v.rgtMap_natural a b c d h.subbundle B C A (A.sat Y).incl f,
    Mor.seq_push,v.rgtMap_push]

lemma rk_rgt_inf_sp {Y : A.Cut} (h : A.Rational Y) (X) :
    rk (v.rgt a b A B X ⊓ v.lft a b A B (s.sp a b A Y)) =
      rk Y * rk X := by
  have mi : ((v.reduce a b).map ((A.sat Y).incl ▷ₐ B.obj)).Monic := by
    rw [← v.lftMap_reduce a b h.subbundle B A]
    exact (IsoA.inv_monic _).seq
      (((R.exact_right _).map_monic
        (v.monic_reduce_incl _ _ _ h.isSat.2)).seq (IsoA.hom_monic _))
  rw [s.rgt_inf_sp _ _ _ _ h,rk_sb,R.deg_push_of_monic mi]
  exact v.rk_rgt ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
