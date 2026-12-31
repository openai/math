module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-! Rank gap lemmas for specializing at the chosen primes. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith
open scoped Ac

variable {R : Arith}

section

variable {X Y : R.C} [IsTorsion X] [IsTorsion Y]

namespace Arith

lemma torsion_gap_gc (f : Mor X Y) (U : Sb X) (V : Sb Y) :
    gap (f.push U) V = gap U (f.pull V) := by
  have le : f.ker ≤ f.pull V := by rw [← f.pull_bot]; exact f.pull_mono bot_le
  rw [gap, ← f.push_inf_pull, rk_sb, rk_sb, deg_push, deg_push, inf_assoc,
    inf_eq_right.mpr le, sub_sub_sub_cancel_right]
  rfl

lemma torsion_gap_pull (f : Mor X Y) (U V : Sb Y) :
    gap (f.pull U) (f.pull V) ≤ gap U V := by
  rw [← torsion_gap_gc]
  exact gap_mono_left (Mor.push_le_iff.mpr le_rfl) V

lemma torsion_gap_push (f : Mor X Y) (U V : Sb X) :
    gap (f.push U) (f.push V) ≤ gap U V := by
  rw [torsion_gap_gc]
  exact gap_anti_right (Mor.push_le_iff.mp le_rfl) U

lemma torsion_codim_pull {f : Mor X Y} (ep : f.Epic) (U : Sb Y) :
    Ranked.rk (⊤ : Sb X) - Ranked.rk (f.pull U) =
      Ranked.rk (⊤ : Sb Y) - Ranked.rk U := by
  simpa only [Mor.push_top, ep.range, gap, top_inf_eq] using (torsion_gap_gc f ⊤ U).symm

end Arith
end

namespace PrimePlaces.ValidOn

variable {P : PrimePlaces R} {s : Set Nat.Primes} (v : P.ValidOn s)
variable {p : Nat.Primes} (hp : p ∈ s)
include v hp

lemma rk_sp (a b) (A : R.Bundle) (X : A.Cut) :
    rk (P.sp p a b A X) = width a b * rk X := by
  have := v.spec hp
  have h := Specialization.Good.len_sp' (s := P.spec p) a b A X
  rw [Place.len, v.weight hp, div_one] at h
  exact h

lemma rk_top (a b) (A : R.Bundle) :
    rk (⊤ : Sb (P.reduce p a b A.obj)) = width a b * rk (⊤ : A.Cut) := by
  rw [rk_sb_top, Place.deg_reduce, v.weight hp,one_mul,Sb.rk_top]
  exact congrArg _ (R.rank_iso A.iso)

lemma codim_sp (a b) (A : R.Bundle) (X : A.Cut) :
    rk (⊤ : Sb (P.reduce p a b A.obj)) - rk (P.sp p a b A X) =
      width a b * (rk (⊤ : A.Cut) - rk X) := by
  rw [v.rk_sp hp,v.rk_top hp,mul_sub]

lemma sp_top (a b) (A : R.Bundle) : P.sp p a b A ⊤ = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [v.rk_sp hp,v.rk_top hp]

lemma sp_bot (a b) (A : R.Bundle) : P.sp p a b A ⊥ = ⊥ := by
  symm
  refine eq_of_le_of_rk_ge bot_le ?_
  rw [v.rk_sp hp,Sb.rk_bot,mul_zero,rk_sb_bot]

lemma push_sp_le (a b) {A B : R.Bundle} {X : A.Cut} {Y : B.Cut}
    (f : Mor A.obj B.obj) (h : (A.map B f).push X ≤ Y) :
    ((P.reduce p a b).map f).push (P.sp p a b A X) ≤ P.sp p a b B Y := by
  have := v.spec hp
  exact Specialization.Good.push_sp_le' (s := P.spec p) _ _ _ _ f h

lemma sp_mono (a b) (A : R.Bundle) : Monotone (P.sp p a b A) := by
  intro X Y h
  simpa using v.push_sp_le hp a b (A := A) (B := A) (X := X) (Y := Y) (aid _) (by simpa)

lemma gap_sp (a b) (A : R.Bundle) (X Y : A.Cut) :
    gap (P.sp p a b A X) (P.sp p a b A Y) ≤ width a b * gap X Y := by
  rw [gap,v.rk_sp hp,gap,mul_sub, ← v.rk_sp hp _ _ _ (X ⊓ Y)]
  exact sub_le_sub_left (rk_mono (le_inf (v.sp_mono hp _ _ _ inf_le_left)
    (v.sp_mono hp _ _ _ inf_le_right))) _

lemma sp_pull {a b} {A B : R.Bundle} (f : Mor A.obj B.obj)
    (ep : ((P.reduce p a b).map f).Epic) (Y : B.Cut) :
    P.sp p a b A ((A.map B f).pull Y) =
      ((P.reduce p a b).map f).pull (P.sp p a b B Y) := by
  refine eq_of_le_of_rk_ge (Mor.push_le_iff.mp
    (v.push_sp_le hp _ _ f (Mor.push_le_iff.mpr le_rfl))) ?_
  apply sub_le_sub_iff_left (rk (⊤ : Sb (P.reduce p a b A.obj))) |>.mp
  rw [torsion_codim_pull ep, v.codim_sp hp, v.codim_sp hp]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ width a b from le_max_right ..)
  have le : gap ((A.map B f).push ⊤) Y ≤ gap ⊤ Y := gap_mono_left le_top Y
  rwa [Mor.gap_gc,gap,gap,top_inf_eq,top_inf_eq] at le

end PrimePlaces.ValidOn

end OAI.NumberTheory.Langlands.ArithmeticIntersections
