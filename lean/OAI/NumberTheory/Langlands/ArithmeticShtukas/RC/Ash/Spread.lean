module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Ash
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Left amplifications of fresh arrows commute with reading via roofs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Ash

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} (s : (Map.id R).Spec)

abbrev addL (Y : R.C) : AF (Ash R) (Ash R) :=
  (Map.id R).freshSub.lift ((ashInc R).seq (tLeft Y)) fun z =>
    ((Map.id R).isFresh_disjIncl z |>.tensor Y).of_monic (tBraid ..).hom_monic

def braid (Y : R.C) : AI (padBy Y) (addL Y) where
  app _ := (Map.id R).freshSub.liftIso (tBraid ..)
  natural f := tBraid_nat ((ashInc R).map f) (aid Y)

include s in
theorem addL_scales (Y : R.C) : (addL Y).Scales (R.rk Y) :=
  (by_scales s Y).of_iso (braid Y)

variable {z : Ash R}

def groupL (Y : R.C) (z : Ash R) (X : R.C) :
    IsoA (pad (addL Y z) X) (addL Y (pad z X)) :=
  (Map.id R).freshSub.liftIso (tAssoc ..)

variable {A B P : R.C}

def spread (Y : R.C) (f : Mor (pad z A) (pad z B)) :
    Mor (pad (addL Y z) A) (pad (addL Y z) B) :=
  (groupL ..).hom ≫ₐ (addL Y).map f ≫ₐ (groupL ..).inv


theorem spread_seq (Y : R.C) (f : Mor (pad z A) (pad z B)) (g : Mor (pad z B) (pad z P)) :
    spread Y (f ≫ₐ g) = spread Y f ≫ₐ spread Y g := by simp [spread]

theorem spread_map (Y : R.C) (z : Ash R) (f : Mor A B) :
    spread Y ((padMap z).map f) = (padMap (addL Y z)).map f := by
  change (tAssoc Y (ashInc R z) A).hom ≫ₐ Y ◁ₐ (ashInc R z ◁ₐ f) ≫ₐ (tAssoc ..).inv =
    (Y ⊗ₒ ashInc R z) ◁ₐ f
  strings

theorem spread_sub (Y : R.C) (f g : Mor (pad z A) (pad z B)) :
    spread Y (f - g) = spread Y f - spread Y g := by simp [spread,Mor.sub_seq,Mor.seq_sub]

include s in
theorem spread_rk (Y : R.C) (f : Mor (pad z A) (pad z B)) :
    (len _).rk (spread Y f) = R.rk Y * (len _).rk f := by
  rw [spread, Length.rk_epic_seq _ (IsoA.hom_epic _),
    Length.rk_seq_monic _ _ (IsoA.inv_monic _)]
  exact (addL_scales s Y).rk_mul f


theorem spread_read (Y : R.C) (z : Ash R)
    {f : Mor (R.η A) (R.η B)} {d : Mor P A} {a : Mor P B}
    (i : (R.η.map d).IsIso) (h : R.η.map d ≫ₐ f = R.η.map a) :
    spread Y (read s z f) = read s (addL Y z) f := by
  apply (pad_iso s (addL Y z) i).cancel_left.mp
  rw [read_roof s _ h, ← spread_map, ← spread_seq, read_roof s z h, spread_map]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Ash
