module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Cases
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.UnitPP
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Amplification by unit-array vs arrays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace TapeMap.ArrayIso

open CategoryTheory.Langlands

open Arith Packet
open scoped Ac

variable {R : Arith}

abbrev u : AF Mat R.C := R.unit.arrays.seq R.obj
abbrev ur (X : R.C) : AF Mat R.C := u.seq (tRight X)

/-- Amplification as array on general array systems. -/
def amp (F : AF Mat R.C) (k : Mat) :
    IsoA (u k ⊗ₒ F Mat.one) (F k) :=
  Mat.liftIso (ur _) F (tLUnit _) k


variable (F G : AF Mat R.C) (k : Mat)

private theorem amp_proj (i : Idx k) :
    (amp F k).hom ≫ₐ F.map (Mat.pr i) =
    u.map (Mat.pr i) ▷ₐ (F Mat.one) ≫ₐ (tLUnit (F Mat.one)).hom :=
  Mat.lift_pr (ur (F Mat.one)) F (tLUnit _).hom i

theorem carries_amp (f : Mor (F Mat.one) (G Mat.one)) :
    (tLeft (u k)).Carries (amp F k) (amp G k) f (Mat.lift F G f k) := by
  apply Mat.ext_pr G
  intro i
  change (u k ◁ₐ f ≫ₐ (amp G k).hom) ≫ₐ G.map (Mat.pr i) = _
  erw [Mor.seq_assoc, Mor.seq_assoc, amp_proj, ← Mor.seq_assoc, wl_seq_wr,
    ← wr_seq_wl, Mor.seq_assoc, Mat.lift_pr, ← Mor.seq_assoc _ _ f,
    amp_proj, Mor.seq_assoc]
  erw [← tLUnit_nat]
  rfl

private theorem amp_whisker (X : R.C) :
    (tAssoc (u k) (F Mat.one) X).inv ≫ₐ (amp F k).hom ▷ₐ X =
    (amp (F.seq (tRight X)) k).hom := by
  apply Mat.ext_pr (F.seq (tRight X))
  intro i
  erw [Mor.seq_assoc, amp_proj]
  change _ ≫ₐ _ ≫ₐ F.map (Mat.pr i) ▷ₐ X =
    u.map (Mat.pr i) ▷ₐ _ ≫ₐ (tLUnit (F Mat.one ⊗ₒ X)).hom
  erw [← wr_seq, amp_proj, wr_seq]
  erw [← tAssoc_tLUnit, ← Mor.seq_assoc _ (tAssoc (tUnit _) _ _).hom, tAssoc_nat₁,
    Mor.seq_assoc, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]
  rfl

variable (A : R.Bundle)

/-- Amplification by unit array vs. array. -/
def ampIso : IsoA ((R.unit.array k).tensorLeft.c A.obj) (A.array k).obj :=
  amp (A.arrays.seq R.obj) k

theorem cmp_ampIso (v : R.Place) (a b : ℝ) :
    (Reduct.amplify (R.unit.array k) v).cmp a b (ampIso k A) =
    amp ((A.arrays.seq R.obj).seq (v.reduce a b)) k :=
  IsoA.ext (amp_whisker (A.arrays.seq R.obj) k (v.window a b))

end TapeMap.ArrayIso
end OAI.NumberTheory.Langlands.ArithmeticIntersections
