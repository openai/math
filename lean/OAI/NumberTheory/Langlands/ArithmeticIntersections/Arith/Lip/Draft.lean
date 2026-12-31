module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip.Blast
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Padding high credit
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip

open FundamentalCurve Tower Level
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
variable {X : B.R.N}

lemma pit_fit (C : L.Funnel X) (Z : B.R.N) :
    ∃ w, ED.Fits w ((L.horiz false).F.mul X Z).symm
      (enter (C.pad Z).arrow) ((enter C.arrow) ▷ₐ _) :=
  (wing_enter _).fits ((wing_enter _).whisker _) (b := .refl _)
    (by exact Mor.seq_aid _)

public lemma pit_iso (C : L.Funnel X) (Z : B.R.N) :
    Nonempty (IsoA (C.pad Z).pit (C.pit ⊗ₒ (L.horiz false).F Z)) := by
  obtain ⟨i,_⟩ := pit_fit C Z
  exact ⟨i⟩

public lemma credit_pad (C A : L.Funnel X)
    (Z : B.R.N) (hz : (L.wire Z).rank = 1)
    (z : L.Z) (r : ℝ) (hc : L.transverse.Credit (C.puff A z) r) :
    L.transverse.Credit ((C.pad Z).puff (A.pad Z) z) r := by
  let Y := (L.horiz false).F Z
  obtain ⟨w,e⟩ := pit_fit C Z
  obtain ⟨j,k⟩ : ((A.turn z).pad Z).Like ((A.pad Z).turn z) :=
    A.pad_send _ Z
  have k' : ((A.pad Z).turn z).arrow ≫ₐ j.inv = ((A.turn z).pad Z).arrow := by
    rw [← k,Mor.seq_assoc,j.hom_inv,Mor.seq_aid]
  have ej : ((C.pad Z).puff (A.pad Z) z) ≫ₐ j.inv =
      w.hom ≫ₐ (C.puff A z) ▷ₐ Y := by
    unfold puff
    erw [Mor.seq_assoc,k']

    change _ ≫ₐ ((L.horiz false).F.mul X Z).symm.hom ≫ₐ (A.turn z).arrow ▷ₐ Y = _
    erw [← Mor.seq_assoc,e.eq,Mor.seq_assoc,← wr_seq]
  exact (hc.wr ((Bundle.rank_eq_rk Y).symm.trans hz)).pull w j.symm ej

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip
