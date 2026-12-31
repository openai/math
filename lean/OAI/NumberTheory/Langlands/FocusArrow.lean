module

import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber

/-!
# Chamber mechanics of the focus arrow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} (v : Place R) (a b : ℝ) {A U V : R.B} {g : Mor U V}

/-- Cylinder in front of an epimorphism maps onto the cylinder. -/
theorem cyl_red_epi (h : (R.obj.map g).Epic) (p : (v.redPP a b).pred A) :
    (v.redPP a b).map (A ◁ₐ g) ((v.redTensor a b).cyl U p) =
      (v.redTensor a b).cyl V p := by
  rw [redTensor_cyl, redTensor_cyl]
  change (((R.obj A) ◁ₐ R.obj.map g) ▷ₐ v.window a b).push _ = _
  have he := tSwapRight_nat (aid (R.obj A)) (aid (v.window a b)) (R.obj.map g)
  rw [tMap_aid] at he
  rw [← Mor.seq_push, ← he, Mor.seq_push]
  apply congrArg (_root_.OAI.NumberTheory.Langlands.Mor.push _)
  change Sb ((R.obj A) ⊗ₒ v.window a b) at p
  change Mor.push _ (p.incl ▷ₐ _).range = (p.incl ▷ₐ _).range
  have ee : (p.incl ▷ₐ _ ≫ₐ _ ◁ₐ R.obj.map g) = (_ ◁ₐ R.obj.map g ≫ₐ p.incl ▷ₐ _) := by
    simp only [← tMap_seq, Mor.seq_aid, Mor.aid_seq]
  rw [← Mor.range_seq, ee]
  exact ((R.rightExact_left p.obj).map_epic h).range_seq _

variable {v} [RankQuotients.{0}]

theorem Eval.cyl_epi (e : v.Eval) (h : (R.obj.map g).Epic)
    (p : (e.chamber a b).pred A) :
    (e.chamber a b).map (A ◁ₐ g) ((e.chamberTensor a b).cyl U p) =
      (e.chamberTensor a b).cyl V p := by
  obtain ⟨p,rfl⟩ := (e.Q a b).surj p
  rw [← e.Q_cyl, ← e.Q_cyl, ← (e.Q a b).app_map, v.cyl_red_epi a b h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac
open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {W X Y : C}

theorem WinRead.Good.sp_lcyl {p : WinRead S} {d} (good : p.Good d) (X : C)
    (k : S.pred W) :
    p.sp (S.ten.lcyl X k) = p.ten.lcyl X (p.sp k) := by
  rw [TensorPP.lcyl, TensorPP.lcyl, ← good.sp_cyl]
  exact good.obs.sp_map_iso ..

namespace Focus

variable {R : Arith} (F : TFun C R.B) {Q : R.B}
    (g : Mor (F W) Q)

/-- The focus arrow with a spectator. -/
def arrow (X : C) : Mor (F (X ⊗ₒ W)) (F X ⊗ₒ Q) :=
  (F.mul X W).inv ≫ₐ F X ◁ₐ g

theorem arrow_nat (a : Mor X Y) :
    F.map (a ▷ₐ W) ≫ₐ arrow F g Y = arrow F g X ≫ₐ (F.map a ▷ₐ Q) := by
  unfold arrow
  rw [← Mor.seq_assoc, F.mul_inv_nat, AF.map_aid, Mor.seq_assoc, Mor.seq_assoc]
  simp only [← tMap_seq, Mor.seq_aid, Mor.aid_seq]

variable [RankQuotients.{0}] {v : R.Place} (e : v.Eval) (a b : ℝ)

theorem arrow_pre_bot (X : C) :
    (e.chamber a b).pre (arrow F g X) ⊥ =
      ((e.chamberTensor a b).pull F).lcyl X ((e.chamber a b).pre g ⊥) := by
  rw [arrow, PP.pre_seq, TensorPP.pull_lcyl, TensorPP.lcyl_pre,
    TensorPP.lcyl_bot, PP.map_hom]

theorem arrow_cyl (h : (R.obj.map g).Epic)
    (p : (e.chamber a b).pred (F X)) :
    (e.chamber a b).map (arrow F g X) (((e.chamberTensor a b).pull F).cyl W p) =
      (e.chamberTensor a b).cyl Q p := by
  rw [TensorPP.pull_cyl, arrow, PP.map_seq, ← PP.map_seq _ (F.mul X W).hom,
    IsoA.hom_inv, PP.map_aid, e.cyl_epi _ _ h]

end Focus
end OAI.NumberTheory.Langlands.FundamentalCurve
