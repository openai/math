module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Emit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Flame

/-!
# The activated wire at each jet

Formula for `Sheet.tap` and its regular prefixes, directly in terms
of restriction of dressed raw cells and arithmetic evaluation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet

open _root_.CategoryTheory CategoryTheory
open P4 Wide Common

variable {C : Context} (D : Sheet C) (a : Spokes) (M : FAb)

/-- Activation on the regular jet. -/
def kindling (v : Place ℚ) : D.W.obj M.obj ⟶ ((D.wide a M).band v).J 0 :=
  ((D.ember a M).view v).toJet (D.ember_depth a M v)

/-- Prefix in the raw system. -/
abbrev rawPrefix (v : Place ℚ) (l : ℝ) : D.lamp ⟶ ((D.source a).band v).B 0 l :=
  D.lampDress.res (((D.ribbon a).wire C).dressB v 0 l)

/-- Formula on regular jet prefixes. -/
@[reassoc] lemma kindling_eval (h : Valid C a) (v l) :
    D.kindling a M v ≫ ((D.wide a M).band v).jetπ 0 l ≫ (D.evalB a M v 0 l).hom =
      (D.litAt M.obj).hom ≫ (C.R.eval.obj M.obj).map (D.rawPrefix a v l) := by
  rw [kindling, Band.Local.toJet_π_assoc, ember_evalB, spark_prefix (D.grants h)]

@[reassoc] lemma seed_ember :
    (D.seed a).app M ≫ ((D.wide a M).mero (Splaces ℚ ∅)).arrow = (D.ember a M).toTotal := by
  rw [seed_eq]
  exact D.coal_arrow a M

@[reassoc] lemma kindling_ι (v) :
    D.kindling a M v ≫ ((D.wide a M).band v).jetι 0 =
      (D.seed a).app M ≫ (D.wide a M).loc (Splaces ℚ ∅) v := by
  rw [kindling, Band.Local.toJet_ι, loc, seed_ember_assoc]
  exact (Global.toTotal_expand ..).symm

@[reassoc] lemma kindling_tap {v} (a : Wheel C (.laur v)) (M) :
    D.kindling a.val M v ≫ ((D.wide a.val M).band v).jetι 0 = D.tap a M := by
  rw [kindling_ι]
  unfold tap supply
  rw [NatTrans.comp_app]
  congr 1
  exact (Node.jump_laur ..).symm

lemma kindling_disc {p} (a : Wheel C (.disc p)) (M) :
    D.kindling a.val M (.finite (ratPlace p)) = D.tap a M := by
  unfold tap supply
  rw [NatTrans.comp_app]
  let v := Place.finite (ratPlace p)
  change _ = (D.seed a.val).app M ≫ Node.jump (D.wide a.val M) (Node.disc p).glob_empty_le
  erw [Node.jump_disc, ← cancel_mono (((D.wide a.val M).band v).jetι 0),
    kindling_ι, Category.assoc, locJet_ι]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet
