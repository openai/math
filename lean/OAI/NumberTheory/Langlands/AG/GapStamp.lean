module

public import OAI.NumberTheory.Langlands.AG.Op.Gap
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.StampOps
public import OAI.NumberTheory.Langlands.AG.EulerOn
public import OAI.NumberTheory.Langlands.AG.EO.Euler
import OAI.NumberTheory.Langlands.AG.KoszETensor
public import OAI.NumberTheory.Langlands.AG.QC.DualIso

/-!
# Cut gap pulled to a stamping line
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k]

lemma QIdeal.Stamp.sec_ofSec {X : Space k} (L : QC.Line X) (s : L.sheaf.Sec) :
    (ofSec L s).sec = s.map (QC.bidualIso L.bund).hom := by
  ext A x
  apply LinearMap.ext
  intro φ
  exact (app_ofSec ..).trans (QC.happ_bidualIso (E := L.bund) _ φ).symm

variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatAPI k] [CycleAPI k] [TotalChowAPI k] [EulerOnAPI k]
  [ChowCharge k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [ChargeAPI k] [WK.StackAPI k] [StampChargeAPI k]

lemma Op.UGap.pull_stamp
    {X Y X' Y' : Space k} {f : Y ⟶ X} {f' : Y' ⟶ X'} {a : X' ⟶ X} {b : Y' ⟶ Y}
    {H : GD Y'} (sq : IsPullback b f' f a) {u : Op f}
    (L : QC.Line Y) (s : L.sheaf.Sec) (h : u.UGap (eulerOn s s.zeroSet))
    (e : EStamp H) (id : e.stamp = QIdeal.Stamp.ofSec (L.pull b) (s.pull b)) :
    (u.base sq).Gap (EO.op (EO.euler e Set.Subset.rfl)) := by
  erw [EO.op_euler e.closed_supp, ← e.zero_sec, id, QIdeal.Stamp.sec_ofSec]
  erw [QC.Sec.zeroSet_iso, QC.Sec.zeroSet_pull]
  have c := s.isClosed_zeroSet L.isLine.isBundle
  erw [eulerOn_iso _ (L.pull b).isLine _ (c.preimage (continuous_ptMap b)),
    ← eulerOn_base L.isLine _ _ c Set.Subset.rfl]
  exact h sq _

end OAI.NumberTheory.Langlands.AG
