module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveContactPersistence.ContactPersistence
public import OAI.NumberTheory.Langlands.FundamentalCurve.Project
public import OAI.NumberTheory.Langlands.BraidPersistence
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
import OAI.NumberTheory.Langlands.TimeGroup.LiftMeasure

/-!
# Corresponding evaluations give unchanged contacts
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open ArithmeticIntersections Arith _root_.MeasureTheory Tower.Level

theorem persistence [TowerPersistenceAPI] [HaveContactDepth]
    [ContactPersistenceAPI] [CompactPersistenceAPI] :
    HaveContactPersistence where
  persists := by
    intro B B' _ _ T _ L m h hp v e
    let S := T.map B' m
    have : S.Valid := T.map_valid h hp
    let f := m.eval (B.compact v) (B'.compact v) e
    have hl (q : LieQuotient T.K) :
        (lie q : S.Level).contact ((lie q : S.Level).compactPt v e) =
          (lie q : T.Level).contact ((lie q : T.Level).compactPt v f) := by
      rw [contact_eq_contactOn]
      refine (S.proj_motion q).contactOn_eq (S.isLevel q) v e
        ((lie q : T.Level).compactPt v f).good_contact.finite.zero ?_
      intro b hb
      rw [(HaveContactDepth.reads (T := T) q v f).reads hb]
      exact ((hp.keepContact h (T.isLevel q)).depth (hp.keepCompact h v) e
        ((contactLaw (T.isLevel q)).cone hb)).symm
    cases L with
    | lie q =>
      exact (hl q).trans Measure.map_id.symm
    | full =>
      suffices (full : S.Level).contact ((full : S.Level).compactPt v e) =
          (full : T.Level).contact ((full : T.Level).compactPt v f)
        from this.trans Measure.map_id.symm
      refine TimeGroup.measure_ext_proj
        ((full : S.Level).compactPt v e).good_contact.finite
        ((full : T.Level).compactPt v f).good_contact.finite.zero ?_
      intro q
      exact (contact_map (lie q : S.Level).le_full v e).symm.trans
        ((hl q).trans (contact_map (lie q : T.Level).le_full v f))

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact
