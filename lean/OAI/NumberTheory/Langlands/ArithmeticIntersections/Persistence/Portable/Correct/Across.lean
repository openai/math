module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.ShotRay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Residues
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel.ActiveHeat
import OAI.NumberTheory.Langlands.SectorAPI

/-! # Physical flags agree across coefficient fields -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Correct
open Arith Meters
open scoped NNReal

variable [HaveSun] [EvalRank] [Meters.Narrow]
    {B : Base} [B.Regular] [Full B.R] [Grouping B.R] [GroupingEval B.R]
    {T : PlaceTower} {P : Portable B T} (h : P.Correct) (w : PosReal)
include h

lemma hereAt_enlargeTo {p} (ω : (B.prime p).Eval)
    (r : Reading) {K : GField} (i : r.F ≤ K) (t : ℝ≥0) (ht : 0 < t) :
    P.hereAt w ω (r.enlargeTo i) t = P.hereAt w ω r t := by
  obtain ⟨n,s⟩ := T.cofinal K
  let v : AbovePrime (T.K n) p := ⟨B.sector p ω _, B.p_sector ..⟩
  have a := (h.installed w r).catalyst p ω t (i.trans s) v ht rfl
  have b := (h.installed w (r.enlargeTo i)).catalyst p ω t s v ht rfl
  refine (a.unique ?_).symm
  intro D _ d z hm
  refine b D d z ?_
  intro x
  refine (hm x).trans (congrArg (Digit.depthMk ..) (Subtype.ext ?_))
  change algebraMap _ _ (T.emb p n v (GField.incl (i.trans s) (r.y x))) =
    algebraMap _ _ (T.emb p n v (GField.incl s (GField.incl i (r.y x))))
  congr 2
  apply (T.K n).emb.injective
  rw [GField.emb_incl, GField.emb_incl, GField.emb_incl]

lemma installation_enlargeTo [LMS.JTheory.{0}]
    (r : Reading) {K : GField} (i : r.F ≤ K) :
    P.installation w (r.enlargeTo i) = P.installation w r := by
  refine h.determined w ⟨2,Nat.prime_two⟩ r (P.installation w (r.enlargeTo i)) ?_
  intro t ht ω
  exact ((h.installed w (r.enlargeTo i)).evalSpecializes _ ω t).trans
    (congrArg _ (h.hereAt_enlargeTo w ω r i t ht))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Correct
