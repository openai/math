module

public import OAI.NumberTheory.Langlands.StageBand
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Scores
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ID
import OAI.NumberTheory.Langlands.StrictPoint
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Funnel arrows are firm comparisons
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip

open FundamentalCurve Tower Level
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
variable {X : B.R.N}

set_option backward.isDefEq.respectTransparency.types false in
lemma Thick.point {A : L.Funnel X} (h : A.Thick) (P : PointFunctor L.H) :
    (P.F.map A.oa).Epic := by
  rw [P.epic_iff]
  refine le_antisymm (P.point.arrow_le_tgt _) (le_of_not_gt fun lt => ?_)
  have e (Y : L.H.B) : P.point (L.H.obj Y) = Bundle.rank Y :=
    (P.point.apply_bundle (Bundle.obj Y)).trans (Bundle.rank_eq_rk _).symm
  obtain ⟨Y,f,hY,hf⟩ := h _ (lt.trans_eq (e _))
  have a := P.point.read
  exact hY.not_ge <| le_of_eq_of_le ((a.rk_epic hf).trans (e Y)).symm (a.rk_seq_le_left ..)

lemma Epic.point {A : L.Funnel X} (h : A.Epic) (P : PointFunctor L.H) :
    (P.F.map (L.H.obj.map (enter A.arrow))).Monic := by
  have w := wing_enter A.arrow
  have b (Y : L.H.B) : IsBundle (L.H.obj Y) := Bundle.isBundle _
  exact (P.short (X := L.H.obj A.pit) (Y := L.H.obj _) (Z := L.H.obj _)
    ⟨w.mono,w.exact,h⟩).monic

public lemma pipe_ker (A : L.Funnel X) (i : Cuff A.slot) :
    (B.R.ng.map (L.liftArrow (A.pipe i))).ker = A.index := by
  erw [← L.liftCut_ker]
  have e : (A.pipe i).ker = A.teeth := by
    unfold pipe
    erw [Mor.ker_seq,i.wrap.hom_monic.ker,Mor.pull_bot]
    rfl
  erw [e]
  rfl


public lemma rootIn_image (A : L.Funnel X) (j : Cuff A.pit) :
    (B.R.ng.map (L.liftArrow (A.rootIn j))).range = A.index := by
  erw [← L.liftCut_range]
  suffices (A.rootIn j).range = A.teeth by erw [this]; rfl
  unfold rootIn
  erw [Mor.range_seq,j.wrap.inv_epic.range,Mor.push_top]
  refine (Bundle.fiber_range A.pit (L.wire X) A.oa.ker.incl).symm.trans ?_
  erw [Sb.range_incl]
  exact Bundle.fiber_ker (L.wire X) A.slot A.oa

variable [SecondCountableTopology T.K] [L.CoreScores]

public lemma pipe_firm {A : L.Funnel X} (i : Cuff A.slot) (h : A.Thick) :
    L.wires.FirmOut (L.liftArrow (A.pipe i)) := by
  refine (L.steady_liftArrow_iff ..).mpr ⟨A.pipe_strict i,fun x => ?_⟩
  suffices (x.rep.specArrow _ _ (A.pipe i)).Epic by
    rw [x.rep.specEpic ((A.pipe_strict i).strictAt _),Point.rep_point] at this
    exact this.trans i.spool.size_tag.symm
  have u := (Bundle.strict_map (L.wire X) A.slot A.oa).strictAt x.rep.point
  have e := x.rep.specSeq u (i.ok.hom.strictAt _)
  unfold pipe
  erw [e,x.rep.specMap]
  exact (h.point _).seq (x.rep.specIso i.ok).hom_epic

public lemma rootIn_firm {A : L.Funnel X} (j : Cuff A.pit) (h : A.Epic) :
    L.wires.FirmIn (L.liftArrow (A.rootIn j)) := by
  refine (L.steady_liftArrow_iff ..).mpr ⟨A.rootIn_strict j,fun x => ?_⟩
  suffices (x.rep.specArrow _ _ (A.rootIn j)).Monic by
    rw [x.rep.specMono ((A.rootIn_strict j).strictAt _),Point.rep_point] at this
    exact this.trans j.spool.size_tag.symm
  have u := (Bundle.strict_map A.pit (L.wire X)
    (L.H.obj.map (enter A.arrow))).strictAt x.rep.point
  have e := x.rep.specSeq (j.ok.inv.strictAt _) u
  unfold rootIn
  erw [e,x.rep.specMap]
  exact (x.rep.specIso j.ok).inv_monic.seq (h.point _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip
