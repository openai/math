module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.TowerSpectrum
public import OAI.NumberTheory.Langlands.GapEvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.WspLaws.WspEval
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ChamberShort
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Tangents.TangentUniform
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryConst
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ArcPrefix
import OAI.NumberTheory.Langlands.TermSubst

/-!
# Compact window readings

At a compact point, horizontal specialization on wires lands
in clear constants and its gaps read the arithmetic evaluation tangent.
This gives short matching. Uniformity follows from monotonicity
(equivalently one can use translation).
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith Filter WinRead

namespace Tower.Level

variable [HaveSpectrum]
  {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  {L : T.Level} {X : B.R.N}

private theorem residue_wsp (x : L.CompactPt) (p : L.unary.pred X) :
    L.D.sub.incl (x.residue p) = L.D.wsp x.pt (L.D.sub.incl p) :=
  L.incl_takeCut (L.structured.wsp_mem _ (L.D.sub.incl_mem _))

variable [HaveCanSpec] [EvalGapKit] [HaveWindow]

private theorem dist_residue (v) (e : (B.compact v).Eval) (p q : L.unary.pred X) :
    e.tanDist (B.compact v).canSpec (B.R.ofN X) (L.D.sub.incl p) (L.D.sub.incl q) =
      dist ((L.compactPt v e).residue p) ((L.compactPt v e).residue q) := by
  have hx : L.D.restrictSpec e.point = (L.compactPt v e).pt.toPoint :=
    (point_compactPt v e).symm
  rw [← L.D.sub.incl.dist_app, residue_wsp, residue_wsp]
  exact (L.structured.wsp_tanDist _ hx (L.D.sub.incl_mem _) (L.D.sub.incl_mem _)).symm

variable [LevelSourceAPI] [SecondCountableTopology T.K]
  [TangentAPI] [RankQuotients.{0}] [EvalRank] [RedSpTensor] [ChamberGrade]

private theorem tangent_eval (v e) :
    Tangent (L.evalRead v e) L.constants (L.compactPt v e).residue := by
  have g (d) : (L.evalRead v e d).Good d := chamber_good ..
  have mem {X} (p : L.unary.pred X) : L.constants.mem ((L.compactPt v e).residue p) := by
    rw [L.const_iff, residue_wsp]
    exact L.structured.wsp_clear _ (L.D.sub.incl_mem _)
  have fixed {X} (p : L.unary.pred X) (hp : L.constants.mem p) :
      (L.compactPt v e).residue p = p := by
    apply L.D.sub.incl.injective
    rw [residue_wsp]
    exact L.structured.wsp_fixed _ ((L.const_iff _).mp hp)
  refine ⟨g, fun d => chamber_lights _ _ _ (g d) ?_, mem, ?_⟩
  · intro X p q hp hq
    erw [dist_residue, fixed p hp, fixed q hq]
  · intro X p
    have lim := chamber_short (F := B.R.nInclT) e (B.compact v).canSpec L.D.sub.incl
      p ((L.compactPt v e).residue p)
    erw [dist_residue, fixed _ (mem p), dist_self] at lim
    exact lim

private theorem compact_calendar :
    Calendar (fun x : L.CompactPt => x.read) L.constants (fun x => x.residue) := by
  have tan : Tangents (fun x : L.CompactPt => x.read) L.constants (fun x => x.residue) := {
    atPt x := by
      have h := tangent_eval (L := L) x.label x.eval
      rw [CompactPt.compactPt_eval] at h; exact h
    mono x _ p q _ _ _ hab := chamber_dist_mono _ _ _ p q hab
    cont d X p q := by
      have h (t : PPTrial L.unary.pred ℝ X) :
          Continuous (fun x : L.CompactPt => (x.read d).val t id id) := by
        simp only [CompactPt.read_val]
        exact (continuous_wireTrialLen t).comp
          (continuous_id.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_const)))
      change Continuous fun x : L.CompactPt => rdist _ _
      simp only [rdist_eq]
      exact (h (.sup (.cut p) (.cut q))).sub (h (.inf (.cut p) (.cut q)))
  }
  exact {
    lines x := chamber_lines ..
    tangent := tan.atPt
    continuous_val t := by
      simp only [CompactPt.read_val]
      exact continuous_wireTrialLen t
    continuous_residue := tan.continuous
    matching := fun hK => tan.matching hK
    short := fun hK => tan.short hK
    long _ _ _ t p ε hε := by
      let t' : PPTrial _ Empty _ := t.rename Sum.inl
      filter_upwards [wireTrialLen_atTop t' p Empty.elim ε hε] with d hd x _
      have k := (hd x).le
      rw [← CompactPt.read_val] at k
      simp only [val, trial, PPTerm.read, t', PPTerm.eval_rename] at k
      exact k
  }

private theorem compact_read : L.CompactReadLaws where
  incl_residue x _ b := residue_wsp x b
  compactCalendar := compact_calendar
  evalRead_tangent := tangent_eval
  residue_act x z _ p := by
    apply L.D.sub.incl.injective
    rw [residue_wsp, residue_wsp, ← L.D.eval_incl]
    exact (L.structured.wsp_smul _ _ (L.D.sub.incl_mem _)).symm

end Tower.Level

public theorem HaveCompactRead.make [HaveSpectrum] [HaveCanSpec] [EvalGapKit] [HaveWindow]
    [LevelSourceAPI] [TangentAPI] [RankQuotients.{0}] [EvalRank] [RedSpTensor] [ChamberGrade] :
    HaveCompactRead where
  lawsRead := by intros; exact Tower.Level.compact_read

end OAI.NumberTheory.Langlands.FundamentalCurve
