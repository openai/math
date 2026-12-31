module

public import OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.StrandAperture
public import OAI.NumberTheory.Langlands.FundamentalCurve.API
public import OAI.NumberTheory.Langlands.LevelActionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.GapOps
import OAI.NumberTheory.Langlands.FundamentalCurve.RealizeGrade
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.OnCuts

/-! A lamp forces full payment by a band, even at higher grade. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene

open ArithmeticIntersections Arith Jet WireSys.SubRightAct

variable {B : Base} [Ambient B.R] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L}
    {l : t.Label G} {m : PrimeMotion B.P G}
    (h : BeamScene l m)

include h

private lemma grade_paid [SlotJetAPI]
    {w} {a b} (ok : l.slots.GOK w a b) {X} {p q : B.R.wires.pred X}
    {M} (r : m.D.DRecord p q M) (y : Point B.R)
    (zero : y.spGap _ (l.gradeJet m.sample w a b (B.R.ofN X) q)
      (l.gradeJet m.sample w a b (B.R.ofN X) p) = 0) :
    m.sample.band l (m.D.restrictSpec y) a b M =
      (b.mass - a.mass) * ((B.R.ofN X).rank - rk p) := by
  have j := h.setup.slotJets
  have v := j.horiz false (by simp)
  have g := (j.all false (by simp)).gok ok
  have gg := ((j.jet v v.toValid le_rfl).hasJet g).gap ((j.lift v.cutExact).realizeGrade_iso g)
    y.read r.record.right r.record.left
  erw [h.spec.descend_spec r.pl, h.spec.descend_spec r.ql] at gg
  let z := m.D.restrictSpec y
  let J := m.sample.plate.jet m.sample.plate l m.sample w a b
  let T := (m.horiz false).bundle X
  let U := T.sat (m.D.descend p)
  let V := T.sat (m.D.descend q)
  have e : readGap (fun Z => z (J.c Z)) V U = 0 :=
    gg.2.2.trans ((y.spGap_eq gg.1 gg.2.1).symm.trans zero)
  rw [(z.read.precomp J.exactC.rightExact).gap_eq, sub_eq_zero] at e
  have e' : m.sample.band l z a b (V ⊔ U).quot = m.sample.band l z a b U.quot := by
    apply mul_left_cancel₀ h.toOrbitScene.mult_pos.ne'
    rw [h.band.width ok, h.band.width ok]
    exact e.symm
  have k : m.H.rk U.quot = T.rank - rk (m.D.descend p) :=
    r.record.left.quotBundle.rank_eq_rk.symm.trans r.record.left.rank_quot
  have : IsBundle U.quot := r.record.left.isSat.2
  rw [(h.band.probe ok _).read.iso r.record.symm.iso.some, e',
    (h.band.probe ok _).bundle]
  change _ * m.H.rk U.quot = _
  erw [k, h.spec.rk_descend r.pl, rank_horiz_bundle]

variable [RectangleTheory] [B.Valid] [SingleLevelActionAPI] [SlotJetAPI]

theorem halo
    {w v} {A C X a : Profile G}
    (ha : Good l w A) (hc : Good l w C)
    (ga : Good l v a) (gb : Good l v (a + X))
    (rect : SecondRect X A C)
    (x : m.Pt) (n : (t.T w).Neutral)
    {M} (r : m.D.DRecord (X := n.inN) (l.kernel w A) (m.D.wsp x (l.kernel w C)) M) :
    m.sample.band l x.toPoint a (a + X) M = X.mass * (t.mult * A.mass) := by
  obtain ⟨y, e⟩ := h.spec.lift (m.horiz false).realize.toMap x.toPoint
  change m.D.restrictSpec y = x.toPoint at e
  have ok : l.slots.GOK v a (a + X) := ⟨h.good_ok ga,h.good_ok gb,le_self_add⟩
  let q := m.D.wsp x (X := n.inN) (l.kernel w C)
  have mp := h.mem n hc.lt
  have c : (t.T w).Clear q := h.spec.wsp_clear x mp
  have mq := h.spec.clear_mem (X := n.inN) c
  have gap0 : y.spGap (B.R.ofN n.inN) q (l.kernel w C) = 0 := by
    rw [← h.spec.restrict_gap y mq mp, e, ← h.spec.wsp_gap x mq mp, h.spec.wsp_fixed x c]
    exact gap_self _
  rw [← e]
  refine (h.grade_paid ok r y ?_).trans ?_
  · let b := h.beam (h.good_ok gb)
    have bw : (Port.tape (L := L)).Broad v (a + X) := gb.lt
    have eq := grade_clear b.slots b.pj ok bw b.gen (h.rat gb)
      n c (h.level.sampleAction.core_clear n c)
    have le := grade_cylinder b.slots b.pj ok bw (h.rat ga) (h.core ha.lt) (l.kernel w C)
      (RectangleTheory.second h.setup.toSetup h.setup.toSetup bw.fits ha.hw rect)
    erw [eq]
    apply le_antisymm _ (y.spGap_nonneg ..)
    let T := (l.slots.grade v a (a + X)).gen
    refine (y.spGap_triangle _ _ ((tRight T).sub (l.kernel w C)) _).trans ?_
    erw [y.spGap_right _ (h.spec.visible mq) (h.spec.visible mp), gap0, zero_mul, zero_add]
    exact (y.spGap_le ..).trans (gap_eq_zero.mpr le).le
  · rw [Profile.mass_add, add_sub_cancel_left, h.rank ha.lt.le]
    exact congrArg _ (sub_sub_cancel _ _)

end OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene
