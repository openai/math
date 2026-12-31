module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactProofLevels
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.GuardTrace
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Guard after prior
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open ArithmeticIntersections Arith _root_.MeasureTheory Tower Tower.Level

variable [Legwork] [ChamberGrade] [HaveLevelContact]
  {B : Base} [B.Valid] [SlopeTensor B.R] [TotalOnKit B.R]
  {T : Tower B} [T.Valid] {q : LieQuotient T.K}
  {r} {t : Tape B.P r} {l : t.Label (lie q).K} (hl : (lie q).IsTape l)
  (h : l.GuardInputs)
  {w : ℝ} {H A E : Profile (lie q).K}

section

omit [SlopeTensor B.R]

variable (v) (e : (B.compact v).Eval)

include hl h

private theorem core (hp : l.RegularLsc H) :
    UpperCore l.FillTest ((lie q).contact ((lie q).compactPt v e)) t.mult
      (e.afterOverlap (B.compact v).canSpec l H) where
  upper {F G U} pa pe pu hu hc {w d} hw _ hfee := by
    have hh : Profile.ContactTest _ := ⟨pu.2,hu⟩
    have hd := Dense.away_of_upper hc hu
    have hb : l.BraidOK (w + H.mass) H F G := by
      refine ⟨hp,pa.reg,pe.reg, ?_, by rw [Profile.mass_add,Profile.mass_add]; linarith⟩
      ext x
      change min (F x) (G x) = 0
      by_cases h : F x = 0
      · exact min_eq_left_iff.mpr (h.le.trans (G.nonneg x)) |>.trans h
      have h' : G x = 0 := by
        by_contra hn
        exact Set.disjoint_left.mp hd (subset_closure h) (subset_closure hn)
      exact (min_eq_right (h'.le.trans (F.nonneg x))).trans h'
    have b := (contactLaw (T.isLevel q)).braid hl.speaks
    have rd := reads_contact q v e
    have he := (b.upper e hb hh hc ((rd.reads hh).ge.trans hfee)).loss
    have ha : Profile.ContactTest (F.crossing G) :=
      ⟨F.continuous_crossing G, F.one_notMem_tsupport_interaction G hd⟩
    rw [b.loss e (T.finiteDepth q v) hb hd, h.trace hb e (HaveLevelContact.ratContact B _)
        hl.rankedPackets (h.iso hb).some, add_sub_cancel_right] at he
    rw [← he, rd.reads ha]
    rfl

private theorem ultimate (hb : l.BraidOK w H A E) :
    Dense.Ultimate ((lie q).contact ((lie q).compactPt v e)) t.mult
      (e.afterOverlap (B.compact v).canSpec l H) (w-H.mass) A E := by
  have := Windows.specContact B (B.compact v)
  refine Dense.upper (e.after_base (B.compact v).canSpec H hl.rankedPackets) (core hl h v e hb.prior)
    (LieTools.lie hl).fills ((lie q).compactPt v e).good_contact.finite ?_ ?_
  · apply Set.disjoint_left.mpr
    intro z ha he
    have hp : 0 < min (A z) (E z) :=
      lt_min ((A.nonneg z).lt_of_ne ha.symm) ((E.nonneg z).lt_of_ne he.symm)
    change 0 < (A ⊓ E) z at hp
    rw [hb.apart] at hp
    exact hp.false
  · have hw := hb.broad
    rw [Profile.mass_add, Profile.mass_add] at hw
    linarith

end

include hl h

private theorem guardAux (hb : l.BraidOK w H A E) {X}
    (i : IsoA X (l.slots.braid w H A E).range.quot) :
    (lie q).GuardSafe t.mult A E X := by
  let j := i.trans (h.iso hb).some
  have loss v (e : (B.compact v).Eval) :
      e.loss X = ENNReal.ofReal t.mult * (A.crossing E).fee
        ((lie q).contact ((lie q).compactPt v e)) := by
    rw [e.loss_nonneg_iSup]
    simp_rw [h.trace hb e (HaveLevelContact.ratContact B _) hl.rankedPackets j]
    exact (ultimate hl h v e hb).length
  have c := contactLaw (T.isLevel q)
  have b := c.braid hl.speaks
  have := b.torsion hb
  have tor := IsTorsion.of_iso i
  refine ⟨tor, ?_, loss, ?_⟩
  · have hn := isBoundedSize_deg (R := B.R)
    have nn v := (B.compact v).isBoundedSize_total.nonneg X
    apply sub_eq_zero.mpr
    apply (ENNReal.ofReal_eq_ofReal_iff (hn.nonneg X) (tsum_nonneg nn)).mp
    rw [B.R.deg_iso i, b.size hn hb]
    have hi : InCone (T.motion q).intensity (A.crossing E) :=
      ⟨(A.crossing E).nonneg, b.interaction hb⟩
    change ENNReal.ofReal (t.mult *
      ((T.motion q).contactIdeal (A.crossing E)).mass) = _
    rw [c.ideal.mass hi, ENNReal.ofReal_mul hl.rankedPackets.pos.le]
    refine (congrArg (_ * ·) ((A.crossing E).fee_eq hi.integrable).symm).trans ?_
    rw [intensity_eq]
    rw [ENNReal.ofReal_tsum_of_nonneg nn (summable_total (HaveCompact.coprime B) X),
      Profile.fee, (lie q).lintegral_contactSum_eval (A.crossing E).measurable.ennreal_ofReal,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    rw [← (B.compact v).totalOn_univ, ← (B.compact v).lintegral_loss,
      HaveCompact.weight B, ENNReal.ofReal_one, one_mul, Measure.restrict_univ]
    simp_rw [loss]
    exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  · intro v e U hc d h0 hu
    unfold Place.Eval.Done
    rw [loss, h.trace hb e (HaveLevelContact.ratContact B _) hl.rankedPackets j]
    exact ((ultimate hl h v e hb).at_cap hc h0 hu).ge

omit hl h

theorem guards
    (adds : ∀ {B : Base} [B.Valid] {T : Tower B} [T.Valid] {q : LieQuotient T.K}
      {r} {t : Tape B.P r} {l : t.Label (lie q).K} (_ : (lie q).IsTape l)
      {A E}, l.RegularLsc A → l.RegularLsc E → l.RegularLsc (A+E)) :
    HaveContactGuard where
  guard := by
    intro B _ T _ q r t l hl w H A E hb
    have := Legwork.total B
    have := Legwork.slope B
    have h : l.GuardInputs := ⟨(LieTools.lie hl).toDepthInputs, adds hl⟩
    exact ⟨guardAux hl h hb (h.iso hb).some.symm,guardAux hl h hb (.refl _)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact
