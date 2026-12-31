module

import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Disp.CutPair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Disp.Refine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Cost
public import OAI.NumberTheory.Langlands.ContactAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.BraidFee
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.TransverseBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Fee of a marked braid
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Disp

open ArithmeticIntersections Arith Tower Level
open scoped Ac

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] {q : LieQuotient T.K}
    {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}


variable {w : ℝ} {A C : Profile q.G}

structure Marker (l : t.Label q.G) (w : ℝ) (A C : Profile q.G) : Prop where
  ha : A.mass < w
  hc : C.mass < w
  okA : l.SlotOK w A
  okC : l.SlotOK w C
  size : B.R.rk (l.slots.slot w A).obj = t.mult * A.mass
  shows : CutShows (t.T w) (l.kernel w A) (l.kernel w C)
    (l.slots.slot w A).obj (l.mark w A C).quot
  torsion : IsTorsion (l.mark w A C).quot
  zero : residual B.compact (l.mark w A C).quot = 0

variable (hl : (lie q).IsTape l) (ok : l.BraidOK w 0 A C)

include ok in
omit [B.Valid] [T.Valid] in
theorem broad : A.mass + C.mass < w := by
  rw [add_comm]
  simpa using ok.broad

section
variable [ContactTheory]

theorem contact : (T.motion q).ContactLaw :=
  contactLaw (Tower.Valid.level q)

include hl
theorem law : (T.motion q).BraidLaw l :=
  (contact (q := q)).braid (speaks hl)

include ok

theorem isoMark :
    Nonempty (IsoA (l.slots.braid w 0 A C).range.quot (l.mark w A C).quot) := by
  obtain ⟨h,g⟩ := (law hl).braid_mark ok
  refine ⟨(Sb.proj_epic _).iso (h.epic.seq (Sb.proj_epic _)) ?_⟩
  rw [Sb.ker_proj, Mor.ker_seq, Sb.ker_proj, ← g, h.monic.pull_push]

variable [HaveContact] [HaveWave] [TotalKit B.R]

theorem degMark :
    B.R.deg (l.mark w A C).quot =
      t.mult * ∫ z, A.interaction C z ∂(lie q).contactSum := by
  rw [← B.R.deg_iso (isoMark hl ok).some,
    (law hl).size isBoundedSize_deg ok, ← (lie q).lambda_eq_contactSum]
  have nn : ∀ z, 0 ≤ A.interaction C z := (A.crossing C).nonneg
  exact congrArg (t.mult * ·) ((contact (q := q)).ideal.mass
    ⟨nn, (law hl).interaction ok⟩)
end

variable [HaveContact] [ContactTheory] [HaveWave]
    [TotalOnKit B.R] [JetLevelAPI] [SlotJetAPI] [Ambient B.R] [Jet.PacketAPI]

include hl ok

theorem marker : Marker l w A C := by
  have ha := lt_of_le_of_lt (le_add_of_nonneg_right C.mass_nonneg) (broad ok)
  have hc := lt_of_le_of_lt (le_add_of_nonneg_left A.mass_nonneg) (broad ok)
  have hw := A.mass_nonneg.trans ha.le
  have ho : l.SlotOK w A :=
    ⟨hl.firm ok.left.regular, .inl ha⟩
  have ko : l.SlotOK w C :=
    ⟨hl.firm ok.right.regular, .inl hc⟩
  have v := (slotJets hl).ambient.valid
  have s : CutShows (t.T w) (l.kernel w A) (l.kernel w C)
      (l.slots.slot w A).obj (l.mark w A C).quot := by
    have p := (setup hl).packetLaws
    exact ⟨p.rational (P₀ := .tape) hw ok.left.regular,
      p.rational (P₀ := .tape) hw ok.right.regular,
      shows_push (v.eval_epic ho ha) (v.eval_ker ho hw)⟩
  have recd : l.Record w A C (l.mark w A C).quot :=
    ⟨s.left, s.right, by rw [sup_comm]; exact s.shows.loss⟩
  have hd : Disjoint (Function.support A) (Function.support C) := by
    rw [Set.disjoint_left]
    intro z (ha : _ ≠ _) (hc : _ ≠ _)
    have hz : 0 < (A ⊓ C) z :=
      lt_min ((A.nonneg_apply z).lt_of_ne' ha) ((C.nonneg_apply z).lt_of_ne' hc)
    rw [ok.apart] at hz
    exact lt_irrefl _ hz
  have := hl.torsion_record hd (broad ok).le recd
  refine ⟨ha,hc,ho,ko,?_,s, inferInstance,?_⟩
  · exact ((l.slots.slot w A).rank_eq_rk).symm.trans (v.rank ho)
  · have nn : 0 ≤ ∑' v, (B.compact v).total (l.mark w A C).quot :=
      tsum_nonneg fun v => (B.compact v).isBoundedSize_total.nonneg _
    rw [Arith.residual, degMark hl ok, ← ENNReal.toReal_ofReal nn,
      hl.total_record hd (broad ok).le recd, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hl.rankedPackets.pos.le]
    change t.mult * (∫ z, A.crossing C z ∂_) - _ = _
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (A.crossing C).nonneg)
      (A.crossing C).measurable.aestronglyMeasurable]
    exact sub_self _


theorem fee : T.BraidFee l w A C := by
  have m := marker hl ok
  refine ⟨m.okA,m.okC,m.ha,m.hc,m.shows.left,m.shows.right,fun M X recd => ?_⟩
  let i := (M.horiz false).realize
  have e : IsoA (i.c X) (l.mark w A C).quot := by
    refine recd.iso.some.trans ?_
    rw [sup_comm]
    exact m.shows.shows.loss.some.symm
  have := m.torsion
  have := IsTorsion.of_iso e
  constructor
  · rw [← M.H.rk_eq_zero, Arith.rk, ← i.rank_eq]
    exact (B.R.rank_iso (i.fiber.app X)).symm.trans (IsTorsion.rk_eq (i.c X))
  · rw [M.transverse_eq, ← i.deg_eq]
    exact ((isBoundedSize_residual (HaveCompact.coprime B)).iso e).trans m.zero

end OAI.NumberTheory.Langlands.FundamentalCurve.Disp

