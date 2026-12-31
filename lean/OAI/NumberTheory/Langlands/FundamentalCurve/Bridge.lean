module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMixed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WindowHigh
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh

import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Tape/wire compatibility needed for windows
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith TimeGroup Contact _root_.Filter _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} [L.CompactLaws]

structure Bridge (L : T.Level) [L.CompactLaws] {r} {t : Tape B.P r} (l : t.Label L.K) :
    Prop where
  neutral (w : ℝ) (hw : 0 ≤ w) : (t.T w).Neutral
  mem (w : ℝ) (hw : 0 ≤ w) (A) :
    L.D.sub.mem (X := (⟨_,neutral w hw⟩ : B.R.N)) (l.kernel w A)
  eval (w : ℝ) (hw : 0 ≤ w) (A z) :
    L.D.eval (X := (⟨_,neutral w hw⟩ : B.R.N)) z (l.kernel w A) = l.kernel w (A.right z)
  tan_mem (x : L.Pt) (w : ℝ) (hw : 0 ≤ w) (A) :
    L.D.sub.mem (X := (⟨_,neutral w hw⟩ : B.R.N)) (L.tanKernel x l w A)
  tan_eval (x : L.Pt) (w : ℝ) (hw : 0 ≤ w) (A z) :
    L.D.eval (X := (⟨_,neutral w hw⟩ : B.R.N)) z (L.tanKernel x l w A) = L.tanKernel x l w A
  tan_close (v) (e : (B.compact v).Eval) (w : ℝ) (hw : 0 ≤ w) (A) :
    e.tanDist (B.compact v).canSpec (t.T w) (l.kernel w A)
      (L.tanKernel (L.compactPt v e).pt l w A) = 0
  tan_gap (v) (e : (B.compact v).Eval) (w : ℝ) (hw : 0 ≤ w) (A E) :
    e.tanGap (B.compact v).canSpec (t.T w) (l.kernel w A) (l.kernel w E) =
      gap (L.tanKernel (L.compactPt v e).pt l w A)
        (L.tanKernel (L.compactPt v e).pt l w E)

namespace Bridge

variable (h : L.Bridge l)
    {v v'} {e : (B.compact v).Eval} {e' : (B.compact v').Eval}

include h

section Translate
variable [L.WireTrialLaws]

lemma tapeOverlap_translate (z : L.Z)
    (hz : z • L.compactPt v e = L.compactPt v' e')
    {w} (hw : 0 ≤ w) (d) (A E : Profile L.K) :
    e.tapeOverlap (B.compact v).canSpec l w (z.scale * d) (A.right z) (E.right z) =
      z.scale * e'.tapeOverlap (B.compact v').canSpec l w d A E := by
  have hc := L.overlap_translate hz d (h.mem w hw A) (h.mem w hw E)
  rw [h.eval w hw, h.eval w hw] at hc
  exact hc

lemma tapeOverlap_eq (hz : L.compactPt v e = L.compactPt v' e')
    {w} (hw : 0 ≤ w) (d) (A E : Profile L.K) :
    e.tapeOverlap (B.compact v).canSpec l w d A E =
      e'.tapeOverlap (B.compact v').canSpec l w d A E := by
  simpa using h.tapeOverlap_translate 1 ((one_smul _ _).trans hz) hw d A E

end Translate

variable [RankQuotients.{0}] [TangentAPI] [(B.compact v).canSpec.Good]

lemma tendsto_div [EvalRank] (p : L.PacketLaws l) {w} (hw : 0 ≤ w) (A E : Profile L.K) :
    Tendsto (fun d => e.tapeOverlap (B.compact v).canSpec l w d A E / d)
      (𝓝[>] 0) (𝓝 (L.tanOverlap (L.compactPt v e).pt l w A E)) := by
  have ht := e.tendsto_overlap_div (B.compact v).canSpec (t.T w) (l.kernel w A) (l.kernel w E)
  rw [h.tan_gap _ _ _ hw, gap_eq, p.rk_tanKernel _ hw, sub_sub_sub_cancel_right] at ht
  exact ht

lemma mixedBase [L.WireTrialLaws] [SecondCountableTopology L.K] [L.ContactLaws] (hl : L.IsTape l)
    {p} (high : High (stab L.K (L.compactPt v e)) p (L.contact (L.compactPt v e))) :
    MixedLaw (L.compactPt v e) (L.compactPt v e) t.mult
      (L.mixedOverlap (L.compactPt v e).pt l e) := by
  refine Contact.mixedLaw (L.overlapLaw hl v e) high hl.rankedPackets.pos.le
    (fun _ _ _ => e.overlap_nonneg ..) ?_
  intro w d A E hA _ _
  have hw := A.mass_nonneg.trans hA
  have ht := L.tendsto_overlap_high e (h.mem w hw E) (h.tan_mem (L.compactPt v e).pt w hw E)
    (h.tan_eval _ w hw E) (h.tan_close v e w hw E) d (l.kernel w A)
  simp_rw [h.eval w hw] at ht
  exact ht

end Bridge
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open ArithmeticIntersections Arith

/-- Compatibility at windows, including split. -/
class Windows : Prop extends HaveWindow where
  specContact (B : Base) [B.Valid] (v : B.R.Place) : v.canSpec.Good
  ratWindows (B : Base) [B.Valid] (v : B.R.Place) : v.canSpec.Rat
  packet {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    {r} {t : Tape B.P r} {l : t.Label L.K} : L.IsTape l → L.PacketLaws l
  bridge {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    {r} {t : Tape B.P r} {l : t.Label L.K} : L.IsTape l → L.Bridge l

theorem mixed [RankQuotients.{0}] [TangentAPI] [Windows] [HaveContact] : HaveMixed where
  mixedLaw := by
    intro B _ T _ L r t l hl v e x hx
    obtain ⟨z,rfl⟩ := ((L.compactPt v e).label_eq x).mp (by simp [hx])
    have := Windows.specContact B (B.compact v)
    have high := (L.compactPt v e).high_contact
    apply ((Windows.bridge hl).mixedBase hl high).move high.period z
    intro w d A E ha _ _
    unfold Tower.Level.mixedOverlap
    rw [Tower.Level.CompactPt.pt_smul, (Windows.packet hl).tanKernel_smul _ _
        (A.mass_nonneg.trans ha)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact
