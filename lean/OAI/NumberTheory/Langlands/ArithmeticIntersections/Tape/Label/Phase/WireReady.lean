module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WireAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThinWire
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Density
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tariff
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree

/-!
# Wire costs

Cheap proxies and tiny strips follow from tariffs, with the wire cut
itself coming from an *outer* proxy in the latter test.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase

open Filter EpochWire

open Arith
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : PrimeMotion P G} (h : l.Phase m) (r : Reversal R S)
  {w : ℝ} (hw : 0 < w)

private lemma degree (A : R.Bundle) (hA : A.Neutral) (X : A.Cut) :
    (r.bundle A).d (r.cut X) = A.d X := by
  rw [r.d_cut, hA.deg, EReal.coe_zero, sub_zero]

private lemma reversed (A : R.Bundle) (hA : A.Neutral) : (r.bundle A).Neutral where
  deg := by rw [r.deg_bundle,hA.deg,neg_zero]
  nonpos Y := by
    obtain ⟨X,rfl⟩ := r.cut_surjective (P := A.gen) Y
    rw [degree r A hA]
    exact hA.nonpos X

private lemma rdist_rev {P : R.G} (X Y : Sb P) :
    S.rank (r.cut X ⊔ r.cut Y).obj - S.rank (r.cut X ⊓ r.cut Y).obj = rdist X Y := by
  rw [← r.cut_inf, ← r.cut_sup, r.rank_cut, r.rank_cut, sub_sub_sub_cancel_left,rdist_eq]
  rfl

private lemma fraction (a w x : ℝ) (pos : 0 < w) :
    a * w - a * max (w - x) 0 = a * w * min 1 (x / w) := by
  rcases le_total w x with u|u
  · rw [max_eq_right (sub_nonpos.mpr u), min_eq_left ((one_le_div pos).mpr u)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr u), min_eq_right ((div_le_one pos).mpr u)]
    field_simp
    ring

include h hw

private lemma wideRank : (l.wire r w).bundle.rank = t.mult * w := by
  rw [l.wire_rank,h.tape.rank hw.le]

variable [LengthComplete R.G] [T2Space G] [SecondCountableTopology G] [HaveTapeRank]

private lemma wideSlot (f) :
    S.rank ((l.wire r w).slot f).obj = (l.wire r w).bundle.rank * min 1 (f.mass / w) := by
  rw [h.wideRank r hw]
  refine (r.rank_cut (l.kernel w f)).trans ?_
  change (t.T w).rank - rk (l.kernel w f) = _
  rw [h.tape.rank hw.le,h.interpolates hw.le]
  exact fraction _ _ _ hw

variable [R.Excess]

private lemma slotCost {f p} (tar : l.Tariff w f p) {c : ℝ} (le : p * t.mult ≤ c) :
    -(l.wire r w).bundle.d ((l.wire r w).slot f) ≤ ↑c := by
  have rt := (tar.regular h.label h.tape).kernel_rat h.label h.tape hw.le
  have bd := tar.bound h.label h.tape h.interpolates hw.le ∅ 0 0 (by simp)
  rw [Finset.sum_empty] at bd
  change -(r.bundle (t.T w)).d (r.cut (l.kernel w f)) ≤ ↑c
  rw [degree r _ (h.tape.neutral hw.le),
    ← EReal.coe_toReal (Bundle.d_ne_top _ _) (Bundle.d_ne_bot.mpr rt),
    ← EReal.coe_neg, EReal.coe_le_coe_iff]
  linarith

private lemma cheap : (l.wire r w).Cheap := by
  intro f ε he
  obtain ⟨C,a⟩ := h.separation.approx_tariff h.label h.tape hw f (div_pos he h.tape.mult_pos)
  refine ⟨C * t.mult,fun s ↦ ?_⟩
  obtain ⟨g,_,tar,near⟩ := a s
  refine ⟨(l.wire r w).slot g, ?_, h.slotCost r hw tar (by apply le_of_eq; ring)⟩
  refine (rdist_rev r (l.kernel w g) (l.kernel w _)).trans_le ?_
  refine ((h.label.kernel_laws h.tape hw.le).rdist_le ..).trans ?_
  rw [mul_comm]
  exact ((lt_div_iff₀ h.tape.mult_pos).mp near).le

private lemma tiny : (l.wire r w).TinyPitch w := by
  intro v
  obtain ⟨U,hu,pr⟩ := wireTiny h.label h.tape h.separation hw v
  refine ⟨U,hu,fun c hc ε he ↦ ?_⟩
  filter_upwards [pr c hc ε he] with a a_good
  intro s
  obtain ⟨f,p,tar,le,mass,cost⟩ := a_good s
  refine ⟨(l.wire r w).slot f, ?_, ?_, h.slotCost r hw tar ?_⟩
  · exact r.cut_le_cut.mpr ((h.label.kernel_laws h.tape hw.le).of_ae_le le)
  · rw [h.wideSlot r hw,h.wideRank r hw,← mul_assoc,mul_comm w, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos h.tape.mult_pos hw).le
    refine le_trans ?_ mass
    rw [mul_comm]
    exact (le_div_iff₀ hw).mp (min_le_right ..)
  · refine (mul_le_mul_of_nonneg_right cost h.tape.mult_pos.le).trans ?_
    rw [h.wideRank r hw]
    apply le_of_eq; ring

public lemma wire_ready : (l.wire r w).Ready w ∧ (l.wire r w).TinyPitch w :=
  ⟨{
    neutral := reversed r _ (h.tape.neutral hw.le)
    rank_pos := (h.wideRank r hw).symm ▸ mul_pos h.tape.mult_pos hw
    width_pos := hw
    slot_rank := h.wideSlot r hw
    slot_sup f g := by
      change r.cut (l.kernel w _) = r.cut (l.kernel w f) ⊔ r.cut (l.kernel w g)
      rw [(h.label.kernel_laws h.tape hw.le).sup,r.cut_inf]
    cheap := h.cheap r hw
    tiny := (h.tiny r hw).tiny
  }, h.tiny r hw⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase
