module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.CellDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.SegmentTail

/-!
# Slope and peak wrappers for rational intervals
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Coh Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped NNReal
variable {W : Coh} {A B : W.C.Ob} {x y z : W.G.Cut}

namespace Box

lemma trans {x y z} (b : Box A x y) (c : Box A y z) : Box A x z :=
  ⟨b.left, c.right, b.le.trans c.le⟩

lemma low (hx : W.Reg A x) : Box A ⊥ x :=
  ⟨hx.bundle.reg_bot, hx, bot_le⟩

lemma full (ha : W.Bundle A) : Box A ⊥ (gen A).full :=
  low ha.reg_full

variable [W.Metric] (b : Box A x y)
include b

lemma seg : (W.D A).Segment x y :=
  b.left.segment b.right b.le

lemma mass : (cellLaw A x y).mass = len y - len x := b.seg.mass

lemma moment : (cellLaw A x y).moment = W.deg A y - W.deg A x := b.seg.moment

lemma peak_hi (t) : peak A x y t = ((W.D A).onSeg x y).hi t := by
  have := b.nonempty
  exact (peak_eq A t).trans (b.seg.hi_interval t)

lemma opt (t) : ((W.D A).onSeg x y).Opt t (peak A x y t) :=
  (b.peak_hi t).symm ▸ b.seg.closedLaw.hi_opt t

lemma lower (t) : Box A x (peak A x y t) :=
  ⟨b.left, (b.opt t).1.1, (b.opt t).1.2.1⟩

lemma upper (t) : Box A (peak A x y t) y :=
  ⟨(b.opt t).1.1, b.right, (b.opt t).1.2.2⟩

lemma tail (t) :
    len (peak A x y t) - len x = (cellLaw A x y).μ.real (Set.Ici t) :=
  (b.peak_hi t).symm ▸ (b.seg.Ici t).symm

lemma call (t) :
    (cellLaw A x y).call t = (W.D A).score t (peak A x y t) - (W.D A).score t x :=
  (b.seg.call t).trans (congrArg (· - _) (b.opt t).2.symm)

lemma score_le (t) (hz : W.Reg A z) (l : x ≤ z) (r : z ≤ y) :
    (W.D A).score t z ≤ (W.D A).score t (peak A x y t) :=
  (b.seg.score_le ⟨hz, l, r⟩ t).trans_eq (b.opt t).2.symm

lemma le_call (t) (hz : W.Reg A z) (l : x ≤ z) (r : z ≤ y) :
    (W.D A).score t z - (W.D A).score t x ≤ (cellLaw A x y).call t := by
  rw [b.call]; exact sub_le_sub (b.score_le t hz l r) le_rfl

lemma le_put (t) (hz : W.Reg A z) (l : x ≤ z) (r : z ≤ y) :
    (W.D A).score t z - (W.D A).score t y ≤ (cellLaw A x y).put t :=
  (sub_le_sub (b.seg.score_le ⟨hz, l, r⟩ t) le_rfl).trans_eq (b.seg.put t).symm

lemma le_peak {t} (hz : W.Reg A z) (l : x ≤ z) (r : z ≤ y)
    (e : (W.D A).score t (peak A x y t) ≤ (W.D A).score t z) :
    z ≤ peak A x y t := by
  rw [b.peak_hi]
  exact b.seg.closedLaw.le_hi ⟨⟨hz, l, r⟩, ((b.score_le t hz l r).antisymm e).trans (b.opt t).2⟩

lemma score_diff (t) : (W.D A).score t y - (W.D A).score t x =
    (cellLaw A x y).moment - t * (cellLaw A x y).mass := by
  rw [b.mass, b.moment]
  change W.deg _ _ - _ - (W.deg _ _ - _) = _
  ring

/-- Peaks are preserved by maps preserving the laws of both the original interval
and the subinterval ending at peak (allow common scaling). -/
lemma peak_smul {x' y' z'} (l : Box B x' z') (r : Box B z' y') {c : ℝ≥0} {t}
    (e : cellLaw B x' y' = c • cellLaw A x y)
    (g : cellLaw B x' z' = c • cellLaw A x (peak A x y t)) :
    peak B x' y' t = z' := by
  have d := l.trans r
  have m := b.lower t
  symm
  refine eq_of_len (d.le_peak l.right l.le r.le ?_) ?_
  · rw [← sub_le_sub_iff_right ((W.D B).score t x'), ← d.call, l.score_diff, e, g,
      SLaw.call_smul, b.call, m.score_diff, SLaw.moment_smul, SLaw.mass_smul]
    exact le_of_eq (by ring)
  · rw [← sub_le_sub_iff_right (len x'), d.tail, e, SLaw.μ_smul,
      MeasureTheory.measureReal_nnreal_smul_apply, ← l.mass, g, SLaw.mass_smul, m.mass, b.tail]

end Box

variable [W.Metric]

lemma cellLaw_full (ha : W.Bundle A) : cellLaw A ⊥ (gen A).full = W.slope A :=
  ha.fullOn.seg

lemma mass_low (hx : W.Reg A x) : (cellLaw A ⊥ x).mass = len x := by
  rw [(Box.low hx).mass, LenZero.len_bot, sub_zero]

lemma moment_low (hx : W.Reg A x) : (cellLaw A ⊥ x).moment = W.deg A x := by
  rw [(Box.low hx).moment, hx.bundle.deg_bot, sub_zero]

end OAI.NumberTheory.BSD.RADCOM.Split
