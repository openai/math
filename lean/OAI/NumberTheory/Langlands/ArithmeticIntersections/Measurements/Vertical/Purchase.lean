module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Through
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitTransport

/-!
# Independent installation and reflection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L M : Type}

variable [Finite L] [Finite M]
variable {c : LocalScene p N} {K J : Kit c.s p N L}
variable {P : Probe c.D.data L} {d d' t : ℝ}
variable [Process] [Helpers] {lo hi : ℝ}

private lemma independent_total (hj : J.Good)
    (hd : Disjoint K.osc.dom J.osc.dom)
    (g : M → L) {H : Kit c.s p N M} (hh : H.Good) (hs : (K.pull g).Sub H)
    (ha : (K.pull g).Apart H ((K.union J).pull g))
    {T} (ht : T.Legal H.osc) :
    total c (P.pull g) (H.union ((K.union J).pull g)) T =
      total c (P.pull g) H T * (bill c J .one).pull g := by
  rw [Kit.pull_union,← Kit.union_assoc,hs.union_right,
    total_union_one hh (hj.pull g) _ ht]
  · congr 1
    simpa only [Stamp.pull_one] using bill_pull (c := c) hj Stamp.legal_one g
  · rw [Kit.pull_union] at ha
    exact Finset.disjoint_left.mpr fun i hi hj =>
      Finset.disjoint_left.mp hd (ha i hi (Finset.mem_union_right _ hj)) hj

lemma bounded_union (hk : K.Good) (hj : J.Good)
    (hd : Disjoint K.osc.dom J.osc.dom)
    (hl : Probe.shift 1 lo ≤ bill c J .one)
    (hu : Through c P K (bill c J .one) hi) :
    Bounded c P K (K.union J) lo hi where
  source := hk
  target := hk.union hj ((Kit.empty_apart.mpr hd).compat Kit.empty_sub Kit.empty_sub)
  sub := Kit.sub_union_left
  bounds g H hh hs ha T ht := by
    rw [independent_total hj hd g hh hs ha ht]
    refine ⟨?_,hu g hh hs ht⟩
    simpa [Probe.pull_shift, Probe.mul_shift] using
      mul_le_mul_right (Probe.pull_mono g hl) (total c (P.pull g) H T)

lemma Bounded.through_union (h : Bounded c P K (K.union J) lo hi)
    (hj : J.Good) (hd : Disjoint K.osc.dom J.osc.dom) :
    Through c P K (bill c J .one) hi := by
  intro M _ g H hh hs T ht
  obtain ⟨e,hf,ha⟩ := (K.pull g).exists_apart H ((K.union J).pull g)
  have hs' := hs.rename e
  rw [hf.rename_eq (h.source.pull g)] at hs'
  have h' := (h.bounds g (hh.rename _) hs' ha (ht.rename hh.toValid _)).2
  rw [independent_total hj hd g (hh.rename _) hs' ha (ht.rename hh.toValid _),
    total_rename hh ht] at h'
  exact h'

lemma spend_union (hk : K.Good) (hj : J.Good)
    (hd : Disjoint K.osc.dom J.osc.dom)
    (hl : 1 ≤ output c J (-lo))
    (hu : Through c P K (output c J (-lo)) d) :
    Spend c P K (K.union J) d := by
  refine ⟨lo,bounded_union hk hj hd ?_ ?_⟩
  · rwa [output,EReal.coe_neg,← Probe.shift_le_iff] at hl
  · rw [add_comm]
    simpa only [output,Probe.shift_shift,← EReal.coe_add,neg_add_cancel,EReal.coe_zero, Probe.shift_zero] using hu.shift lo

lemma Through.reflect {x} (h : Through c P J x d)
    (s : Spend c P K J d') :
    Through c P K x (d'+d) := by
  intro M _ g H hh hs T ht
  obtain ⟨a,hb⟩ := s
  obtain ⟨e,hf,ha⟩ := (K.pull g).exists_apart (J.pull g) H
  have hs' := ((hb.pull g).rename e)
  rw [hf.rename_eq (hb.source.pull g)] at hs'
  have hu := hs'.union hh hs ha.symm
  obtain ⟨h₁,h₂⟩ := hu.local_bounds ht
  have h₃ := (((h.pull g).rename e).extend
    (ha.symm.compat hs hs'.sub).sub_union_right).apply hu.target
      (hu.sub.legal_stamp hh hu.target ht)
  rw [show d'+d = a+d'+d+(-a) by ring,EReal.coe_add,EReal.coe_neg,
    ← Probe.shift_shift,← Probe.shift_le_iff,← Probe.shift_mul,
    EReal.coe_add,← Probe.shift_shift]
  exact (mul_le_mul_left h₁ _).trans (h₃.trans (Probe.shift_mono h₂ le_rfl))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
