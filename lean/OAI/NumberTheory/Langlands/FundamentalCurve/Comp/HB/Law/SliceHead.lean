module

import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Law.HBLaw
public import OAI.NumberTheory.Langlands.AcProjectors
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.Shutter.Strip

/-! Monomial projector rules. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Law

open ArithmeticIntersections Toric Shutter
open scoped Ac

variable {R : Arith} {w : ℝ} {H : HB R w} (h : H.Law)

include h

lemma nn : 0 ≤ w :=
  h.rank ▸ (len R.G).nonneg _

def belt (h : H.Law) : Strip := ⟨0,w,h.nn⟩

lemma head_idem (x) : (H.head x).Idem := h.idempotent x

lemma head_seq_le {x y} (g : x ≤ y) : H.head x ≫ₐ H.head y = H.head x := by
  have r : (H.head x).range ≤ (H.head y).range := by rw [h.range,h.range]; exact h.mono _ g
  exact Mor.ext fun z => by
    rw [Mor.seq_apply]
    exact (h.head_idem y).mem_range.mp (r ⟨_,rfl⟩)

lemma head_seq_ge {x y} (g : x ≤ y) : H.head y ≫ₐ H.head x = H.head x := by
  have r : (H.head y).ker ≤ (H.head x).ker := by
    rw [h.ker,h.ker]
    exact h.mono _ (sub_le_sub_left g _)
  refine Mor.ext fun z => ?_
  have s := r (show z - H.head y z ∈ (H.head y).ker by simp [(h.head_idem y).apply])
  simpa using! (sub_eq_zero.mp ((map_sub ..).symm.trans (Mor.mem_ker.mp s))).symm


lemma head_comm (x y) : H.head x ≫ₐ H.head y = H.head y ≫ₐ H.head x := by
  rcases le_total x y with g|g
  · rw [h.head_seq_le g, h.head_seq_ge g]
  · rw [h.head_seq_ge g, h.head_seq_le g]

lemma rot_comm_head (x ζ) : H.head x ≫ₐ H.rot ζ = H.rot ζ ≫ₐ H.head x := by
  rw [(h.head_idem x).intertwiners (h.head_idem x),Mor.sends_iff_push,Mor.sends_iff_push,
    h.range,h.ker,h.rot_pkt,h.rot_pkt]
  exact ⟨le_rfl,le_rfl⟩

lemma pkt_zero (P) : H.pkt P 0 = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [Sb.rk_bot]
  change R.rank _ ≤ 0
  rw [h.packet_rank]
  simp

lemma head_bot : H.head 0 = 0 := by
  exact Mor.ext fun x => by
    rw [Mor.zero_apply, ← Sb.mem_bot, ← h.pkt_zero .origin, ← h.range]
    exact ⟨_,rfl⟩

lemma head_top : H.head w = aid _ := by
  have mono : (H.head w).Monic :=
    Mor.monic_iff_ker.mpr (by rw [h.ker,sub_self,h.pkt_zero])
  exact mono.cancel.mp ((h.idempotent _).trans (Mor.aid_seq _).symm)

lemma slice_all : H.slice 0 w = aid _ := by rw [slice,h.head_top,h.head_bot,sub_zero]

lemma slice_disj {x y a b} (xy : x ≤ y) (ab : a ≤ b) (e : y ≤ a ∨ b ≤ x) :
    H.slice x y ≫ₐ H.slice a b = 0 := by
  rcases e with g|g
  · simp [Mor.seq_sub,Mor.sub_seq,slice,h.head_seq_le,g,g.trans ab, xy.trans g,xy.trans (g.trans ab)]
  · simp [Mor.seq_sub,Mor.sub_seq,slice,h.head_seq_ge,g,g.trans xy, ab.trans g,ab.trans (g.trans xy)]


lemma slice_induction {ε : ℝ} (he : 0 < ε) (P : Mor H.E.gen H.E.gen → Prop)
    (small : ∀ t ≤ h.belt, t.width < ε → P (H.slice t.lo t.hi))
    (add : ∀ f g, P f → P g → P (f + g)) : P (aid _) := by
  rw [← h.slice_all]
  refine h.belt.bisect he (fun t _ => P (H.slice t.lo t.hi)) small (fun t _ l r => ?_)
  simpa only [slice, Strip.left_lo, Strip.left_hi, Strip.right_lo, Strip.right_hi,
    sub_add_sub_cancel] using add _ _ r l

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Law
