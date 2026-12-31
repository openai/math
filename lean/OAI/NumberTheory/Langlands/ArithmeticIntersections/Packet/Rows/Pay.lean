module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Panel.Band
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Market.MarketSlope

/-!
# Integrated band bound

The hit fee is asymptotically superadditive on disjoint bands:
the excess rank that could interfere after projection is first-order zero.
Apply the abstract Darboux sum.

§ Restriction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Rows

variable {S : Space} {T : Stage G ℝ S}

lemma SoftBook.super (h : SoftBook T) {i r} (hr : 0 ≤ r)
    {X Y : Cut S} (hx : (T.gauge i).Flat X) (hy : (T.gauge i).Flat Y)
    (U : Cut S) :
    h.fee i r (X ⊓ U) + h.fee i r (Y ⊓ U) ≤ h.fee i r ((X ⊔ Y) ⊓ U) +
      r * (X.gap U + Y.gap U - (X ⊔ Y).gap U) := by
  let H := (X ⊔ Y) ⊓ U
  let W := (H ⊔ X) ⊓ Y
  let I := (X ⊔ U) ⊓ (Y ⊔ U)
  have hU : H ≤ U := inf_le_right
  have hl : Y ⊓ U ≤ W := le_inf ((inf_le_inf le_sup_right le_rfl).trans le_sup_left) inf_le_left
  have hI : W ≤ I := inf_le_inf (_root_.sup_le (hU.trans le_sup_right) le_sup_left) le_sup_left
  have he : I.gap U = X.gap U + Y.gap U - (X ⊔ Y).gap U := by
    rw [Cut.gap_of_ge (show U ≤ I from le_inf le_sup_right le_sup_right)]
    unfold I
    rw [Cut.rk_inf,Cut.gap_eq,Cut.gap_eq,Cut.gap_eq,
      show X ⊔ U ⊔ (Y ⊔ U) = X ⊔ Y ⊔ U from by
        rw [sup_sup_sup_comm, sup_idem]]
    ring
  have hW : W.gap (Y ⊓ U) = W.gap U := by
    rw [Cut.gap_def, ← inf_assoc, inf_of_le_left (show W ≤ Y from inf_le_right), Cut.gap_def]
  have h1 := h.submod i hr H X
  have he' : H ⊓ X = X ⊓ U := by
    unfold H
    rw [inf_comm _ X, ← inf_assoc, inf_sup_self]
  rw [h.fee_flat hr hx,he'] at h1
  have h2 : h.fee i r W ≤ _ := h.inf_le hr hy (H ⊔ X)
  have h3 := h.lip i hr (Y ⊓ U) W
  rw [Cut.gap_of_le hl,zero_add,hW] at h3
  rw [← he]
  change _ ≤ h.fee i r H + _
  linarith [mul_le_mul_of_nonneg_left (Cut.gap_mono_left hI U) hr]

namespace Desk

variable (b : Desk T) (P : Panel T)
include b

lemma disjoint_band [T2Space G] {u v} (hu : Profile.Jordan u) (hv : Profile.Jordan v)
    (hd : Disjoint (support u) (support v)) (t : ℝ≥0) :
    P.band (t • (u+v)) = P.band (t • u) ⊔ P.band (t • v) := by
  have he : t • (u+v) = t • u ⊔ t • v := by
    ext x
    rw [smul_add, Profile.add_apply,Profile.sup_apply,Profile.smul_apply,Profile.smul_apply]
    by_cases hx : u x = 0
    · rw [hx,mul_zero,zero_add]
      exact (sup_of_le_right (mul_nonneg t.coe_nonneg (v.nonneg _))).symm
    · rw [notMem_support.mp (Set.disjoint_left.mp hd hx),mul_zero,add_zero]
      exact (sup_of_le_left (mul_nonneg t.coe_nonneg (u.nonneg _))).symm
  rw [he]
  exact b.pr.seams.tri_sup_jordan P.ne (hu.smul _) (hv.smul _)

variable {f g : Profile G}

lemma gap (i : ℝ) (k) :
    (P.band k).gap (P.sum i f g) =
      T.slots.number k (P.d - f.mass) (P.e - g.mass) := by
  let P' := P.cut (.single i f) (.single i g)
  have h : P'.box.size (P'.band k) = T.slots.number k P'.d P'.e :=
    b.pr.seams.size P'.ne k
  unfold P' at h
  rw [b.band_cut, Ivl.size_def, Panel.d_cut, Panel.e_cut,
    MP.mass_single,MP.mass_single] at h
  exact (Cut.gap_eq ..).trans h

variable [T2Space G]

lemma rates (hf : f.Jordan) (hg : g.Jordan)
    {i} (hp : P.Fresh i)
    (hd : f.mass < P.d) (he : g.mass < P.e) :
    Rates (bill T.slots.number f g P.d P.e)
      (fun a k => b.fee i a (P.hit i f g k)) := by
  refine ⟨fun ha k => b.nonneg i ha _, fun ha hb k => b.mono i ha hb _, ?_, ?_,
    P.pay_band b hp hf hg hd he⟩
  · intro a ha u v huv
    have e : P.hit i f g u = P.hit i f g v ⊓ P.band u := by
      rw [inf_comm _ (P.band u),Panel.hit,Panel.hit, ← inf_assoc, inf_of_le_left (T.slots.tri_mono _ _ huv)]
    dsimp only
    rw [e]
    exact b.inf_le ha (b.flat_band hp u) _
  · intro a ha u v hu hv huv ε hε
    have L (k : Profile G) (hk : k.Jordan) := b.pr.seams.market.tendsto_zero hk (sub_pos.mpr hd) (sub_pos.mpr he)
    have t := (((L u hu).add (L v hv)).sub (L _ (hu.add hv))).const_mul a
    rw [Profile.mass_add,Profile.moment_add, show a * (_ - _) = 0 from ?_] at t
    · filter_upwards [t (ge_mem_nhds hε),self_mem_nhdsWithin] with r hr hr0
      have h0 := b.super ha (b.flat_band hp (r • u)) (b.flat_band hp (r • v)) (P.sum i f g)
      rw [← b.disjoint_band P hu hv huv,
        b.gap P, b.gap P, b.gap P] at h0
      refine h0.trans (add_le_add le_rfl ?_)
      rw [← div_le_iff₀ (show (0:ℝ) < r from hr0),mul_div_assoc,sub_div,add_div]
      exact hr
    · ring

variable [SecondCountableTopology G]

theorem pays (hf : f.Jordan) (hg : g.Jordan) :
    Pays T.slots.number f g (b.table f g) := by
  intro i d e hd he k hk c hc
  have hp := b.choose_at i d e
  have rr := b.rates _ hf hg hp.fresh (hp.left.symm ▸ hd)
    (hp.right.symm ▸ he)
  rw [hp.left,hp.right] at rr
  obtain ⟨a,ha,hc'⟩ := rr.exists_le hk hc
  exact hc'.mono fun r hr => (ENNReal.ofReal_le_ofReal hr).trans (b.le i ha _)

end Desk
end Rows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
