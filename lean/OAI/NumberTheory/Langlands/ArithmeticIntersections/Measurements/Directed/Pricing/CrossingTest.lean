module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Switch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Splice

/-!
# Two-order path estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace CrossingTest

open Splice

/-- If no two successes summing to z, split z with both calls small. -/
private lemma split {f g : ℝ → ℝ} {z ε : ℝ}
    (cf : Continuous f) (tf : Tendsto f atTop (𝓝 0)) (tg : Tendsto g atTop (𝓝 0))
    (no : ∀ u v, u+v=z → 0 < f u → ¬0 < g v) (he : 0 < ε) :
    ∃ u v, u+v=z ∧ f u ≤ ε ∧ g v ≤ ε := by
  obtain ⟨v,hv⟩ := (tg.eventually (gt_mem_nhds he)).exists
  rcases le_total (f (z-v)) ε with h|h
  · exact ⟨z-v,v, sub_add_cancel ..,h,le_of_lt hv⟩
  · obtain ⟨b,hb,hf⟩ := ((eventually_ge_atTop (z-v)).and
      (tf.eventually (gt_mem_nhds he))).exists
    obtain ⟨u,-,e⟩ := intermediate_value_Icc' hb cf.continuousOn ⟨le_of_lt hf,h⟩
    have k := le_of_not_gt (no u (z-u) (add_sub_cancel ..) (e.symm ▸ he))
    exact ⟨u,_,add_sub_cancel ..,e.le,k.trans he.le⟩

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {L : Label I}

/-- The piece can win if given a full-knowledge ordinary gate. -/
def Plus (w : World I C H) (x : Offer C H L) (a : H × ℝ) (z : ℝ) :=
  ∃ (U V : Block I) (m : Masks U V L) (r : ℝ),
    U.Valid w.t ∧ V.Valid w.t ∧ Rate w.t (V.energy - U.energy) r ∧
    (x.pair (m.offer a r)).Win w z

variable {w : World I C H} {x y : Offer C H L} {a b : H × ℝ}
variable {z : ℝ}

/-- Cooperation failure at raw strike Z. -/
structure Blocked (w : World I C H) (x y : Offer C H L) (a b : H × ℝ) (Z : ℝ) : Prop where
  hx : x.Legal w.t w.k
  hy : y.Legal w.t w.k
  bal : (x.pair y).Balance
  no (u v : ℝ) (e : u+v = Z + (x.bill+y.bill) + (b.2-a.2)*x.rate) :
    Plus w x a u → ¬ Plus w y b v

variable {U V : Block I}

lemma Blocked.split_costs
    (h : Blocked w x y a b z) (ax : Masks U V L) (ay : Masks V U L)
    (u : U.Valid w.t) (v : V.Valid w.t) (e : U.energy - V.energy = x.delta)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p q, p + q = z ∧
      TabX w x (U.rack a.1) (V.rack a.1) (ax.map C) p ε ∧
      TabY w y (V.rack b.1) (U.rack b.1) (ay.map C) q ε := by
  let sx := x.pair (ax.offer a (-x.rate))
  let sy := (ay.offer b x.rate).pair y
  have r : Rate w.t (U.energy - V.energy) x.rate := e.symm ▸ h.hx.rate
  have lx := ax.legal a w.k u v r.symm
  have ly := ay.legal b w.k v u r
  have bx : sx.Balance := by
    change x.src.energy + U.energy = x.tgt.energy + V.energy
    unfold Tray.delta at e
    rw [sub_eq_sub_iff_add_eq_add] at e
    rwa [add_comm _ U.energy]
  have by' : sy.Balance := by
    have g := Tray.balance_iff.mp h.bal
    rw [Tray.delta_pair] at g
    rw [Tray.balance_iff, show sy.delta = _ from Tray.delta_pair _ _]
    change U.energy - V.energy + y.delta = 0
    rwa [e]
  have tx : w.Safe sx.src sx.tgt sx.total := (h.hx.pair lx).safe bx
  have ty : w.Safe sy.src sy.tgt sy.total := (ly.pair h.hy).safe by'
  obtain ⟨p,q,hz,j,k⟩ := split (z := z) (w.law.continuous tx) (w.law.tendsto tx)
      (w.law.tendsto ty) (by
        intro p q hz jp kq
        have wx : sx.Win w (p+sx.bill) := ⟨bx,by rwa [add_sub_cancel_right]⟩
        have wy : sy.Win w (q+sy.bill) := ⟨by',by rwa [add_sub_cancel_right]⟩
        apply h.no (p+sx.bill) (q+sy.bill) _
          ⟨_,_,_,_,u,v,r.symm,wx⟩ ⟨_,_,_,_,v,u,r,
            (Offer.twin_comm ly h.hy).win (ly.pair h.hy) (h.hy.pair ly) wy⟩
        change p + (x.bill+a.2*(-x.rate)) + (q + (b.2*x.rate+y.bill)) = _
        rw [← hz]; ring) he
  exact ⟨_,_,hz,⟨tx,j⟩,ty,k⟩

variable {ε p r s : ℝ}

abbrev coeff (w : World I C H) (x : Offer C H L) :=
  w.mass x.src + 1 + w.mass x.tgt

private lemma across {a b : H} (ax : Masks U V L)
    (t : TabX w x (U.rack a) (V.rack a) (ax.map C) p ε)
    (u : Cool w U a b r ε) (v : Cool w V a b s ε) :
    TabX w x (U.rack b) (V.rack b) (ax.map C) (r+p+s) (coeff w x * ε) := by
  have g := ((u.back.wl t.safe.src.fst).seq t).seq (v.go.wl t.safe.tgt.fst)
  rw [coeff,add_mul,add_mul,one_mul]
  refine g.eq (.of_forall fun i => ?_)
  rw [tMap_aid,tMap_aid,Mor.seq_aid,Mor.aid_seq]

open Classical

abbrev constant (w : World I C H) (x y : Offer C H L) :=
  (w.mass y.src * coeff w x + w.mass x.tgt) + (w.mass x.src + w.mass y.tgt * coeff w x)

lemma Blocked.bill {τ c : ℝ} (h : Blocked w x y a b z)
    (g : Bridge w.t L x.delta τ c) (he : 0 < ε)
    (cu : Cool w g.u a.1 b.1 0 ε) (cv : Cool w g.v a.1 b.1 s ε) (cr : Cool w g.r a.1 b.1 s ε) :
    Bill w x y (g.u.rack b.1) (diag _ _) (z+s) (constant w x y * ε) := by
  obtain ⟨p,q,e,tx,ty⟩ := h.split_costs g.ax g.ay g.hotU.valid g.hotV.valid g.ev he
  obtain ⟨l,m,d,ux,uy⟩ := h.split_costs g.byx g.byy g.hotR.valid g.hotU.valid g.er he
  have a := bill_xy (across _ tx cu cv) ty
  have b := bill_yx (across _ ux cr cu) uy
  rw [zero_add, add_right_comm p, e] at a
  rw [add_zero, add_assoc, d, add_comm s] at b
  rw [constant, add_mul, add_mul, add_mul, mul_assoc, mul_assoc]
  refine (a.add b).eq ?_
  filter_upwards [g.identity] with i hi
  rw [Pi.add_apply, ← join_add]
  refine join_congr x y (fun j k => ?_)
  change ((g.u.box i).mat C _ _ ≫ₐ (g.v.box i).mat C (g.u.box i) _) +
    ((g.u.box i).mat C _ _ ≫ₐ (g.r.box i).mat C (g.u.box i) _) = _
  rw [← Box.mat_mul, ← Box.mat_mul, ← Box.mat_add, hi, diag]
  split
  · exact Box.mat_id ..
  · exact map_zero ((g.u.box i).matHom C _)

end CrossingTest

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
