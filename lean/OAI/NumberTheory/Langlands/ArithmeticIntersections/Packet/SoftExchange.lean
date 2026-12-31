module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomRepOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftPassive
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Soft

/-!
# Stability through flat correspondences
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Cut

variable {S : PP Mat}

lemma dom_inf_prod (R X Y : Cut S) :
    (R ⊓ X.prod Y).dom = X ⊓ R.rev.image Y := by
  ext x
  simp only [mem_dom,mem_inf,pair_mem_prod,mem_image,pair_mem_rev]
  constructor
  · rintro ⟨y,r,h,k⟩
    exact ⟨h,y,k,r⟩
  · rintro ⟨h,y,k,r⟩
    exact ⟨y,r,h,k⟩

lemma mulVal_sup_prod (R X Y : Cut S) :
    (R ⊔ X.prod Y).mulVal = R.image X ⊔ Y := by
  ext y
  rw [mem_mulVal,mem_sup,mem_sup]
  constructor
  · rintro ⟨p,hp,q,hq,e⟩
    have t : p.fst + q.fst = 0 := congrArg Pt.fst e
    exact ⟨p.snd,mem_image.mpr ⟨p.fst,(eq_neg_of_add_eq_zero_left t).symm ▸ X.neg_mem hq.1,
      by simpa using hp⟩, q.snd,hq.2,congrArg Pt.snd e⟩
  · rintro ⟨z,hz,w,hw,rfl⟩
    obtain ⟨x,hx,h⟩ := mem_image.mp hz
    exact ⟨_,h,_,pair_mem_prod.mpr ⟨X.neg_mem hx,hw⟩,
      by rw [Pt.pair_add_pair,add_neg_cancel]⟩

lemma gap_exchange {S : Space} (R X Y U N : Cut S) :
    (U ⊓ R.rev.image N).gap (X ⊓ R.rev.image Y) +
      (R.image U ⊔ N).gap (R.image X ⊔ Y) ≤
      U.gap X + N.gap Y := by
  simp only [← dom_inf_prod, ← mulVal_sup_prod]
  rw [add_comm]
  refine (add_le_add (gap_mulVal ..) (gap_dom ..)).trans
    ((gap_sup_add_gap_inf R (U.prod N) R (X.prod Y)).trans (by rw [gap_self,zero_add]; exact (Cut.gap_prod ..).le))

end Cut

open scoped ENNReal

namespace Space.Gauge

variable {S : Space} {h : S.Gauge} {a b : ℝ} {X U : Cut S}

lemma drift_exchange (ha : 0 ≤ a) (hb : 0 ≤ b) (R X Y U N : Cut S) :
    drift a b (X ⊓ R.rev.image Y) (U ⊓ R.rev.image N) +
      drift a b (R.image X ⊔ Y) (R.image U ⊔ N) ≤ drift a b X U + drift a b Y N := by
  unfold drift
  rw [add_add_add_comm, add_add_add_comm (a * U.gap X)]
  simp only [← mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (Cut.gap_exchange ..) ha)
    (mul_le_mul_of_nonneg_left (Cut.gap_exchange ..) hb)

lemma drift_discount (a b δ : ℝ) (X U : Cut S) :
    drift (a - δ) (b + δ) X U = drift a b X U - δ * (U.rk - X.rk) := by
  simp only [drift, Cut.gap_def, inf_comm X]
  ring

structure Opt (h : S.Gauge) (a b : ℝ) (X U : Cut S) : Prop where
  na : 0 ≤ a
  nb : 0 ≤ b
  eq : h.penalty a b X U = ENNReal.ofReal (h.soft a b X)

namespace Opt

variable (u : h.Opt a b X U)
include u

lemma finite : h.cut U ≠ ∞ :=
  (lt_of_le_of_lt (h.cut_le_penalty (a := a) (b := b) (X := X))
    (u.eq.trans_lt ENNReal.ofReal_lt_top)).ne

lemma better (V) : h.penalty a b X U ≤ h.penalty a b X V :=
  u.eq.trans_le (h.soft_le_penalty ..)

lemma drift_compare {c d} {Y N} (n : h.Opt c d Y N) {V W}
    (e : h.cut V + h.cut W ≤ h.cut U + h.cut N) :
    drift a b X U + drift c d Y N ≤ drift a b X V + drift c d Y W := by
  have z := add_le_add (u.better V) (n.better W)
  simp only [penalty_def] at z
  rw [add_add_add_comm,add_add_add_comm (h.cut V)] at z
  have f : h.cut U + h.cut N ≠ ∞ := ENNReal.add_ne_top.mpr ⟨u.finite,n.finite⟩
  replace z := (ENNReal.add_le_add_iff_left f).mp (z.trans (add_le_add e le_rfl))
  have x := drift_nonneg u.na u.nb X
  have y := drift_nonneg n.na n.nb Y
  rwa [← ENNReal.ofReal_add (x _) (y _),← ENNReal.ofReal_add (x _) (y _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (x _) (y _))] at z

lemma gap_bound {δ} {Y N R} (n : h.Opt (a - δ) (b + δ) Y N) (flat : h.Flat R) :
    δ * (R.image U).gap N ≤
      b * X.gap (R.rev.image Y) + a * (R.image X).gap Y := by
  have c := h.cut_exchange_image R U N
  rw [add_comm,flat.eq,zero_add] at c
  have l := u.drift_compare n c
  rw [drift_discount,drift_discount] at l
  have t := drift_exchange u.na u.nb R X Y U N
  have x := drift_triangle u.na u.nb X (X ⊓ R.rev.image Y) (U ⊓ R.rev.image N)
  have y := drift_triangle u.na u.nb Y (R.image X ⊔ Y) (R.image U ⊔ N)
  have x0 : drift a b X (X ⊓ R.rev.image Y) = b * X.gap (R.rev.image Y) := by
    rw [drift,Cut.gap_of_le inf_le_left,Cut.gap_of_ge inf_le_left,mul_zero,zero_add]
    rfl
  have y0 : drift a b Y (R.image X ⊔ Y) = a * (R.image X).gap Y := by
    rw [drift,Cut.gap_of_ge le_sup_right,Cut.gap_of_le le_sup_right,mul_zero,add_zero,Cut.gap_eq]
  rw [Cut.gap_eq]
  linarith only [l,t,x,y,x0,y0]

lemma cyl {I P : Ivl S}
    (y : h.SplitI P) (bp : P.Bare) (f : h.Flat I.hi)
    (hx : I.Has X) (hu : I.Has U)
    (d : Apart P I) (dx : Apart P X) (du : Apart P U) :
    h.Opt a b (I.cyl P X) (I.cyl P U) := by
  have eq : drift a b (I.cyl P X) (I.cyl P U) = P.rk * drift a b X U := by
    rw [drift,drift,Ivl.gap_cyl hx hu bp d dx du,Ivl.gap_cyl hu hx bp d du dx]
    ring
  refine ⟨u.na,u.nb,?_⟩
  rw [penalty_def,h.soft_cyl u.na u.nb y bp f hx d dx,
    h.cut_cyl y bp f hu d du,eq,ENNReal.ofReal_mul P.rk_nonneg,← mul_add,
    ← penalty_def,u.eq,ENNReal.ofReal_mul P.rk_nonneg]

end Opt

open _root_.Filter

/-- In magnification, soft optimizers transport exactly under an order-compatible
flat relation when we spend some drift. -/
lemma zopt [Zoom] {k : ℕ} {x y u n r : Cut (zoom S k)}
    {X Y U N R : ZIdx → Cut S}
    (hx : x.ZRep X) (hy : y.ZRep Y) (hu : u.ZRep U)
    (hn : n.ZRep N) (hr : r.ZRep R)
    {δ : ℝ} (hd : 0 < δ)
    (ev : ∀ᶠ i in thinU.f, h.Opt a b (X i) (U i) ∧
      h.Opt (a - δ) (b + δ) (Y i) (N i) ∧ h.Flat (R i))
    (xy : r.image x ≤ y) (yx : x ≤ r.rev.image y) :
    r.image u ≤ n := by
  have e : (r.image u).gap n ≤
      ZRank.std k δ⁻¹ * (ZRank.std k b * x.gap (r.rev.image y) +
        ZRank.std k a * (r.image x).gap y) := by
    have p := hx.bdd_gap (hr.rev.image hy)
    have q := (hr.image hx).bdd_gap hy
    have t := (ZRank.bdd_const b).mul p
    have v := (ZRank.bdd_const a).mul q
    rw [(hr.image hu).gap hn, hx.gap (hr.rev.image hy), (hr.image hx).gap hy,
      ← ZRank.cls_const, ← ZRank.cls_const, ← ZRank.cls_const,
      ← ZRank.cls_mul (ZRank.bdd_const _) p, ← ZRank.cls_mul (ZRank.bdd_const _) q,
      ← ZRank.cls_add t v, ← ZRank.cls_mul (ZRank.bdd_const _) (t.add v)]
    refine ZRank.cls_le ((hr.image hu).bdd_gap hn) ((ZRank.bdd_const _).mul (t.add v)) ?_
    filter_upwards [ev] with i ⟨m,w,f⟩
    exact (le_inv_mul_iff₀ hd).mpr (m.gap_bound w f)
  rw [Cut.gap_of_le xy,Cut.gap_of_le yx,mul_zero,mul_zero,add_zero,mul_zero] at e
  exact Cut.gap_nonpos.mp e

end Space.Gauge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
