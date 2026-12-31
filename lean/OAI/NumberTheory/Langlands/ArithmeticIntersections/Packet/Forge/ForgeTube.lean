module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FoilRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ForgeTests
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutRectMix

/-!
# Ruling a seam with many tiny tiles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter
open scoped Topology

namespace Forge

variable {S : Space} {k : ℕ} {E : Type} {T : Target S k E}

/-- Finite ruling lower bound via a flag built on the second factor. -/
lemma tube {I J : Ivl S} {s r : Set Wire}
    (ls : Local s) (lr : Local r) (d : Disjoint s r)
    (si : Supports s I) (sj : Supports r J) (bj : J.Bare)
    {t : Finset E} {Y : E → Cut S} {a : ℝ} {H V : Cut S}
    {W : Cut S} (hw : I.Has W) (sw : Supports s W)
    (hv : J.Has V) (sv : Supports r V)
    (span : J.hi ≤ V ⊔ t.sup Y)
    (hy : ∀ e ∈ t, J.Has (Y e) ∧ Supports r (Y e) ∧
       ∃ X, I.Has X ∧ Supports s X ∧ a ≤ X.gap W ∧ I.rect J X (Y e) ≤ H) :
    a * J.hi.gap V ≤ H.gap (I.corect J W V) := by
  classical
  induction t using Finset.induction_on generalizing V with
  | empty =>
    rw [Finset.sup_empty,sup_bot_eq] at span
    rw [Cut.gap_of_le span,mul_zero]
    apply Cut.gap_nonneg
  | @insert e t _ ih =>
    obtain ⟨hy',sy,X,hx,sx,large,le⟩ := hy e (Finset.mem_insert_self ..)
    rw [Finset.sup_insert, ← sup_assoc] at span
    have step := ih (hv.sup hy') (sv.supK sy) span (fun e' he => hy e' (Finset.mem_insert_of_mem he))
    have le' : I.rect J X (Y e) ≤ I.corect J W (V ⊔ Y e) := by
      apply le_trans _ (Ivl.corect_mono I J hw.1 le_rfl)
      rw [Ivl.corect_lo_left I (hv.sup hy')]
      simpa only [Ivl.rect_hi_left] using Ivl.rect_mono I J hx.2 (@le_sup_right _ _ V (Y e))
    have h := Cut.gap_mono_left (le_inf le le') (I.corect J W V)
    rw [Ivl.gap_rect_corect hx hy' hw hv bj
        ⟨_,_,lr,ls,sj.prod (sy.prod sv),si.prod (sx.prod sw),d.symm⟩] at h
    replace h := (mul_le_mul_of_nonneg_right large (Cut.gap_nonneg ..)).trans h
    rw [Cut.gap_def (H ⊓ _), inf_assoc,
      inf_eq_right.mpr (I.corect_mono J (le_refl W) (le_sup_left (b := Y e))),
      Cut.gap_eq, sup_comm (Y e)] at h
    rw [Cut.gap_of_ge (hv.sup hy').2,Cut.gap_def] at step
    rw [Cut.gap_of_ge hv.2,Cut.gap_def]
    linarith only [h,step]

variable {J : Ivl S} {D : ZIdx → Cut S} {r : Set Wire}
variable (h : Ready T) (l : Link T J r D)
include h l

lemma separate {α β : Type*} [SMul Sym α] [SMul Sym β]
    {x : α} {y : β} (hx : Supports r x) (hy : Supports T.s y) :
    Apart x y :=
  ⟨_,_,l.loc,h.foil.loc,hx,hy,l.disj.symm⟩

omit h in
lemma Link.rep [Zoom] : (zCut k D).ZRep D :=
  ((Ivl.ZRep.std k T.I).tensor (Ivl.ZRep.std k J)).hi.of_le (.of_forall fun i => (l.has i).2)

lemma Solution.ruling [Zoom] {a} (s : Solution T a) :
    ((T.I.map (zStd k)).wk (zIvl k T.B) a (J.map (zStd k))).image
      (zCut k D) = (zIvl k T.B ⊗ᵥ J.map (zStd k)).hi := by
  obtain ⟨A,ha,ea,full⟩ := s.fills
  have y := h.foil.zRep.tensor (Ivl.ZRep.std k J)
  have x := ((Ivl.ZRep.std k T.I).wk h.foil.zRep ha (Ivl.ZRep.std k J)).image l.rep
  apply le_antisymm
  · refine x.le y.hi ?_
    filter_upwards [ea] with i hi using ((hi.1.wk l.bare).has_image _).2
  rw [← Cut.gap_nonpos, y.hi.gap x]
  by_contra! fail
  obtain ⟨p,hp,pfail⟩ := ZRank.exists_pos_lead_lt fail
  rw [← ZRank.cls_lead] at pfail
  obtain ⟨ε,he,ep⟩ : ∃ ε > (0:ℝ), ε * J.rk ≤ p := by
    have t : 0 < J.rk+1 := by linarith [J.rk_nonneg]
    refine ⟨_,div_pos hp t,?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ t]
    linarith
  refine pfail.not_ge (ZRank.cls_le (y.hi.bdd_gap x)
    ((ZRank.bdd_const _).mul (ZRank.bdd_zMass.pow _)) ?_)
  filter_upwards [ea,h.foil.ev_rank,l.tile,full ε he] with i ⟨hr,_,sa⟩ rk ⟨Y,tile,span⟩ ⟨t,ht,size⟩
  let H := (T.I.wk (T.B i) (A i) J).image (D i)
  have hh : (T.B i ⊗ᵥ J).Has H := (hr.wk l.bare).has_image _
  have b := h.foil.supports i
  have lower : (1-ε) * zMass i ^ k * J.hi.gap J.lo ≤ H.gap (J.cyl (T.B i) J.lo) := by
    rw [← Ivl.corect_lo_left _ J.has_lo]
    refine tube h.foil.loc l.loc l.disj b l.support l.bare (T.B i).has_lo b.loK
      J.has_lo l.support.loK (span t ht) ?_
    intro e het
    obtain ⟨hx,sx⟩ := h.test i e
    obtain ⟨hy,sy,le⟩ := tile e
    refine ⟨hy,sy,_,hr.has_image _,sa.imageK sx,(size e het).trans_eq (hr.has_image _).size_eq_gap,?_⟩
    have pair := l.support.prod sy
    refine le_trans ?_ (Cut.image_mono le_rfl le)
    rw [hr.image_rect hx hy l.bare (separate h l pair h.supports) (separate h l pair b)
        (separate h l pair sa) (separate h l pair sx)]
    exact le_sup_left
  rw [← Ivl.rk_eq_gap, Ivl.cyl_lo,Ivl.tensor_comm J, ← hh.size_eq_gap] at lower
  change (T.B i ⊗ᵥ J).hi.gap H ≤ _
  rw [Ivl.gap_hi_eq hh,Ivl.rk_tensor l.bare (separate h l l.support b),rk]
  linarith only [lower,mul_le_mul_of_nonneg_right ep (pow_nonneg (zMass_pos i).le k)]

lemma Link.interpolate [Zoom] {V : Cut S} (hv : J.Has V) (sv : Supports r V)
    (hn : V ≠ J.hi) (x : ZIdx → Cut S)
    (hx : ∀ᶠ i in thinU.f, T.I.Has (x i) ∧ Supports T.s (x i))
    (transport :
      zCut k D ⊓ (T.I.map (zStd k)).cyl (J.map (zStd k)) (zCut k x)
      ≤ J.ampSub (zIvl k T.B) V)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in thinU.f, ∀ᶠ e in T.pat.f, T.I.size (x i ⊓ T.X i e) ≤ ε * zMass i ^ k := by
  have p : 0 < J.hi.gap V :=
    lt_of_not_ge (fun h => hn (le_antisymm hv.2 (Cut.gap_nonpos.mp h)))
  have j := Ivl.ZRep.std k J
  have w := Ivl.ZRep.std k T.I
  have src := l.rep.inf (w.cyl j (w.hi.of_le (hx.mono fun i hi => hi.1.2)))
  have tgt := j.cyl h.foil.zRep (Cut.ZRep.std k V)
  have pos : 0 < ZRank.lead k (J.hi.gap V * ε) := ZRank.lead_pos.mpr (mul_pos p he)
  have low := lt_of_eq_of_lt (Cut.gap_of_le transport) pos
  rw [src.gap tgt, ← ZRank.cls_lead] at low
  replace low := ZRank.eventually_lt (src.bdd_gap tgt)
    ((ZRank.bdd_const _).mul (ZRank.bdd_zMass.pow _)) low
  filter_upwards [low,l.tile,hx,h.inj,h.quot] with i li ⟨Y,tile,span⟩ ⟨hx',sx⟩ inj q
  by_contra! fail
  obtain ⟨t,ht,_,good⟩ := T.pat.exists_set i _ (fail.and_eventually inj)
  apply li.not_ge
  have qw := q.within.has_lo
  have eq : T.I.quot (T.B i).lo = T.B i :=
    Ivl.ext qw.quot_lo (by rw [Ivl.quot_hi,q.hi_eq])
  rw [mul_assoc,mul_comm, ← eq, ← Ivl.corect_eq_cyl_quot hv qw,Ivl.corect_comm]
  refine tube h.foil.loc l.loc l.disj h.supports l.support l.bare qw
    (h.foil.supports i).loK hv sv ((span t ht).trans (sup_le_sup_right hv.1 _)) ?_
  intro e et
  obtain ⟨large,free⟩ := good e et
  obtain ⟨hy,sy,le⟩ := tile e
  obtain ⟨hz,sz⟩ := h.test i e
  refine ⟨hy,sy,_,hx'.inf hz,sx.infK sz,?_,le_inf
     ((T.I.rect_mono J inf_le_right le_rfl).trans le) ?_⟩
  · rw [Ivl.gap_eq_size_sub_size T.I,inf_assoc, inf_comm (T.X i e),free,
        inf_eq_right.mpr hx'.1,Ivl.size_lo,sub_zero]
    exact large.le
  · rw [← Ivl.rect_hi_right]
    exact Ivl.rect_mono _ _ inf_le_left hy.2

end Forge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
