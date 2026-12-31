module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutStep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize

/-!
# Whiskering
-/

public section
noncomputable section

/-!
## Whiskering at the PP level
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {S : PP Mat} {I I' J J' K K' : Ivl S} {R T : Cut S}

namespace Ivl
open Cut

theorem Fwd.tensor (i : I.Fwd I') (j : J.Fwd J') :
    (I ⊗ᵥ J).Fwd (I' ⊗ᵥ J') :=
  ⟨sup_le_sup (tensor_mono i.lo_le j.hi_le) (tensor_mono i.hi_le j.lo_le),
    tensor_mono i.hi_le j.hi_le⟩

theorem Fwd.tensor_left (i : I.Fwd I') (K : Ivl S) :
    (I ⊗ᵥ K).Fwd (I' ⊗ᵥ K) :=
  i.tensor (.refl _)

theorem Fwd.tensor_right (j : J.Fwd J') (I : Ivl S) :
    (I ⊗ᵥ J).Fwd (I ⊗ᵥ J') :=
  (.tensor (.refl _) j)

theorem IsQuot.tensor (i : I.IsQuot I') (j : J.IsQuot J') :
    (I ⊗ᵥ J).IsQuot (I' ⊗ᵥ J') :=
  ⟨(i.fwd.tensor j.fwd).lo_le, by simp only [tensor_hi, i.hi_eq, j.hi_eq]⟩

theorem Fwd.wk (i : I.Fwd I') (j : J.Fwd J') (k : K.Fwd K') (h : R ≤ T) :
    I.wk J R K ≤ I'.wk J' T K' :=
  sup_le_sup (tensor_mono h k.hi_le) (prod_mono (i.tensor k).lo_le (j.tensor k).lo_le)

theorem wk_mono (I J K : Ivl S) (h : R ≤ T) :
    I.wk J R K ≤ I.wk J T K :=
  sup_le_sup (tensor_mono h le_rfl) le_rfl

section
variable (I J) (b : K.Bare)
include b

theorem prod_tensor :
    I.prod J ⊗ᵥ K = (I ⊗ᵥ K).prod (J ⊗ᵥ K) := by
  refine Ivl.ext ?_ (Cut.prod_tensor b _ _)
  have l : K.lo.Bare := fun _ h => b (K.le h)
  rw [tensor_lo, prod_lo, prod_hi, Cut.prod_tensor b, Cut.prod_tensor l, prod_sup_prod]
  rfl

theorem wk_eq_cyl (R) :
    I.wk J R K = (I.prod J).cyl K R := by
  rw [cyl, rect, I.prod_tensor J b]
  rfl

theorem wk_rev (R : Cut S) :
    I.wk J R.rev K = (J.wk I R K).rev := by
  rw [wk, wk, rev_tensor b, rev_sup, rev_prod]

theorem wk_prod (X Y : Cut S) :
    I.wk J (X.prod Y) K = (I.cyl K X).prod (J.cyl K Y) := by
  rw [wk, Cut.prod_tensor b, prod_sup_prod]
  rfl

theorem wk_zero :
    I.wk J (I.zero J) K = (I ⊗ᵥ K).zero (J ⊗ᵥ K) := by
  rw [zero, wk_prod I J b, cyl_hi, cyl_lo]
  rfl

end

end Ivl

namespace Cut.Rel
open Ivl

theorem wk (h : R.Rel I J) (b : K.Bare) :
    (I.wk J R K).Rel (I ⊗ᵥ K) (J ⊗ᵥ K) := by
  rw [Rel, wk_eq_cyl I J b, ← Ivl.prod_tensor I J b]
  exact Has.cyl h K

theorem wk' (h : R.Rel I J) (b : K.Bare) :
    (I.wk J R K).Rel (K ⊗ᵥ I) (K ⊗ᵥ J) := by
  rw [Ivl.tensor_comm K, Ivl.tensor_comm K]
  exact h.wk b

theorem wk_unit (h : R.Rel I J) :
    I.wk J R Cut.unit.ivl = R := by
  rw [Ivl.wk, ivl_hi, tensor_unit]
  -- denominator lo simplify
  simp only [Ivl.tensor_lo, ivl_lo, ivl_hi, tensor_bot, tensor_unit, sup_bot_eq]
  exact sup_eq_left.mpr h.1

theorem wk_eq (h : R.Rel I J) (b : K.Bare) :
    I.wk J R K = R ⊗ᵤ K.hi ⊔ (I.prod J).hi ⊗ᵤ K.lo := by
  rw [wk_eq_cyl I J b]
  exact cyl_eq h K

theorem wk_ivl {X : Cut S} (h : R.Rel I J) (b : X.Bare) :
    I.wk J R X.ivl = R ⊗ᵤ X := by
  rw [wk_eq h (K := X.ivl) b, ivl_hi, ivl_lo, tensor_bot, sup_bot_eq]

theorem wk_wrap (h : R.Rel I J) (b : K.Bare) :
    I.wk J R K = (R ⊗ᵤ K.hi).wrap (I ⊗ᵥ K) (J ⊗ᵥ K) := by
  rw [wrap, ← I.prod_tensor J b, Ivl.clamp, tensor_hi,
    inf_of_le_left (tensor_mono h.2 le_rfl), wk_eq_cyl I J b]
  rfl

end Cut.Rel

namespace Table
open scoped Classical

private def diff (D E : Table S) : Table S := fun p => D p - E p

variable {X X' Y : Cut S} {D E : Table S}

private theorem fin (h : D.Each X Y) (r : Key) : Set.Finite (Function.support
    (fun p : Key × Key => if p.1 + p.2 = r then D p else 0)) := by
  -- via frames
  obtain ⟨_, e, _, rfl⟩ := X.exists_place
  obtain ⟨_, f, _, rfl⟩ := Y.exists_place
  refine ((Set.finite_range e).prod (Set.finite_range f)).subset ?_
  intro p hp
  by_contra hn
  apply hp
  dsimp only
  split
  · exact h.in_of (Cut.place_in ..) (Cut.place_in ..) p hn
  · rfl

private theorem contract_diff (h : D.Each X Y) (k : E.Each X' Y) :
    (diff D E).contract = D.contract - E.contract := by
  apply Pt.ext
  intro r
  rw [contract_apply, Pt.sub_apply, contract_apply, contract_apply,
    ← finsum_sub_distrib (fin h r) (fin k r)]
  exact finsum_congr (fun p => by split <;> [rfl; exact (sub_zero _).symm])

end Table

namespace Ivl
open Cut

theorem Fwd.wk_step (h : I.Fwd J) (b : K.Bare) :
    I.wk J (I.step J) K = (I ⊗ᵥ K).step (J ⊗ᵥ K) := by
  have f := h.tensor_left K
  refine le_antisymm (sup_le ?_ (rel_step ..).1) ?_
  · apply le_pair.mpr
    intro x y hxy
    obtain ⟨D,E,g,rfl,rfl⟩ := (pair_mem_tensor b).mp hxy
    apply f.pair_mem_step.mpr
    have d := g.fst.mono (rel_step I J).dom_le le_rfl
    refine ⟨d.mem, mem_sup_left ?_⟩
    have e : (Table.diff D E).Each J.lo K.hi :=
      ⟨fun l => (h.pair_mem_step.mp ((Table.pair_each.mp g).1 l)).2,
        fun k => sub_mem (g.fst.2 k) (g.snd.2 k)⟩
    exact ⟨_,e,Table.contract_diff d g.snd⟩
  · rw [f.step_eq, tensor_hi, ← diag_tensor b]
    exact sup_le_sup (tensor_mono h.diag_le_step le_rfl) le_rfl

theorem wk_ident (I : Ivl S) {K : Ivl S} (b : K.Bare) :
    I.wk I I.ident K = (I ⊗ᵥ K).ident := by
  simpa using (Fwd.refl I).wk_step b

theorem IsSub.wk_incl (i : I.IsSub J) (b : K.Bare) :
    I.wk J I.ident K = (I ⊗ᵥ K).step (J ⊗ᵥ K) := by
  rw [← i.fwd.wk_step b, i.within.step]

theorem IsQuot.wk_proj (i : J.IsQuot I) (b : K.Bare) :
    I.wk J J.ident K = (J ⊗ᵥ K).ident := by
  have e := i.fwd.wk_step b
  rw [i.within.step', (i.tensor (IsQuot.refl _)).within.step'] at e
  exact e

end Ivl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-!
## Whiskering preserves relation algebra
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {A : Type} [CommRing A] [LinearOrder A] {S : RawSpace A}
  {I I' J J' K L : Ivl S} {R T X Y : Cut S}

namespace Ivl
open Cut

section
variable (I J) (b : K.Bare)
include b

theorem dom_wk (r : Apart K R) :
    (I.wk J R K).dom = I.cyl K R.dom := by
  rw [wk, dom_sup, dom_prod, ← dom_tensor b.hi r.symm.hiK.symm]
  rfl

theorem ran_wk (r : Apart K R) :
    (I.wk J R K).ran = J.cyl K R.ran := by
  rw [wk, ran_sup, ran_prod, ← ran_tensor b.hi r.symm.hiK.symm]
  rfl

theorem wk_sup (r : Apart K R) (t : Apart K T) :
    I.wk J (R ⊔ T) K = I.wk J R K ⊔ I.wk J T K := by
  simp_rw [I.wk_eq_cyl J b]
  exact cyl_sup _ b r t

theorem wk_neg (R : Cut S) :
    I.wk J (-R) K = -(I.wk J R K) := by
  have key (R : Cut S) : I.wk J (-R) K ≤ -(I.wk J R K) :=
    sup_le
      (by rw [neg_tensor b.hi]; exact neg_mono le_sup_left)
      (le_pair.mpr fun _ _ h => mem_sup_right (pair_mem_prod.mpr ⟨h.1, neg_mem h.2⟩))
  exact le_antisymm (key R) (by simpa using neg_mono (key (-R)))

end

end Ivl

namespace Cut.Rel
open Ivl

theorem wk_inf (h : R.Rel I J) (g : T.Rel I J)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K R) (t : Apart K T) :
    I.wk J (R ⊓ T) K = I.wk J R K ⊓ I.wk J T K := by
  simp_rw [wk_eq_cyl I J b]
  exact cyl_inf h g b (i.prodI j) r t

private theorem im (h : R.Rel I J) (X : Cut S) :
    R.image X = (R ⊓ X.prod J.hi).ran := by
  refine ext fun _ => ⟨?_,fun ⟨x,g,e,_⟩ => ⟨x,e,g⟩⟩
  exact fun ⟨x,e,g⟩ => ⟨x,g,e,h.ran_le ⟨x,g⟩⟩

theorem image_wk (h : R.Rel I J) (hx : I.Has X)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K R) (d : Apart K X) :
    (I.wk J R K).image (I.cyl K X) = J.cyl K (R.image X) := by
  rw [im h, ← ran_wk I J b (r.infK (d.prodK j.hiK)),
    h.wk_inf (hx.prod J.has_hi) b i j r (d.prodK j.hiK),
    I.wk_prod J b, cyl_hi, ← im (h.wk b)]

theorem mulVal_wk (h : R.Rel I J)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K R) :
    (I.wk J R K).mulVal = J.cyl K R.mulVal := by
  rw [← h.image_lo, ← h.image_wk I.has_lo b i j r i.loK, cyl_lo, (h.wk b).image_lo]

theorem ker_wk (h : R.Rel I J)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K R) :
    (I.wk J R K).ker = I.cyl K R.ker := by
  rw [← mulVal_rev, ← wk_rev J I b, h.rev.mulVal_wk b j i r.revK, mulVal_rev]

theorem wk_seq (h : R.Rel I J) (g : T.Rel J L)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (l : Apart K L)
    (r : Apart K R) (t : Apart K T) :
    I.wk L (R ≫ₖ T) K = I.wk J R K ≫ₖ J.wk L T K := by
  apply eq_of_dom_mulVal
  · refine sup_le ?_ ((h.wk b).seq (g.wk b)).1
    rw [seq_tensor b.hi r.symm.hiK.symm t.symm.hiK.symm]
    exact seq_mono le_sup_left le_sup_left
  · rw [I.dom_wk L b (r.seqK t), dom_seq, dom_seq, J.dom_wk L b t,
      ← wk_rev J I b, h.rev.image_wk g.has_dom b j i r.revK t.domK]
  · rw [(h.seq g).mulVal_wk b i l (r.seqK t), mulVal_seq, mulVal_seq,
      h.mulVal_wk b i j r, g.image_wk h.has_mulVal b j l t r.mulValK]

theorem wk_add (h : R.Rel I J) (g : T.Rel I J)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K R) (t : Apart K T) :
    I.wk J (R + T) K = I.wk J R K + I.wk J T K := by
  apply eq_of_dom_mulVal
  · refine sup_le ?_ ((h.wk b).add (g.wk b)).1
    rw [add_tensor b.hi r.symm.hiK.symm t.symm.hiK.symm]
    exact add_mono le_sup_left le_sup_left
  · rw [I.dom_wk J b (r.addK t), dom_add, dom_add,
      cyl_inf h.has_dom g.has_dom b i r.domK t.domK, I.dom_wk J b r, I.dom_wk J b t]
  · rw [(h.add g).mulVal_wk b i j (r.addK t), mulVal_add, mulVal_add,
      cyl_sup J b r.mulValK t.mulValK, h.mulVal_wk b i j r, g.mulVal_wk b i j t]

theorem wk_sub (h : R.Rel I J) (g : T.Rel I J)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K R) (t : Apart K T) :
    I.wk J (R - T) K = I.wk J R K - I.wk J T K := by
  rw [sub_def, h.wk_add g.neg b i j r t.negK, wk_neg I J b]
  rfl

theorem size_wk (h : R.Rel I J)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K R) :
    ((I ⊗ᵥ K).prod (J ⊗ᵥ K)).size (I.wk J R K) = (I.prod J).size R * K.rk := by
  rw [wk_eq_cyl I J b, ← I.prod_tensor J b, size_cyl h b (i.prodI j) r]

theorem gap_wk (h : R.Rel I J) (g : T.Rel I J)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K R) (t : Apart K T) :
    (I.wk J R K).gap (I.wk J T K) = R.gap T * K.rk := by
  simp_rw [wk_eq_cyl I J b]
  exact gap_cyl h g b (i.prodI j) r t

theorem wk_wk (h : R.Rel I J) (b : K.Bare) (c : L.Bare)
    (i : Apart K I) (j : Apart K J) (r : Apart K R)
    (i' : Apart L I) (j' : Apart L J) (r' : Apart L R) (e : Apart K L) :
    (I ⊗ᵥ K).wk (J ⊗ᵥ K) (I.wk J R K) L = I.wk J R (K ⊗ᵥ L) := by
  rw [wk_eq_cyl _ _ c, wk_eq_cyl _ _ b, ← I.prod_tensor J b, wk_eq_cyl _ _ (b.tensor c)]
  exact cyl_cyl h b c (i.prodI j) (i'.prodI j') r r' e

theorem wk_right_comm (h : R.Rel I J) (b : K.Bare) (c : L.Bare)
    (i : Apart K I) (j : Apart K J) (r : Apart K R)
    (i' : Apart L I) (j' : Apart L J) (r' : Apart L R) (e : Apart K L) :
    (I ⊗ᵥ K).wk (J ⊗ᵥ K) (I.wk J R K) L = (I ⊗ᵥ L).wk (J ⊗ᵥ L) (I.wk J R L) K := by
  rw [h.wk_wk b c i j r i' j' r' e, h.wk_wk c b i' j' r' i j r e.symm, Ivl.tensor_comm]

end Cut.Rel

namespace Cut
open Ivl

theorem Hom.wk (h : R.Hom I J)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K R) :
    (I.wk J R K).Hom (I ⊗ᵥ K) (J ⊗ᵥ K) :=
  ⟨h.rel.wk b, by rw [dom_wk I J b r, h.dom, cyl_hi],
    by rw [h.rel.mulVal_wk b i j r, h.mulVal, cyl_lo]⟩

theorem Iso.wk (h : R.Iso I J)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K R) :
    (I.wk J R K).Iso (I ⊗ᵥ K) (J ⊗ᵥ K) := by
  refine ⟨h.hom.wk b i j r, ?_⟩
  rw [← wk_rev J I b]
  exact h.rev_hom.wk b j i r.revK

theorem Hom.wk' (h : R.Hom I J)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K R) :
    (I.wk J R K).Hom (K ⊗ᵥ I) (K ⊗ᵥ J) := by
  rw [K.tensor_comm, K.tensor_comm]
  exact h.wk b i j r

theorem Iso.wk' (h : R.Iso I J)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K R) :
    (I.wk J R K).Iso (K ⊗ᵥ I) (K ⊗ᵥ J) := by
  rw [K.tensor_comm, K.tensor_comm]
  exact h.wk b i j r

end Cut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-!
## Changing passive subquotients; images of rectangles
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {A : Type} [CommRing A] [LinearOrder A] {S : RawSpace A}
  {I I' J J' K L : Ivl S} {R T X Y : Cut S}

namespace Ivl
open Cut

theorem cyl_sub (hx : I.Has X) (hy : J.Has Y) (d : DirectKeys I.hi.keys J.hi.keys) :
    I.cyl (J.sub Y) X = I.cyl J X ⊓ (I.hi ⊗ᵤ Y) := by
  rw [cyl_eq hx, hy.sub_hi, sub_lo, cyl_eq hx, sup_comm, sup_comm (X ⊗ᵤ _),
    sup_inf_assoc_of_le _ (tensor_mono le_rfl hy.1), strip_inf hx hy d]

theorem rect_eq_sub (hx : I.Has X) (hy : J.Has Y) :
    I.rect J X Y = I.cyl (J.sub Y) X ⊔ (I ⊗ᵥ J).lo := by
  rw [cyl_eq hx, hy.sub_hi, sub_lo, sup_assoc, sup_eq_right.mpr
    (show I.hi ⊗ᵤ J.lo ≤ (I ⊗ᵥ J).lo from le_sup_right)]
  rfl

theorem cyl_quot (hx : I.Has X) (hy : J.Has Y) :
    I.cyl (J.quot Y) X = I.cyl J X ⊔ I.hi ⊗ᵤ Y := by
  rw [cyl_eq hx, hy.quot_lo, quot_hi, cyl_eq hx, sup_assoc,
    sup_eq_right.mpr (tensor_mono le_rfl hy.1)]

theorem rect_eq_step (hx : I.Has X) (hy : J.Has Y) :
    I.rect J X Y =
      ((I ⊗ᵥ J.sub Y).step (I ⊗ᵥ J)).image (I.cyl (J.sub Y) X) := by
  rw [((J.isSub_sub _).fwd.tensor_right I).image_step (hx.cyl _)]
  exact rect_eq_sub hx hy

theorem corect_eq_step (hx : I.Has X) (hy : J.Has Y) :
    I.corect J X Y =
      ((I ⊗ᵥ J.quot Y).step (I ⊗ᵥ J)).image (I.cyl (J.quot Y) X) := by
  have f := (IsQuot.refl I).tensor (J.isQuot_quot Y)
  rw [f.within.step, (hx.cyl _).image_ident, corect_eq_cyl_quot hx hy]

theorem cyl_inf_corect {Z} (hz : I.Has Z) (hx : I.Has X) (hy : J.Has Y)
    (b : J.Bare) (d : Apart (J,Y) (I,Z,X)) :
    I.cyl J Z ⊓ I.corect J X Y = I.cyl J (Z ⊓ X) ⊔ I.rect J Z Y := by
  have e : I.cyl J Z ≤ I.corect J Z Y := by rw [corect_eq hz hy]; exact le_sup_left
  rw [← inf_eq_left.mpr e, inf_assoc, ← corect_inf_left hz hx hy b d,
    corect_eq (hz.inf hx) hy, rect_eq hz hy b d.fst.symm.fst.symm, inf_comm,
    sup_inf_assoc_of_le _ (I.cyl_mono J inf_le_left), inf_comm (J.cyl I Y)]

end Ivl

namespace Cut
open Ivl

namespace Rel

theorem wk_sub_passive (h : R.Rel I J) (hy : K.Has Y) (b : K.Bare)
    (i : Apart K I) (j : Apart K J) :
    I.wk J R (K.sub Y) = I.wk J R K ⊓ ((I.hi ⊗ᵤ Y).prod (J.hi ⊗ᵤ Y)) := by
  rw [wk_eq_cyl I J (b.sub _), wk_eq_cyl I J b, cyl_sub h hy (directKeys b (i.prodI j)),
    prod_hi, Cut.prod_tensor (b.has hy)]

theorem wk_quot_passive (h : R.Rel I J) (hy : K.Has Y) (b : K.Bare) :
    I.wk J R (K.quot Y) = I.wk J R K ⊔ ((I.hi ⊗ᵤ Y).prod (J.hi ⊗ᵤ Y)) := by
  rw [wk_eq_cyl I J (b.quot _), wk_eq_cyl I J b, cyl_quot h hy,
    prod_hi, Cut.prod_tensor (b.has hy)]

end Rel

theorem image_of_extends (h : R ≤ T) (d : X ⊓ T.dom ≤ R.dom) :
    T.image X = R.image X ⊔ T.mulVal := by
  refine le_antisymm ?_ (sup_le (image_mono_left h) (mulVal_le_image ..))
  rintro y ⟨x,hx,g⟩
  obtain ⟨z,k⟩ := d ⟨hx,y,g⟩
  refine ⟨z,⟨x,hx,k⟩,y-z,?_,add_sub_cancel ..⟩
  have e := sub_mem g (h k)
  simpa [mem_mulVal] using e

namespace Rel

theorem image_sup_lo (h : R.Rel I J) (X : Cut S) :
    R.image (X ⊔ I.lo) = R.image X := by
  rw [sup_comm, image_sup h.has_dom.1, h.image_lo, sup_eq_right.mpr (mulVal_le_image ..)]

theorem image_rect (h : R.Rel I J) (hx : I.Has X) (hy : K.Has Y)
    (b : K.Bare) (i : Apart (K,Y) I) (j : Apart (K,Y) J)
    (r : Apart (K,Y) R) (d : Apart (K,Y) X) :
    (I.wk J R K).image (I.rect K X Y) =
      J.rect K (R.image X) Y ⊔ J.cyl K R.mulVal := by
  have sub {α : Type} [MulAction Sym α] {z : α} (e : Apart (K,Y) z) :
      Apart (K.sub Y) z := (e.symm.fst.subI e.symm.snd).symm
  have ik := i.symm.fst.symm
  have jk := j.symm.fst.symm
  have rk := r.symm.fst.symm
  have le : I.wk J R (K.sub Y) ≤ I.wk J R K :=
    Fwd.wk (.refl _) (.refl _) (K.isSub_sub Y).fwd le_rfl
  rw [rect_eq_sub hx hy, (h.wk b).image_sup_lo, image_of_extends le,
    h.image_wk hx (b.sub _) (sub i) (sub j) (sub r) (sub d),
    h.mulVal_wk b ik jk rk, rect_eq_sub (h.has_image _) hy, sup_assoc,
    sup_eq_right.mpr (h.has_mulVal.cyl K).1]
  rw [dom_wk I J b rk, dom_wk I J (b.sub _) (sub r),
      cyl_sub h.has_dom hy (directKeys b ik)]
  refine le_inf inf_le_right (inf_le_left.trans ?_)
  simpa only [tensor_hi, hy.sub_hi] using (hx.cyl (K.sub Y)).2

theorem image_corect (h : R.Rel I J) (hx : I.Has X) (hy : K.Has Y)
    (b : K.Bare) (i : Apart (K,Y) I) (j : Apart (K,Y) J)
    (r : Apart (K,Y) R) (d : Apart (K,Y) X) :
    (I.wk J R K).image (I.corect K X Y) =
      J.cyl K (R.image X) ⊔ J.rect K R.ran Y := by
  have ik := i.symm.fst.symm
  have jk := j.symm.fst.symm
  have rk := r.symm.fst.symm
  rw [← image_inf_dom, dom_wk I J b rk, inf_comm,
    cyl_inf_corect h.has_dom hx hy b (i.prod (r.domK.prod d)), image_sup,
    h.image_wk (h.has_dom.inf hx) b ik jk rk (rk.domK.infK d.symm.fst.symm),
    inf_comm, image_inf_dom, h.image_rect h.has_dom hy b i j r r.domK, image_dom,
    sup_comm _ (J.cyl K R.mulVal), ← sup_assoc,
    sup_eq_left.mpr (J.cyl_mono K (mulVal_le_image ..))]
  rw [dom_wk I J b rk]
  exact I.cyl_mono K inf_le_left

theorem image_corect' (h : R.Rel I J) (hx : I.Has X) (hy : K.Has Y)
    (b : K.Bare) (i : Apart (K,Y) I) (j : Apart (K,Y) J)
    (r : Apart (K,Y) R) (d : Apart (K,Y) X) :
    (I.wk J R K).image (I.corect K X Y) =
      J.cyl K R.ran ⊓ J.corect K (R.image X) Y := by
  rw [h.image_corect hx hy b i j r d,
    cyl_inf_corect h.has_ran (h.has_image X) hy b (j.prod (r.ranK.prod (r.imageK d))),
    inf_of_le_right (image_le_ran ..)]

end Rel

theorem Hom.image_rect (h : R.Hom I J) (hx : I.Has X) (hy : K.Has Y)
    (b : K.Bare) (i : Apart (K,Y) I) (j : Apart (K,Y) J)
    (r : Apart (K,Y) R) (d : Apart (K,Y) X) :
    (I.wk J R K).image (I.rect K X Y) = J.rect K (R.image X) Y := by
  rw [h.rel.image_rect hx hy b i j r d, h.mulVal, cyl_lo,
    sup_eq_left.mpr ((h.rel.has_image X).rect hy).1]

theorem Hom.rev_image_corect (h : R.Hom I J) (hx : J.Has X) (hy : K.Has Y)
    (b : K.Bare) (i : Apart (K,Y) I) (j : Apart (K,Y) J)
    (r : Apart (K,Y) R) (d : Apart (K,Y) X) :
    (I.wk J R K).rev.image (J.corect K X Y) = I.corect K (R.rev.image X) Y := by
  rw [← wk_rev J I b, h.rel.rev.image_corect' hx hy b j i r.revK d,
    ran_rev, h.dom, cyl_hi, inf_eq_right.mpr ((h.rel.rev.has_image X).corect hy).2]

theorem Iso.image_corect (h : R.Iso I J) (hx : I.Has X) (hy : K.Has Y)
    (b : K.Bare) (i : Apart (K,Y) I) (j : Apart (K,Y) J)
    (r : Apart (K,Y) R) (d : Apart (K,Y) X) :
    (I.wk J R K).image (I.corect K X Y) = J.corect K (R.image X) Y := by
  rw [h.rel.image_corect' hx hy b i j r d,
    h.ran, cyl_hi, inf_eq_right.mpr ((h.rel.has_image X).corect hy).2]

theorem Iso.image_cyl_right (h : R.Iso I J) (hy : K.Has Y)
    (b : K.Bare) (i : Apart (K,Y) I) (j : Apart (K,Y) J)
    (r : Apart (K,Y) R) :
    (I.wk J R K).image (K.cyl I Y) = K.cyl J Y := by
  rw [← rect_hi_left, h.hom.image_rect I.has_hi hy b i j r i.hiK, h.image_hi, rect_hi_left]

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-!
## Whiskering, clamps, and change of interval
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {A : Type} [CommRing A] [LinearOrder A] {S : RawSpace A}
  {I I' J J' K L : Ivl S} {R T X Y : Cut S}

namespace Ivl
open Cut

theorem cyl_clamp (b : K.Bare) (i : Apart K I) (d : Apart K X) :
    I.cyl K (I.clamp X) = (I ⊗ᵥ K).clamp (X ⊗ᵤ K.hi) := by
  rw [clamp, cyl_sup I b (d.infK i.hiK) i.loK, cyl_lo, cyl, rect, sup_assoc, sup_idem,
    clamp, inf_tensor b.hi d.symm.hiK.symm i.hiK.symm.hiK.symm, tensor_hi]

theorem wk_wrap (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K R) :
    I.wk J (R.wrap I J) K = (R ⊗ᵤ K.hi).wrap (I ⊗ᵥ K) (J ⊗ᵥ K) := by
  rw [wk_eq_cyl I J b, wrap, cyl_clamp b (i.prodI j) r, I.prod_tensor J b]
  rfl

theorem step_eq_wrap_diag (I J : Ivl S) :
    I.step J = I.hi.diag.wrap I J := by
  rw [step, wrap_eq, ← seq_assoc, ← ident_ivl]
  have : I.Within I.hi.ivl := ⟨bot_le, le_rfl⟩
  rw [this.seq_ident]

theorem wk_step (b : K.Bare) (i : Apart K I) (j : Apart K J) :
    I.wk J (I.step J) K = (I ⊗ᵥ K).step (J ⊗ᵥ K) := by
  rw [step_eq_wrap_diag, step_eq_wrap_diag, wk_wrap b i j i.hiK.diagK, diag_tensor b.hi, tensor_hi]

theorem clamp_cyl (hx : I.Has X) (b : K.Bare) (i : Apart K I) (j : Apart K J)
    (d : Apart K X) :
    (J ⊗ᵥ K).clamp (I.cyl K X) = J.cyl K (J.clamp X) := by
  rw [← hx.image_step, ← (hx.cyl K).image_step, ← wk_step b i j]
  exact (rel_step ..).image_wk hx b i j (i.identK.seqK j.identK) d

end Ivl
open Ivl

theorem Cut.Rel.wrap_wk (h : R.Rel I J)
    (b : K.Bare) (i : Apart K I) (j : Apart K J) (r : Apart K R)
    (i' : Apart K I') (j' : Apart K J') :
    (I.wk J R K).wrap (I' ⊗ᵥ K) (J' ⊗ᵥ K) = I'.wk J' (R.wrap I' J') K := by
  rw [wk_eq_cyl I J b, Cut.wrap, ← I'.prod_tensor J' b,
    clamp_cyl h b (i.prodI j) (i'.prodI j') r, wk_eq_cyl I' J' b]
  rfl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
