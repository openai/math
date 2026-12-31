module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ForgeTests
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutRectMix
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FoilRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk

/-!
# Products of synthesis patterns and linked seams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter

variable {S : Space}

lemma Ivl.IsQuot.quot_lo_eq {S : PP Mat} {I J : Ivl S} (h : J.IsQuot I) :
    I.quot J.lo = J :=
  Ivl.ext h.within.has_lo.quot_lo (by rw [Ivl.quot_hi,h.hi_eq])

lemma Ivl.IsQuot.corect_lo {S : PP Mat} {I J I' J' : Ivl S}
    (hi : I'.IsQuot I) (hj : J'.IsQuot J) :
    I.corect J I'.lo J'.lo = (I' ⊗ᵥ J').lo := by
  have e := Ivl.tensor_quot_quot hi.within.has_lo hj.within.has_lo
  rw [hi.quot_lo_eq,hj.quot_lo_eq] at e
  rw [e,(hi.within.has_lo.corect hj.within.has_lo).quot_lo]

namespace Forge

variable {E R : Type} {s t : Set Wire} {I J : Ivl S}
variable {k l : ℕ} {T : Target S k E} {U : Target S l R}

private lemma rect_support (si : Supports s I) (sj : Supports t J)
    {x y} (sx : Supports s x) (sy : Supports t y) :
    Supports (s ∪ t) (I.rect J x y) :=
  (si.mono Set.subset_union_left).rectK (sj.mono Set.subset_union_right)
    (sx.mono Set.subset_union_left) (sy.mono Set.subset_union_right)

lemma Ready.prod (p : Ready T) (q : Ready U) (d : Disjoint T.s U.s) :
    Ready (T.prod U) where
  foil := p.foil.tensor q.foil d
  quot := (p.quot.and q.quot).mono fun _ h => h.1.tensor h.2
  bare := p.bare.tensor q.bare
  supports := (p.supports.mono Set.subset_union_left).tensorI
    (q.supports.mono Set.subset_union_right)
  test i e := ⟨(p.test i e.1).1.rect (q.test i e.2).1,
    rect_support p.supports q.supports (p.test i e.1).2 (q.test i e.2).2⟩
  inj := by
    filter_upwards [p.quot,q.quot,p.inj,q.inj] with i h g a b
    dsimp only [Target.prod,Pattern.prod]
    rw [eventually_curry_iff]
    filter_upwards [a] with u hu
    filter_upwards [b] with v hv
    obtain ⟨x,sx⟩ := p.test i u
    obtain ⟨y,sy⟩ := q.test i v
    rw [inf_comm,← h.corect_lo g,
      Ivl.rect_inf_corect x y h.within.has_lo g.within.has_lo q.bare
        ⟨_,_,q.foil.loc,p.foil.loc,q.supports.prod (sy.prod (q.foil.supports i).loK),
          p.supports.prod (sx.prod (p.foil.supports i).loK),d.symm⟩,
      (inf_comm ..).trans hu,(inf_comm ..).trans hv,Ivl.rect_lo_left _ y,
      Ivl.rect_lo_right x,sup_idem]
  large := by
    intro ε he
    obtain ⟨δ,hd,d1,de⟩ : ∃ δ > (0:ℝ), 0 ≤ 1 - δ ∧ 1 - ε ≤ (1 - δ) * (1 - δ) :=
      ⟨min 1 (ε/2),lt_min one_pos (by positivity),sub_nonneg.mpr (min_le_left ..),
        by nlinarith [min_le_right 1 (ε/2)]⟩
    filter_upwards [p.large hd,q.large hd] with i a b e
    obtain ⟨x,sx⟩ := p.test i e.1
    obtain ⟨y,sy⟩ := q.test i e.2
    dsimp only [Target.prod]
    rw [Ivl.size_rect x y q.bare
      ⟨_,_,q.foil.loc,p.foil.loc,q.supports.prod sy,p.supports.prod sx,d.symm⟩]
    apply (mul_le_mul_of_nonneg_right de (pow_nonneg (zMass_pos i).le _)).trans
    rw [pow_add,mul_mul_mul_comm]
    exact mul_le_mul (a _) (b _) (mul_nonneg d1 (pow_nonneg (zMass_pos i).le _)) x.size_nonneg

lemma tile_span {y c} (hy : J.Has y) (bj : J.Bare)
    (dy : Apart y I) (lo : (I ⊗ᵥ J).lo ≤ c)
    {x : E → Cut S} {f : Finset E} (span : I.hi ≤ I.lo ⊔ f.sup x)
    (h : ∀ e ∈ f, Apart y (x e) ∧ I.rect J (x e) y ≤ c) :
    I.rect J I.hi y ≤ c := by
  classical
  apply (Ivl.rect_mono I J span le_rfl).trans
  clear span
  suffices Apart y (I.lo ⊔ f.sup x) ∧ I.rect J (I.lo ⊔ f.sup x) y ≤ c from this.2
  induction f using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty,sup_bot_eq,Ivl.rect_lo_left I hy]
    exact ⟨dy.loK,lo⟩
  | @insert e f _ ih =>
    obtain ⟨d,u⟩ := h e (Finset.mem_insert_self ..)
    obtain ⟨d',v⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.sup_insert,sup_left_comm,Ivl.rect_sup_left I J (bj.hi.of_le hy.2) d d']
    exact ⟨d.supK d',sup_le u v⟩

/-- Product seam in tensor-exchanged order. -/
lemma Link.prod (p : Ready T) (q : Ready U)
    {C D} (a : Link T I s C) (b : Link U J t D)
    (d : Disjoint (T.s ∪ s) (U.s ∪ t)) :
    Link (T.prod U) (I ⊗ᵥ J) (s ∪ t)
      (fun i => (T.I ⊗ᵥ I).rect (U.I ⊗ᵥ J) (C i) (D i)) := by
  rw [Set.disjoint_union_left,Set.disjoint_union_right,Set.disjoint_union_right] at d
  obtain ⟨⟨pq,pb⟩,aq,ab⟩ := d
  refine ⟨a.loc.union b.loc,(a.support.mono Set.subset_union_left).tensorI
    (b.support.mono Set.subset_union_right),a.bare.tensor b.bare,
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨a.disj,pb⟩,
      Set.disjoint_union_right.mpr ⟨aq.symm,b.disj⟩⟩,?_,?_⟩
  · intro i
    dsimp only [Target.prod]
    rw [Ivl.tensor_exchange q.bare a.bare b.bare
      ⟨_,_,p.foil.loc,q.foil.loc,p.supports,q.supports,pq⟩
      ⟨_,_,p.foil.loc,a.loc,p.supports,a.support,a.disj⟩
      ⟨_,_,p.foil.loc,b.loc,p.supports,b.support,pb⟩
      ⟨_,_,q.foil.loc,a.loc,q.supports,a.support,aq.symm⟩
      ⟨_,_,q.foil.loc,b.loc,q.supports,b.support,b.disj⟩
      ⟨_,_,a.loc,b.loc,a.support,b.support,ab⟩]
    exact (a.has i).rect (b.has i)
  filter_upwards [a.tile,b.tile] with i ⟨x,tx,sx⟩ ⟨y,ty,sy⟩
  refine ⟨fun e => I.rect J (x e.1) (y e.2), ?_, ?_⟩
  · rintro ⟨u,v⟩
    obtain ⟨ix,ax,c⟩ := tx u
    obtain ⟨jy,by',d⟩ := ty v
    refine ⟨ix.rect jy,rect_support a.support b.support ax by',?_⟩
    obtain ⟨hx,sx'⟩ := p.test i u
    obtain ⟨hy,sy'⟩ := q.test i v
    have pa := p.supports.prod sx'
    have qb := q.supports.prod sy'
    have aa := a.support.prod ax
    have bb := b.support.prod by'
    dsimp only [Target.prod]
    rw [Ivl.rect_exchange hx hy ix jy q.bare a.bare b.bare
      ⟨_,_,p.foil.loc,q.foil.loc,pa,qb,pq⟩ ⟨_,_,p.foil.loc,a.loc,pa,aa,a.disj⟩
      ⟨_,_,p.foil.loc,b.loc,pa,bb,pb⟩ ⟨_,_,q.foil.loc,a.loc,qb,aa,aq.symm⟩
      ⟨_,_,q.foil.loc,b.loc,qb,bb,b.disj⟩ ⟨_,_,a.loc,b.loc,aa,bb,ab⟩]
    exact Ivl.rect_mono _ _ c d
  · rintro f ⟨g,hg,h⟩
    rw [← Ivl.rect_hi_hi]
    refine tile_span J.has_hi b.bare
      ⟨_,_,b.loc,a.loc,b.support.hiK,a.support,ab.symm⟩ le_sup_left (sx g hg) ?_
    intro u hu
    obtain ⟨g',hg',mem⟩ := h u hu
    obtain ⟨ix,ax,_⟩ := tx u
    have ap : Apart (x u) J := ⟨_,_,a.loc,b.loc,ax,b.support,ab⟩
    refine ⟨ap.hiK.symm,?_⟩
    rw [Ivl.rect_comm]
    refine tile_span ix a.bare ap (by rw [Ivl.tensor_comm]; exact le_sup_left) (sy g' hg') ?_
    intro v hv
    rw [Ivl.rect_comm]
    exact ⟨⟨_,_,a.loc,b.loc,ax,(ty v).2.1,ab⟩,le_sup_of_le_right
      (Finset.le_sup (f := fun e : E × R => I.rect J (x e.1) (y e.2)) (mem v hv))⟩

end Forge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
