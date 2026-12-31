module

public import OAI.NumberTheory.Langlands.BZ.Irr.Stability
import OAI.NumberTheory.Langlands.BZ.Fusion
import OAI.NumberTheory.Langlands.BZ.Cuts
import OAI.NumberTheory.Langlands.BZ.SupportProof

/-!
# Slope filtration and uniqueness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open scoped Classical

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

structure HN (l : List (Irr K)) : Prop where
  each : ∀ x ∈ l, 0 < x.rank ∧ x.Semi x.slope
  pw : l.Pairwise (fun x y => x.slope < y.slope)

variable {l k : List (Irr K)} {x y z : Irr K}

lemma HN.tail (h : HN (x::l)) : HN l :=
  ⟨fun _ m => h.each _ (by simp [m]),(List.pairwise_cons.mp h.pw).2⟩

lemma HN.head (h : HN (x::l)) : 0 < x.rank ∧ x.Semi x.slope :=
  h.each x (by simp)

lemma hn_nil : HN ([] : List (Irr K)) := ⟨by simp,by simp⟩

lemma HN.cons (h : HN l) (p : 0 < x.rank) (s : x.Semi x.slope)
    (b : ∀ y ∈ l, x.slope < y.slope) : HN (x::l) :=
  ⟨List.forall_mem_cons.mpr ⟨⟨p,s⟩,h.each⟩,List.pairwise_cons.mpr ⟨b,h.pw⟩⟩

open Irr
variable [StringTheory K]

lemma Irr.exists_hn (x : Irr K) : ∃ l, HN l ∧ x.Lies l := by
  induction x using Irr.rankInduction with
  | step x ih =>
    rcases x.rank.eq_zero_or_pos with r | p
    · exact ⟨_,hn_nil,lies_nil.mpr (right_of_mem_cuts (left_mem_cuts x) r).1⟩
    let m := x.cuts.filter fun q => 0 < q.1.rank
    have ne : m ≠ 0 := fun e =>
      Multiset.notMem_zero (x,(1 : Irr K)) (e ▸ Multiset.mem_filter.mpr ⟨left_mem_cuts x,p⟩)
    obtain ⟨b,hb,lo⟩ := Multiset.exists_min_image (fun q => q.1.slope) ne
    let n := m.filter (fun q => q.1.slope ≤ b.1.slope)
    have nn : n ≠ 0 := fun e =>
      Multiset.notMem_zero b (e ▸ Multiset.mem_filter.mpr ⟨hb,le_rfl⟩)
    obtain ⟨⟨_,_⟩,h,mx⟩ := Multiset.exists_max_image (fun q => q.1.rank) nn
    obtain ⟨g,w⟩ := Multiset.mem_filter.mp h
    obtain ⟨c0,r⟩ := Multiset.mem_filter.mp g
    obtain ⟨y,z,e,_,f,k⟩ := exists_lies_of_cut c0
    have py : 0 < y.rank := e.symm ▸ r
    have by' : y.slope ≤ b.1.slope := f.symm ▸ w
    obtain ⟨l,s,d⟩ := ih z (by have := rank_cuts k.cut_pair; omega)
    refine ⟨_,s.cons py ⟨?_,excess_self y⟩ ?_,k.cons d⟩
    · rintro ⟨u,v⟩ c
      rcases u.rank.eq_zero_or_pos with a|a
      · simp [excess,a]
      obtain ⟨u',v',b',_,eu,k'⟩ := exists_lies_of_cut c
      have k'' : x.Lies (u' :: v' :: l) := k.append k' d
      obtain ⟨_,hc,_⟩ := k''.cut_cons
      exact (excess_nonneg a).mpr (by'.trans
        ((lo _ (Multiset.mem_filter.mpr ⟨hc,b'.symm ▸ a⟩)).trans_eq eu))
    · cases l with
      | nil => simp
      | cons u t =>
        suffices g : y.slope < u.slope from
          List.forall_mem_cons.mpr ⟨g,fun _ h => g.trans ((List.pairwise_cons.mp s.pw).1 _ h)⟩
        have k' : x.Lies ([y,u] ++ t) := k.cons d
        obtain ⟨v,_,cv,kv,_⟩ := k'.cut_append
        have big : y.rank < v.rank := by
          have := rank_cuts kv.cut_pair
          have := s.head.1
          omega
        have pv := lt_trans py big
        have f' : y.slope < v.slope := by
          by_contra! f'
          have := mx _ (Multiset.mem_filter.mpr
            ⟨Multiset.mem_filter.mpr ⟨cv,pv⟩,f'.trans by'⟩)
          exact big.not_ge (this.trans_eq e.symm)
        apply (excess_pos s.head.1).mp
        have := (excess_pos pv).mpr f'
        rwa [← excess_cut kv.cut_pair, excess_self, zero_add] at this

private lemma prune {α β : Type*} {m : Multiset α} {f : α → Multiset β}
    {p : β → Prop} [DecidablePred p] (q : α → Prop) [DecidablePred q]
    (h : ∀ a ∈ m, ∀ b ∈ f a, p b → q a) :
    (m.bind f).filter p = ((m.filter q).bind f).filter p := by
  rw [Multiset.filter_bind,Multiset.filter_bind,Multiset.bind_filter]
  refine Multiset.bind_congr fun a ma => ?_
  split
  · rfl
  · rename_i n
    simpa [Multiset.filter_eq_nil] using (show ∀ b ∈ f a, ¬ p b from fun _ mb pb => n (h a ma _ mb pb))

lemma HN.lower (h : HN (x::l)) (mz : z ∈ packet (x::l)) : z.Lower x.slope :=
  lower_packet (List.forall_mem_cons.mpr ⟨h.head.2.1, fun _ m =>
    (h.tail.each _ m).2.1.mono ((List.pairwise_cons.mp h.pw).1 _ m).le⟩) mz

private lemma tail_pos (h : HN (x::l)) (my : y ∈ packet l) {u v : Irr K}
    (c : (u,v) ∈ y.cuts) (p : 0 < u.rank) : 0 < u.excess x.slope := by
  cases l with
  | nil =>
    simp at my; subst y
    have := rank_cuts c
    simp at this; omega
  | cons a l =>
    apply (excess_pos p).mpr
    exact lt_of_lt_of_le ((List.pairwise_cons.mp h.pw).1 a (by simp))
      ((excess_nonneg p).mp (h.tail.lower my _ c))

private def outstanding (x : Irr K) (p : Irr K × Irr K) :=
  p.1.slope ≤ x.slope ∧ x.rank ≤ p.1.rank

private lemma prune_out (h : HN (x::l)) (my : y ∈ packet l)
    {a b p : Irr K × Irr K} (c : a ∈ x.cuts) (d : b ∈ y.cuts)
    (m : p ∈ (a.1.cross b.1) ×ˢ (a.2.cross b.2)) (o : outstanding x p) :
    a.1.rank = x.rank ∧ b.1.rank = 0 := by
  have n := (Multiset.mem_product.mp m).1
  rcases b.1.rank.eq_zero_or_pos with e | g
  · have ra := rank_cuts c
    have rb := rank_cross n
    obtain ⟨_,r⟩ := o
    exact ⟨by omega,e⟩
  · refine False.elim ((excess_pos (lt_of_lt_of_le h.head.1 o.2)).not.mpr
      (not_lt.mpr o.1) ?_)
    rw [excess_cross n]
    exact add_pos_of_nonneg_of_pos (h.head.2.1 _ c) (tail_pos h my d g)

private lemma cross_out (h : HN (x::l)) (my : y ∈ packet l) :
    (coprod (x.cross y)).filter (outstanding x) = {(x,y)} := by
  rw [HopfTheory.coprod_cross,box]
  rw [prune (fun a => a.1.rank = x.rank),cuts_left,Multiset.singleton_bind]
  · rw [prune (fun b => b.1.rank = 0),cuts_right,Multiset.singleton_bind]
    · simp [Multiset.product_singleton, outstanding]
    · exact fun _ d _ m o => (prune_out h my (left_mem_cuts x) d m o).2
  · intro a c p mp o
    obtain ⟨_,d,m⟩ := Multiset.mem_bind.mp mp
    exact (prune_out h my c d m o).1

private lemma packet_out (h : HN (x::l)) :
    (coprod (packet (x::l))).filter (outstanding x) = (packet l).map (Prod.mk x) := by
  rw [packet_cons, fusion,Multiset.singleton_bind,coprod,Multiset.bind_assoc,Multiset.filter_bind]
  have he := Multiset.bind_congr (m := packet l) (fun _ m => cross_out h m)
  refine he.trans ?_
  generalize packet l = m
  induction m using Multiset.induction_on <;> simp_all

private lemma packet_found (h : HN (x::l)) (mz : z ∈ packet (x::l))
    {u v : Irr K} (c : (u,v) ∈ z.cuts) (o : outstanding x (u,v)) :
    x = u ∧ v ∈ packet l := by
  have m : (u,v) ∈ (packet l).map (Prod.mk x) := by
    rw [← packet_out h]
    exact Multiset.mem_filter.mpr ⟨Multiset.mem_bind.mpr ⟨_,mz,c⟩,o⟩
  simpa [and_comm] using m

private lemma packet_count (h : HN (x::l)) (y : Irr K) :
    (coprod (packet (x::l))).count (x,y) = (packet l).count y := by
  have e := congrArg (Multiset.count (x,y)) (packet_out h)
  rw [Multiset.count_filter,ite_eq_left (show outstanding x (x,y) from ⟨le_rfl,le_rfl⟩)] at e
  rw [e]
  generalize packet l = m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [Multiset.count_cons,ih]

private lemma unique_mem_bind {α β : Type*} {m : Multiset α} {f : α → Multiset β} {b : β}
    [DecidableEq β]
    (e : (m.bind f).count b = 1)
    {a a' : α} (h : a ∈ m) (k : b ∈ f a) (h' : a' ∈ m) (k' : b ∈ f a') :
    m.count a = 1 ∧ a' = a := by
  obtain ⟨m,rfl⟩ := Multiset.exists_cons_of_mem h
  rw [Multiset.cons_bind,Multiset.count_add] at e
  have := Multiset.count_pos.mpr k
  have no (x) (m' : x ∈ m) (b' : b ∈ f x) : False := by
    have : 0 < (m.bind f).count b :=
      Multiset.count_pos.mpr (Multiset.mem_bind.mpr ⟨_,m',b'⟩)
    omega
  have n : a ∉ m := fun t => no _ t k
  exact ⟨by simp [Multiset.count_eq_zero.mpr n],
    (Multiset.mem_cons.mp h').resolve_right (fun t => no _ t k')⟩

private lemma HN.unique_aux (h : HN l) (hx : x.Lies l) (hy : y.Lies l) :
    (packet l).count x = 1 ∧ y = x := by
  induction l generalizing x y with
  | nil => rw [lies_nil.mp hx,lies_nil.mp hy]; simp
  | cons a l ih =>
    obtain ⟨z,c,k⟩ := hx.cut_cons
    obtain ⟨_,c',k'⟩ := hy.cut_cons
    obtain ⟨e,rfl⟩ := ih h.tail k k'
    exact unique_mem_bind ((packet_count h _).trans e) hx.mem c hy.mem c'

lemma HN.unique (h : HN l) (hx : x.Lies l) (hy : y.Lies l) : x = y :=
  (h.unique_aux hy hx).2

lemma HN.count_eq [DecidableEq (Irr K)] (h : HN l) (hx : x.Lies l) :
    (packet l).count x = 1 := by
  convert (h.unique_aux hx hx).1 using 1
  congr!

private lemma hn_not_nil (h : HN (y::l)) (m : x.Lies (y::l)) (n : x ∈ packet []) : False := by
  simp at n
  obtain ⟨_,c,_⟩ := m.cut_cons
  have := rank_cuts c
  rw [n,rank_one] at this
  have := h.head.1
  omega

lemma HN.rigid (h : HN l) (g : HN k)
    (hx : x.Lies l) (my : y ∈ packet l)
    (hy : y.Lies k) (mx : x ∈ packet k) : l = k := by
  induction l generalizing x y k with
  | nil =>
    cases k
    · rfl
    · exact (hn_not_nil g hy my).elim
  | cons a l ih =>
    cases k with
    | nil => exact (hn_not_nil h hx mx).elim
    | cons b k =>
      obtain ⟨z,c,hz⟩ := hx.cut_cons
      obtain ⟨w,d,hw⟩ := hy.cut_cons
      have r := (excess_nonneg g.head.1).mp (h.lower my _ d)
      have s := (excess_nonneg h.head.1).mp (g.lower mx _ c)
      have e : a = b := by
        rcases le_total a.rank b.rank with t|t
        · exact (packet_found h my d ⟨s,t⟩).1
        · exact (packet_found g mx c ⟨r,t⟩).1.symm
      subst b
      rw [ih h.tail g.tail hz (packet_found h my d ⟨s,le_rfl⟩).2 hw
        (packet_found g mx c ⟨r,le_rfl⟩).2]

lemma HN.list_unique (h : HN l) (g : HN k) (hx : x.Lies l) (gx : x.Lies k) : l = k :=
  h.rigid g hx hx.mem gx gx.mem

end OAI.NumberTheory.Langlands.BZ
