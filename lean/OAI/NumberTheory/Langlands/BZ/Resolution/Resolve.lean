module

public import OAI.NumberTheory.Langlands.BZ.SlopeFlag
import OAI.NumberTheory.Langlands.BZ.Fusion
import OAI.NumberTheory.Langlands.BZ.ProductList
import OAI.NumberTheory.Langlands.BZ.LetterBasic

/-!
# Grouping segments at equal slopes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.Resolution

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open Irr

private inductive Resolves : List (Seg K) → List (Irr K) → Prop
| nil : Resolves [] []
| cons {l₁ l₂ : List (Seg K)} {x : Irr K} {k : List (Irr K)}
    (center : ∀ s ∈ l₁, s.exp = x.slope) (one : packet (l₁.map Seg.st) = {x})
    (tail : Resolves l₂ k) : Resolves (l₁ ++ l₂) (x::k)

local notation "Asc" => List.Pairwise (fun s t : Seg K => Seg.exp s ≤ Seg.exp t)

variable [StringTheory K]
variable {l l' : List (Seg K)} {k : List (Irr K)} {x y : Irr K}

private lemma Resolves.iso (h : Resolves l k) :
    HIso (induce (l.map Seg.st)) (induce k) := by
  induction h with
  | nil => exact .refl _
  | cons _ one _ ih =>
    rw [List.map_append]
    exact (induce_append _ _).trans (((HIso.iff_constituents _).mpr one).symm.prod ih)

private lemma Resolves.uniq (h : Resolves l k) (g : Resolves l' k) :
    (l : Multiset (Seg K)) = ↑l' := by
  induction h generalizing l' with
  | nil => cases g; rfl
  | @cons l₁ l₂ x k c one t ih =>
    cases g with
    | cons c' one' t' =>
      rw [← Multiset.coe_add, ← Multiset.coe_add, ih t']
      have f {l : List (Seg K)} (e : ∀ s ∈ l, s.exp = x.slope)
          (p : packet (l.map Seg.st) = {x}) :
          PairwiseUnlinked (Multiset.ofList l) ∧ expand ↑l = x.support :=
        ⟨.of_eq_exp _ e,(support_packet_st (by rw [p]; simp)).symm⟩
      rw [(Seg.greedy x.support).unique (f c one) (f c' one')]

omit [StringTheory K] in
private lemma Resolves.mem (h : Resolves l k) :
    ∀ s ∈ l, ∃ y ∈ k, s.exp = y.slope := by
  induction h with
  | nil => simp
  | cons c _ _ ih =>
    intro s m
    rcases List.mem_append.mp m with m|m
    · exact ⟨_,List.mem_cons_self,c _ m⟩
    · obtain ⟨_,u,v⟩ := ih _ m
      exact ⟨_,List.mem_cons_of_mem _ u,v⟩

private lemma exists_asc (h : HN k) : ∃ l, Asc l ∧ Resolves l k := by
  induction k with
  | nil => exact ⟨_,by simp,.nil⟩
  | cons x k ih =>
    obtain ⟨l₂,a,t⟩ := ih h.tail
    obtain ⟨l₁,c,p⟩ := h.head.2.exists_packet
    refine ⟨_,List.pairwise_append.mpr ⟨?_,a,?_⟩,.cons c p t⟩
    · rw [List.pairwise_iff_get]
      intro i j _
      rw [c _ (List.get_mem ..),c _ (List.get_mem ..)]
    · intro s m s' m'
      obtain ⟨y,n,e⟩ := t.mem _ m'
      rw [e,c s m]
      exact ((List.pairwise_cons.mp h.pw).1 y n).le

omit [StringTheory K] [LocalFld K] [IsUltrametricDist K] in
private lemma split_le (a : ℝ) (h : Asc l) (le : ∀ s ∈ l, a ≤ s.exp) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ (∀ s ∈ l₁, s.exp = a) ∧ ∀ s ∈ l₂, a < s.exp := by
  induction l with
  | nil => exact ⟨[],[],by simp⟩
  | cons s l ih =>
    obtain ⟨p,t⟩ := List.pairwise_cons.mp h
    rw [List.forall_mem_cons] at le
    rcases le.1.eq_or_lt with e|lt
    · obtain ⟨l₁,l₂,rfl,c,d⟩ := ih t le.2
      exact ⟨s::l₁,l₂,rfl,List.forall_mem_cons.mpr ⟨e.symm,c⟩,d⟩
    · exact ⟨[],_,rfl,by simp,List.forall_mem_cons.mpr ⟨lt,fun _ m => lt.trans_le (p _ m)⟩⟩

private lemma resolve_asc (l : List (Seg K)) (h : Asc l) :
    ∃ k, HN k ∧ Resolves l k ∧ ∀ y ∈ k, ∃ s ∈ l, y.slope = s.exp := by
  induction l using (measure List.length).wf.induction with
  | _ l ih =>
    rcases l with _ | ⟨s,l⟩
    · exact ⟨_,hn_nil,.nil,by simp⟩
    obtain ⟨p,a⟩ := List.pairwise_cons.mp h
    obtain ⟨l₁,l₂,rfl,c,d⟩ := split_le _ a p
    obtain ⟨k,hk,r,f⟩ := ih l₂ (by change l₂.length < _; simp) (List.pairwise_append.mp a).2.1
    have c₁ : ∀ t ∈ s :: l₁, t.exp = s.exp := List.forall_mem_cons.mpr ⟨rfl,c⟩
    let x := Irr.ofSupport (expand (Multiset.ofList (s::l₁)))
    have u : PairwiseUnlinked (Multiset.ofList (s::l₁)) := .of_eq_exp _ c₁
    have m : x ∈ packet ((s::l₁).map Seg.st) := by rw [u.packet_st]; simp [x]
    have px : 0 < x.rank := by
      rw [rank_packet m]
      exact Nat.add_pos_left s.pos _
    have sm : x.Semi s.exp := semi_packet (by
      intro z zm
      obtain ⟨t,tm,rfl⟩ := List.mem_map.mp zm
      rw [← c₁ t tm]
      exact semi_st _) m
    have e := (excess_zero px).mp sm.2
    rw [← e] at sm c₁ d
    refine ⟨x::k,hk.cons px sm ?_,.cons c₁ u.packet_st r,?_⟩
    · intro y ym
      obtain ⟨t,tm,g⟩ := f _ ym
      rw [g]; exact d t tm
    · rw [List.forall_mem_cons]
      refine ⟨⟨s,List.mem_cons_self,e⟩,fun y ym => ?_⟩
      obtain ⟨t,tm,g⟩ := f _ ym
      exact ⟨t,by simp [tm],g⟩

private lemma Resolves.lies (r : Resolves l k) : x.Lies (l.map Seg.st) ↔ x.Lies k :=
  r.iso.embeds_iff x

private lemma Resolves.packetEq (r : Resolves l k) : packet (l.map Seg.st) = packet k :=
  r.iso.constituents_eq

lemma has (x : Irr K) : x.HasBlocks x.blocks := by
  obtain ⟨_,h,hx⟩ := x.exists_hn
  obtain ⟨_,a,r⟩ := exists_asc h
  exact x.blocks_spec ⟨_,_,rfl,a,r.lies.mpr hx⟩

variable {m : Multiset (Seg K)}

private lemma blocks_eq (hx : x.HasBlocks m) : x.blocks = m := by
  obtain ⟨l,rfl,a,hx⟩ := hx
  obtain ⟨l',e,a',hx'⟩ := has x
  obtain ⟨_,h,r,_⟩ := resolve_asc _ a
  obtain ⟨_,h',r',_⟩ := resolve_asc _ a'
  obtain rfl := h.list_unique h' (r.lies.mp hx) (r'.lies.mp hx')
  exact e.symm.trans (r'.uniq r)

private lemma unique (hx : x.HasBlocks m) (hy : y.HasBlocks m) : x = y := by
  obtain ⟨l,rfl,a,hx⟩ := hx
  obtain ⟨l',e,a',hy⟩ := hy
  obtain ⟨k,h,r,_⟩ := resolve_asc _ a
  obtain ⟨k',h',r',_⟩ := resolve_asc _ a'
  have xk := r.lies.mp hx
  have yk := r'.lies.mp hy
  have p : packet k' = packet k := by
    rw [← r.packetEq,← r'.packetEq]
    exact packet_perm ((Multiset.coe_eq_coe.mp e).map _)
  obtain rfl := h.rigid h' xk (p ▸ yk.mem) yk (p.symm ▸ xk.mem)
  exact h.unique xk yk

private lemma inverse (m : Multiset (Seg K)) : (ofBlocks m).HasBlocks m := by
  obtain ⟨l,rfl,a⟩ := Seg.exists_ascending m
  obtain ⟨x,h⟩ := Irr.exists_lies (l.map Seg.st)
  refine pick_spec _ (fun x : Irr K => x.HasBlocks (Multiset.ofList l)) ⟨x,?_,l,rfl,a,h⟩
  rw [h.rank,totalRank_eq_sum,List.map_map,Multiset.map_coe,Multiset.sum_coe]
  rfl

lemma right (m : Multiset (Seg K)) : (ofBlocks m).blocks = m :=
  blocks_eq (inverse m)

lemma left (x : Irr K) : ofBlocks x.blocks = x :=
  unique (inverse _) (has x)

lemma lies (a : Asc l) (x : Irr K) : x.Lies (l.map Seg.st) ↔ x.blocks = ↑l := by
  refine ⟨fun h => blocks_eq ⟨_,rfl,a,h⟩,fun e => ?_⟩
  obtain ⟨y,h⟩ := Irr.exists_lies (l.map Seg.st)
  rwa [unique (has x) ⟨l,e.symm,a,h⟩]

lemma expand_eq (x : Irr K) : expand x.blocks = x.support := by
  obtain ⟨l,e,a,_⟩ := has x
  exact e ▸ (support_packet_st ((lies a _).mpr e.symm).mem).symm

lemma count [DecidableEq (Irr K)] (l : List (Seg K)) :
    (packet (l.map Seg.st)).count (ofBlocks (Multiset.ofList l)) = 1 := by
  obtain ⟨l',e,a⟩ := Seg.exists_ascending (Multiset.ofList l)
  obtain ⟨_,h,r,_⟩ := resolve_asc _ a
  rw [packet_perm ((Multiset.coe_eq_coe.mp e).symm.map _), r.packetEq]
  exact h.count_eq (r.lies.mp ((lies a _).mpr ((right _).trans e.symm)))

lemma generic_iff (x : Irr K) : x.Generic ↔ PairwiseUnlinked x.blocks := by
  constructor
  · intro g
    obtain ⟨m,⟨u,f⟩,_⟩ := Seg.greedy x.support
    obtain ⟨l,rfl,a⟩ := Seg.exists_ascending m
    have hx := u.packet_st
    rw [f,ofSupport_support g] at hx
    rwa [(lies a _).mp (lies_of_packet_eq hx)]
  · intro u
    obtain ⟨l,e,a,_⟩ := has x
    have hx := ((lies a _).mpr e.symm).mem
    rw [← e] at u
    rw [u.packet_st,Multiset.mem_singleton] at hx
    exact hx.symm ▸ generic_ofSupport _

lemma packet_eq (u : PairwiseUnlinked (Multiset.ofList l)) :
    packet (l.map Seg.st) = {ofBlocks (Multiset.ofList l)} := by
  have g := (generic_iff (ofBlocks (Multiset.ofList l))).mpr (by rwa [right])
  rw [u.packet_st]
  exact congrArg _ ((eq_ofSupport_iff _ _).mpr
    ⟨g,by rw [← expand_eq,right]⟩).symm

lemma st_blocks (s : Seg K) : s.st.blocks = {s} :=
  (lies (l := [s]) (by simp) _).mp (by simp)

end OAI.NumberTheory.Langlands.BZ.Resolution
