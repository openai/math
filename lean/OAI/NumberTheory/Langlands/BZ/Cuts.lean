module

public import OAI.NumberTheory.Langlands.BZ.Fusion
import OAI.NumberTheory.Langlands.ProductAdjunction
import OAI.NumberTheory.Langlands.JacquetBasic
import OAI.NumberTheory.Langlands.SmRep.TensorBasic
import OAI.NumberTheory.Langlands.SmRep.LengthBasic

/-!
# The cut coproduct

Connection with individual Jacquet modules. Edges and cusp criterion.
Compatibility of lying with taking cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n a b : ℕ}
variable {π : SmRep (MGL n K)} {p : Irr K × Irr K}

lemma HIso.cutsRep_eq {σ : SmRep (MGL a K)} (h : HIso π σ) : cutsRep π = cutsRep σ := by
  obtain ⟨rfl,h⟩ := h
  unfold cutsRep
  exact Finset.sum_congr rfl fun s _ => pairs_congr (h.jacquet s.a s.b s.eqn)

lemma mem_cutsRep : p ∈ cutsRep π ↔
    ∃ s : Split n, p ∈ pairs (jacquet s.a s.b s.eqn π) := by simp [cutsRep, Multiset.mem_sum]

lemma rank_cutsRep (hp : p ∈ cutsRep π) : p.1.rank + p.2.rank = n := by
  obtain ⟨s,h⟩ := mem_cutsRep.mp hp
  rw [(rank_pairs h).1, (rank_pairs h).2, s.eqn]

lemma msFilter_sum {α β : Type*} (P : α → Prop) [DecidablePred P] (s : Finset β)
    (f : β → Multiset α) :
    (∑ x ∈ s, f x).filter P = ∑ x ∈ s, (f x).filter P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Multiset.filter_add, ih]

lemma filter_cutsRep (h : a+b=n) (π : SmRep (MGL n K)) :
    ((cutsRep π).filter fun p => p.1.rank = a) = pairs (jacquet a b h π) := by
  rw [cutsRep, msFilter_sum, Fintype.sum_eq_single (⟨a,b,h⟩ : Split n)]
  · exact Multiset.filter_eq_self.mpr fun p hp => (rank_pairs hp).1
  · intro s hs
    exact Multiset.filter_eq_nil.mpr fun p hp he =>
      hs (Split.a_injective ((rank_pairs hp).1.symm.trans he))

lemma mem_pairs_jacquet (h : a+b=n) :
    p ∈ pairs (jacquet a b h π) ↔ p ∈ cutsRep π ∧ p.1.rank = a := by
  rw [← filter_cutsRep, Multiset.mem_filter]

namespace Irr

variable {x y z : Irr K}

lemma rank_cuts (h : (y,z) ∈ x.cuts) : y.rank + z.rank = x.rank := rank_cutsRep h

lemma cuts_ofRep (h : π.Irred) : (ofRep π).cuts = cutsRep π := (HIso.ofRep h).cutsRep_eq

lemma mem_cuts [LengthTheory K] [PairTheory K] (h : y.rank + z.rank = x.rank) :
    (y,z) ∈ x.cuts ↔ (y.rep.outer z.rep).IsSubquotient (jacquet _ _ h x.rep) := by
  refine Iff.trans ?_ (mem_pairs (finiteLength_jacquet _ _ h x.irred.finiteLength)
    (x := y) (y := z) rfl rfl)
  rw [mem_pairs_jacquet]
  exact (and_iff_left rfl).symm

section Edges

variable [PairTheory K]

lemma cuts_left (x : Irr K) :
    (x.cuts.filter fun p => p.1.rank = x.rank) = {(x,1)} := by
  rw [cuts, filter_cutsRep (Nat.add_zero _),
    pairs_congr ((jacquet_zero_right x.rep).trans ((SmRep.IsIso.refl _).outer rep_one.symm)),
    pairs_outer x.irred.finiteLength (irred 1).finiteLength, constituents_rep,
    constituents_rep, Multiset.product_singleton]

lemma cuts_right (x : Irr K) :
    (x.cuts.filter fun p => p.1.rank = 0) = {(1,x)} := by
  rw [cuts, filter_cutsRep (Nat.zero_add _),
    pairs_congr ((jacquet_zero_left x.rep).trans (rep_one.symm.outer (.refl _))),
    pairs_outer (irred 1).finiteLength x.irred.finiteLength, constituents_rep,
    constituents_rep, Multiset.product_singleton]

@[simp] lemma cuts_one : (1 : Irr K).cuts = {(1,1)} := by
  rw [← cuts_right]
  refine (Multiset.filter_eq_self.mpr ?_).symm
  rintro ⟨y,z⟩ h
  exact (Nat.add_eq_zero_iff.mp (rank_cuts h)).1

lemma left_mem_cuts (x : Irr K) : (x,1) ∈ x.cuts := by
  have : (x,1) ∈ ({(x,1)} : Multiset (Irr K × Irr K)) := Multiset.mem_singleton.mpr rfl
  rw [← x.cuts_left] at this
  exact (Multiset.mem_filter.mp this).1

lemma right_mem_cuts (x : Irr K) : (1,x) ∈ x.cuts := by
  have : (1,x) ∈ ({(1,x)} : Multiset (Irr K × Irr K)) := Multiset.mem_singleton.mpr rfl
  rw [← x.cuts_right] at this
  exact (Multiset.mem_filter.mp this).1

lemma left_of_mem_cuts (h : (y,z) ∈ x.cuts) (hz : z.rank = 0) : y = x ∧ z = 1 := by
  have he := x.cuts_left
  have hh := rank_cuts h
  rw [hz, add_zero] at hh
  exact Prod.mk.inj (Multiset.mem_singleton.mp (he ▸ Multiset.mem_filter.mpr ⟨h,hh⟩))

lemma right_of_mem_cuts (h : (y,z) ∈ x.cuts) (hy : y.rank = 0) : y = 1 ∧ z = x :=
  Prod.mk.inj (Multiset.mem_singleton.mp (x.cuts_right ▸ Multiset.mem_filter.mpr ⟨h,hy⟩))

end Edges
end Irr

namespace Irr

variable {x y z : Irr K}

section Cusp

variable [LengthTheory K]

lemma not_cuspidal_iff : ¬ Cuspidal x.rep ↔
    ∃ y z, (y,z) ∈ x.cuts ∧ 0 < y.rank ∧ 0 < z.rank := by
  rw [cuspidal_iff_jacquet]
  constructor
  · intro h
    push Not at h
    obtain ⟨a,b,e,ha,hb,hs⟩ := h
    obtain ⟨⟨y,z⟩,hp⟩ := Multiset.exists_mem_of_ne_zero
      ((pairs_eq_zero (finiteLength_jacquet a b e x.irred.finiteLength)).not.mpr
        (not_subsingleton_iff_nontrivial.mpr hs))
    obtain ⟨hy,hz⟩ := rank_pairs hp
    exact ⟨y,z,((mem_pairs_jacquet e).mp hp).1, hy.symm ▸ ha, hz.symm ▸ hb⟩
  · rintro ⟨y,z,hp,hy,hz⟩ hc
    have e := rank_cuts hp
    have hm := (mem_pairs_jacquet e).mpr ⟨hp,rfl⟩
    rw [(pairs_eq_zero (finiteLength_jacquet _ _ e x.irred.finiteLength)).mpr
      (hc _ _ e hy hz)] at hm
    simp at hm

lemma cuts_cusp [PairTheory K] (hc : Cuspidal x.rep) (hx : 0 < x.rank) :
    x.cuts = {(x,1)} + {(1,x)} := by
  rw [← x.cuts_left, ← x.cuts_right]
  refine (Multiset.filter_add_not (fun p => p.1.rank = x.rank) x.cuts).symm.trans ?_
  congr 1
  apply Multiset.filter_congr
  rintro ⟨y,z⟩ h
  change y.rank ≠ x.rank ↔ y.rank = 0
  have : ¬ (0 < y.rank ∧ 0 < z.rank) := fun hp =>
    not_cuspidal_iff.mpr ⟨y,z,h,hp⟩ hc
  have := rank_cuts h
  omega

end Cusp

variable [LengthTheory K] [PairTheory K]

lemma Embeds.cut {σ : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
    (h : x.Embeds (prod σ τ)) :
    ∃ y z, (y,z) ∈ x.cuts ∧ y.Embeds σ ∧ z.Embeds τ := by
  have e := h.rank.symm
  obtain ⟨f,hf⟩ := (embeds_iff rfl).mp ((prod_prodAt e σ τ).embeds_iff x |>.mp h)
  have hn : frobenius e f ≠ 0 :=
    (map_ne_zero_iff _ (frobenius e).injective).mpr
      (SmRep.Hom.ne_zero_of_injective hf x.irred.nontrivial)
  obtain ⟨⟨y,z⟩,hp,hy,hz⟩ := exists_pair_embeds (finiteLength_jacquet a b e x.irred.finiteLength) hn
  exact ⟨y,z,((mem_pairs_jacquet e).mp hp).1,hy,hz⟩

lemma Lies.cut_append [LowerAssociation K] {l l' : List (Irr K)} (h : x.Lies (l ++ l')) :
    ∃ y z, (y,z) ∈ x.cuts ∧ y.Lies l ∧ z.Lies l' := (lies_append.mp h).cut

lemma Lies.cut_cons {l : List (Irr K)} (h : x.Lies (y :: l)) :
    ∃ z, (y,z) ∈ x.cuts ∧ z.Lies l := by
  obtain ⟨y',z,hc,hy,hz⟩ := Embeds.cut (σ := y.rep) (τ := induce l) h
  obtain rfl := (embeds_rep_iff _ _).mp hy
  exact ⟨z,hc,hz⟩

lemma Lies.cut_pair (h : x.Lies [y,z]) : (y,z) ∈ x.cuts := by
  obtain ⟨z',hc,hz⟩ := h.cut_cons
  obtain rfl := lies_singleton.mp hz
  exact hc

end Irr

section

variable [HopfTheory K] {x y z : Irr K}

lemma Irr.cut_cross (hz : z ∈ x.cross y) (hp : p ∈ z.cuts) :
    ∃ u ∈ x.cuts, ∃ v ∈ y.cuts, p.1 ∈ u.1.cross v.1 ∧ p.2 ∈ u.2.cross v.2 := by
  rw [← mem_box, ← coprod_cross, mem_coprod]
  exact ⟨z,hz,hp⟩

lemma cut_packet_cons {l : List (Irr K)} (hz : z ∈ packet (x :: l)) (hp : p ∈ z.cuts) :
    ∃ y ∈ packet l, ∃ u ∈ x.cuts, ∃ v ∈ y.cuts, p.1 ∈ u.1.cross v.1 ∧ p.2 ∈ u.2.cross v.2 := by
  obtain ⟨y,hy,hz⟩ := mem_packet_cons.mp hz
  exact ⟨y,hy,Irr.cut_cross hz hp⟩

end

end OAI.NumberTheory.Langlands.BZ
