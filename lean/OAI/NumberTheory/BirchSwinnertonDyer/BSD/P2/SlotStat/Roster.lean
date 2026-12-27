module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
# Marking axes, and the balanced lemma
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat

open BSD.SharedCat Filter Finset Twist
open scoped Classical

variable {I P S : Type*} [Fintype I]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
  [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
variable {b : SlotStat (Twist I P S)} {s t v : Finset I} {q k : ℤ} {c : ℝ}
variable {Ω : Set (Twist I P S)} {D E : Twist I P S} {i j : I}
variable {ps qs : List (Cut (Twist I P S))} {A : Cut (Twist I P S)}

local notation "T" => Twist I P S

-- Uniform blocks of assumptions in this proof.

variable {K : b.Rig}

/-- Inventory on the axes v covered by cuts, with a key at each. -/
structure Roster (K : b.Rig) (ps : List (Cut T)) (v : Finset I) : Prop where
  support : Supported ps v
  size : ps.length = v.card
  keys (i : I) : i ∈ v → K.key ps i ∅

namespace Roster

omit [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S] in
lemma nil [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)}
    (K : b.Rig) : Roster K [] ∅ :=
  ⟨by simp [Supported],rfl,by simp⟩

variable (h : Roster K ps v)
include h

lemma ticket (ht : Disjoint t v) : Ticket K.key ps t v :=
  ⟨ht,h.support.avoids ht,h.size,fun i hi => ⟨∅,by simp,h.keys i hi⟩⟩

omit h [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S] in
lemma perm [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)} {v : Finset I} {ps qs : List (Cut T)}
    {K : b.Rig} (h : Roster K ps v)
    (hp : ps.Perm qs) : Roster K qs v where
  support A hA := h.support A (hp.mem_iff.mpr hA)
  size := hp.length_eq.symm.trans h.size
  keys i hi := K.key_mono hp.subperm (h.keys i hi)

omit h [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S] in
lemma more [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)} {v : Finset I} {i : I} {ps : List (Cut T)} {A : Cut T}
    {K : b.Rig} (h : Roster K ps v)
    (hi : i ∈ v) : K.key (A :: ps) i ∅ :=
  K.key_mono List.subperm_cons_self (h.keys i hi)

lemma grow (hi : i ∉ v) (ha : A.val.support ⊆ insert i (v : Set I))
    (hk : K.key (A :: ps) i ∅) : Roster K (A :: ps) (insert i v) where
  support := by
    simp only [Supported,List.forall_mem_cons,coe_insert]
    exact ⟨ha,fun B hB => (h.support B hB).trans (Set.subset_insert ..)⟩
  size := by simp [h.size,hi]
  keys j hj := by
    rcases mem_insert.mp hj with rfl|hj
    · exact hk
    · exact h.more hj

omit h [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S] in
lemma first [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)} {i : I} {ps : List (Cut T)} {A : Cut T} {K : b.Rig}
    {lost} (hk : K.key [A] i lost) :
    K.key (A :: ps) i lost :=
  K.key_mono (List.Sublist.subperm (by simp)) hk

lemma root (hi : i ∉ v) (p : Cut P) :
    Roster K (unaryCut i p :: ps) (insert i v) :=
  h.grow hi ((support_unary ..).trans (by simp)) (first (K.unary_key i p))

lemma leaf (hi : i ∉ v) (hj : j ∈ v)
    {r : Cut S} (hk : K.key [seamCut i j r] i {j}) :
    Roster K (seamCut i j r :: ps) (insert i v) :=
  h.grow hi ((support_pair ..).trans (by simp [Set.insert_subset_iff,hj]))
    (K.discharge (ne_of_mem_of_not_mem hj hi).symm (first hk) (h.more hj))

end Roster

omit [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S] in
lemma Rig.generate_cut [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)}
    (K : b.Rig) (i j : I) (r : Cut S) :
    ∃ x y : Cut S, toParent x.val ∧ toParent y.val ∧
      (seamCut i j r : Cut T) = seamCut i j x + seamCut j i y := by
  obtain ⟨x,y,hx,hy,hr⟩ := K.generate r
  exact ⟨x,y,hx,hy,Subtype.ext (by simp [hr])⟩

namespace Roster

lemma balanced_sub {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s t : Finset I} {D : Twist I P S} (hb : D.Balanced s t)
    {E : Twist I P S} (he : ∀ i ∈ t, i ∉ E.support) :
    (D-E).Balanced s t where
  subset := hb.subset
  card := hb.card
  width i hi := by simp [width_eq_zero (he i hi), hb.width i hi]
  null i hi j hj := by simpa [seam_eq_zero_left _ (he i hi)] using hb.null i hi j hj


variable (h : Roster K ps sᶜ)
include h

lemma balance_cut (hb : D.Balanced s t)
    (ha : ∀ j ∈ t, j ∉ A.val.support)
    (hi : i ∈ s) (hit : i ∉ t) {lost}
    (hk : K.key [A] i lost)
    (hl : Disjoint (t ∪ insert i sᶜ) lost) :
    (D - A).Balanced s t ∧ b.Vanishes (A :: ps) D := by
  have dis : Disjoint t sᶜ := disjoint_left.mpr fun _ hj hj' =>
    (mem_compl.mp hj') (hb.subset hj)
  have cnt : (insert i sᶜ).card = (sᶜ).card + 1 := card_insert_of_notMem (by simp [hi])
  have ht : Ticket K.key (A :: ps) t (insert i sᶜ) := by
    refine ⟨by simp [hit,dis], ?_, by rw [List.length_cons,h.size,cnt],fun j hj => ?_⟩
    · simp only [Avoids,List.forall_mem_cons]
      exact ⟨ha,h.support.avoids dis⟩
    · rcases mem_insert.mp hj with rfl|hj
      · exact ⟨_,hl,first hk⟩
      · exact ⟨∅,by simp,h.more hj⟩
  refine ⟨balanced_sub hb ha,fun k => ?_⟩
  by_cases hk : k < t.card
  · exact ht.floor (.of_null (fun i hi j hj => by simpa using hb.null i hi j hj)
      fun j hj => by simp [hb.width j hj]) hk
  · apply ht.ceil (.of_null hb.null fun j hj => (hb.width j hj).ge)
    rw [cnt, ← card_add_card_compl s, hb.card]
    omega

/-- Balanced lemma: every slot imposing an extra cut supported off
the independent half (within active axes) is numerically zero. -/
lemma balanced (hb : D.Balanced s t)
    (hA : A.val.support ⊆ (s : Set I) \ t) :
    b.Vanishes (A :: ps) D := by
  let R (A : Cut T) := ∀ D, Twist.Balanced D s t →
    (D - A).Balanced s t ∧ b.Vanishes (A :: ps) D
  suffices hr : R A from (hr _ hb).2
  have hz : R 0 := fun E he => ⟨by simpa,K.zero ps E⟩
  have ha (x y : Cut T) (hx : R x) (hy : R y) : R (x+y) := by
    intro E he
    obtain ⟨he₁,hv₁⟩ := hy _ he
    obtain ⟨he₂,hv₂⟩ := hx _ he₁
    rw [sub_sub, add_comm y.val] at he₂
    exact ⟨he₂,K.add_vanishes hv₂ hv₁⟩
  have edge (i j) (hi : i ∈ (s : Set I) \ t) (hj : j ∈ (s : Set I) \ t)
      (hne : i ≠ j) (r : Cut S) (hr : toParent r.val) : R (seamCut i j r) := by
    intro E he
    refine h.balance_cut he ?_ hi.1 hi.2 (K.edge_key hne hr) ?_
    · intro k hk hs
      exact (support_pair _ _ _ hs).elim (ne_of_mem_of_not_mem hk hi.2)
        (ne_of_mem_of_not_mem hk hj.2)
    · have hjs : j ∈ s := hj.1
      have hjt : j ∉ t := hj.2
      simp [hjs,hjt,hne.symm]
  have rz (x) (hx : x = 0) : R x := hx.symm ▸ hz
  refine cut_of_components R hz ha A ?_ ?_
  · intro i
    by_cases he : A.val.pole i = 0
    · exact rz _ (Subtype.ext (by simp [he]))
    obtain ⟨hi,hit⟩ := hA (Or.inl he)
    generalize (⟨_, A.2.1 i⟩ : Cut P) = p
    intro E hm
    refine h.balance_cut hm (fun j hj hs => ?_) hi hit (K.unary_key i p) (by simp)
    exact ne_of_mem_of_not_mem hj hit (support_unary _ _ hs)
  · intro i j hne
    by_cases he : A.val.seam i j = 0
    · exact rz _ (Subtype.ext (by simp [he]))
    have hi := hA (Or.inr ⟨j,he⟩)
    have hj := hA (show j ∈ A.val.support from
      by_contra fun hn => he (seam_eq_zero_right _ i hn))
    obtain ⟨x,y,hx,hy,hxy⟩ := K.generate_cut i j ⟨_, A.2.2 i j⟩
    rw [hxy]
    exact ha _ _ (edge _ _ hi hj hne x hx) (edge _ _ hj hi hne.symm y hy)

end Roster

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
