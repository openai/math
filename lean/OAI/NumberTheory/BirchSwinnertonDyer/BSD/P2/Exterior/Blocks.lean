module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Bipartite obstruction

Erase an edge between the two sides that is not in any perfect
matching. We want an independent half avoiding **both** endpoints.
Delete the endpoints: there can't be a perfect bipartite matching
on what's left, so use a Hall-deficient set.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P2.Exterior

open Finset Function
open scoped Classical

variable {I : Type} {G : SimpleGraph I}

/-- A perfect matching, as a partner involution. -/
@[ext]
structure PM (G : SimpleGraph I) where
  mate : I → I
  twice : Involutive mate
  adj (i) : G.Adj i (mate i)

def Half [Fintype I] (s : Finset I) : Prop := Fintype.card I = 2*s.card

variable [Fintype I] {s : Finset I}

lemma Half.eq (h : Half s) : s.card = sᶜ.card := by
  rw [card_compl, h]
  omega

lemma Half.compl (h : Half s) : Half sᶜ := by
  unfold Half
  rw [← h.eq, h]

/-- A crossing injection gives a perfect matching. -/
lemma pm_of_cross (h : Half s)
    (f : s → I) (off : ∀ i, f i ∉ s) (edge : ∀ i, G.Adj i.val (f i))
    (inj : Injective f) : ∃ p : PM G, ∀ i : s, p.mate i = f i := by
  let l : s → ↥(sᶜ) := fun i => ⟨f i, mem_compl.mpr (off i)⟩
  have lc : Injective l := fun _ _ e => inj (congrArg Subtype.val e)
  let e := Equiv.ofBijective l ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨lc, by simpa [card_compl] using h.eq⟩)
  let m i := if hi : i ∈ s then (e ⟨i,hi⟩).val else (e.symm ⟨i,mem_compl.mpr hi⟩).val
  have left (i : s) : m i = (e i).val := _root_.dite_eq_left i.prop
  have right (j : ↥(sᶜ)) : m j = (e.symm j).val := _root_.dite_eq_right (mem_compl.mp j.prop)
  refine ⟨⟨m,?_,?_⟩, left⟩
  · intro i
    by_cases hi : i ∈ s
    · simpa [← left ⟨i,hi⟩] using (right (e ⟨i,hi⟩))
    · simpa [← right ⟨i,mem_compl.mpr hi⟩] using (left (e.symm ⟨i,mem_compl.mpr hi⟩))
  · intro i
    by_cases hi : i ∈ s
    · rw [show m i = _ from left ⟨i,hi⟩]
      exact edge ⟨i,hi⟩
    · let j : ↥(sᶜ) := ⟨i,mem_compl.mpr hi⟩
      rw [show m i = _ from right j]
      have : G.Adj (e.symm j).val (e (e.symm j)).val := edge _
      simpa using this.symm

omit [Fintype I] in
lemma obstruction (x y : Finset I)
    (bad : ∀ f : x → I, Injective f → (∀ i, f i ∈ y ∧ G.Adj i.val (f i)) → False) :
    ∃ a ⊆ x, ∃ b ⊆ y, b.card < a.card ∧ ∀ i ∈ a, ∀ j ∈ y, G.Adj i j → j ∈ b := by
  let nbr (i : x) := y.filter (G.Adj i)
  have h : ¬ ∀ t : Finset x, t.card ≤ (t.biUnion nbr).card := by
    intro h
    obtain ⟨f,inj,e⟩ := (all_card_le_biUnion_card_iff_existsInjective' nbr).mp h
    exact bad f inj (fun i => mem_filter.mp (e i))
  obtain ⟨t,h⟩ := not_forall.mp h
  refine ⟨t.image Subtype.val, ?_, t.biUnion nbr, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j,-,rfl⟩ := mem_image.mp hi
    exact j.prop
  · intro i hi
    obtain ⟨j,-,hj⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hj).1
  · rw [card_image_of_injective _ Subtype.val_injective]
    exact not_le.mp h
  · intro i hi k hk edge
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨j,hj, mem_filter.mpr ⟨hk, edge⟩⟩

lemma Half.deficient (h : Half s) (none : ¬ Nonempty (PM G)) :
    ∃ a ⊆ s, ∃ b ⊆ sᶜ, b.card < a.card ∧ ∀ i ∈ a, ∀ j ∈ sᶜ, G.Adj i j → j ∈ b :=
  obstruction s sᶜ fun f inj edge =>
    let ⟨p,_⟩ := pm_of_cross h f (fun i => mem_compl.mp (edge i).1) (fun i => (edge i).2) inj
    none ⟨p⟩

variable {i j : I}

/-- If no perfect matching uses ij find a half avoiding i and j,
independent for all edges across the original partition. -/
lemma Half.avoid (h : Half s) (hi : i ∈ s) (hj : j ∉ s)
    (adj : G.Adj i j)
    (bad : ∀ p : PM G, p.mate i ≠ j) :
    ∃ u, Half u ∧ i ∉ u ∧ j ∉ u ∧ ∀ k ∈ u, k ∈ s → ∀ l ∈ u, l ∉ s → ¬ G.Adj k l := by
  let x := s.erase i
  let y := sᶜ.erase j
  have no (f : x → I) (inj : Injective f) (edge : ∀ k, f k ∈ y ∧ G.Adj k.val (f k)) :
      False := by
    let g (k : s) := if ne : k.val ≠ i then f ⟨k.val,mem_erase.mpr ⟨ne,k.prop⟩⟩ else j
    obtain ⟨p,e⟩ := pm_of_cross (G := G) h g (by
      intro k; unfold g; split
      · exact mem_compl.mp (mem_of_mem_erase (edge _).1)
      · exact hj) (by
      intro k; unfold g; split
      · rename_i ne; exact (edge ⟨_,mem_erase.mpr ⟨ne,k.prop⟩⟩).2
      · rename_i ne; simpa [not_not.mp ne] using adj) (by
      intro k l
      unfold g
      split_ifs with u v v
      · exact fun e => Subtype.ext (congrArg (Subtype.val : x → I) (inj e))
      · intro e
        exact False.elim ((mem_erase.mp (edge _).1).1 e)
      · intro e
        exact False.elim ((mem_erase.mp (edge _).1).1 e.symm)
      · exact fun _ => Subtype.ext ((not_not.mp u).trans (not_not.mp v).symm))
    exact bad p (by simpa [g] using e ⟨i,hi⟩)
  obtain ⟨a,ax,b,by',lt,n⟩ := obstruction x y no
  have ha {k} (hk : k ∈ a) := mem_erase.mp (ax hk)
  have hy {k} (hk : k ∈ y) : k ∉ s :=
    mem_compl.mp (mem_of_mem_erase hk)
  have enough : s.card ≤ (a ∪ (y \ b)).card := by
    have dis : Disjoint a (y \ b) := disjoint_left.mpr fun k hk ht =>
      hy (mem_sdiff.mp ht).1 (ha hk).2
    rw [card_union_of_disjoint dis, card_sdiff_of_subset by']
    have : y.card = s.card - 1 :=
      (card_erase_of_mem (mem_compl.mpr hj)).trans (by rw [h.eq])
    omega
  obtain ⟨u,sub,c⟩ := exists_subset_card_eq enough
  refine ⟨u,by unfold Half; rw [c,h], ?_, ?_, ?_⟩
  · intro t
    rcases mem_union.mp (sub t) with ht|ht
    · exact (ha ht).1 rfl
    · exact hy (mem_sdiff.mp ht).1 hi
  · intro t
    rcases mem_union.mp (sub t) with ht|ht
    · exact hj (ha ht).2
    · exact (mem_erase.mp (mem_sdiff.mp ht).1).1 rfl
  · intro k hk ks l hl ls kl
    have a := (mem_union.mp (sub hk)).resolve_right fun h => hy (mem_sdiff.mp h).1 ks
    have b' := mem_sdiff.mp ((mem_union.mp (sub hl)).resolve_left fun h => ls (ha h).2)
    exact b'.2 (n _ a _ b'.1 kl)

end BSD.P2.Exterior
end

/-!
# Cold blocks

Given blocks unmoved by a perfect matching, and
an independent half, each block is divided in half.
-/

@[expose] public noncomputable section

namespace BSD.P2.Exterior
open scoped Classical

variable {ι : Type} {J : ι → Type} {I : Type} (e : (Σ b, J b) ≃ I)

def block (i : I) : ι := (e.symm i).1

def leg (b) : J b ↪ I :=
  ⟨fun k => e ⟨b,k⟩, fun _ _ h => sigma_mk_injective (e.injective h)⟩

@[simp] lemma block_leg (b) (k) : block e (leg e b k) = b :=
  congrArg Sigma.fst (e.symm_apply_apply _)

lemma exists_leg (i) (b) (h : block e i = b) : ∃ k, leg e b k = i := by
  subst b
  exact ⟨(e.symm i).2,e.apply_symm_apply _⟩

/-- Active axes in a block. -/
def active (s : Finset I) {J : Type} [Fintype J] (f : J → I) : Finset J :=
  Finset.univ.filter (fun j => f j ∈ s)

@[simp] lemma mem_active (s : Finset I) {J : Type} [Fintype J] (f : J → I) (j) :
    j ∈ active s f ↔ f j ∈ s := by simp [active]

variable [Fintype I] {s : Finset I} {G : SimpleGraph I}

lemma half_of_injection {m : I → I} (hinj : Function.Injective m)
    (p : ∀ i, m i ∈ s ↔ i ∉ s) : Half s := by
  have l : s.card ≤ sᶜ.card :=
    Finset.card_le_card_of_injOn m
      (fun i hi => Finset.mem_compl.mpr ((p i).not.mpr (not_not.mpr hi)))
      hinj.injOn
  have r : sᶜ.card ≤ s.card :=
    Finset.card_le_card_of_injOn m (fun i hi => (p i).mpr (Finset.mem_compl.mp hi)) hinj.injOn
  have := Finset.card_compl s
  have := Finset.card_le_univ s
  unfold Half
  omega

def Independent (s : Finset I) (G : SimpleGraph I) := ∀ i ∈ s, ∀ j ∈ s, ¬ G.Adj i j

lemma Half.across (h : Half s) (n : Independent s G) (p : PM G) (i) :
    p.mate i ∈ s ↔ i ∉ s := by
  have e : s.image p.mate = sᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_compl.mpr (fun l => n j hj _ l (p.adj j))
    · rw [Finset.card_image_of_injective _ p.twice.injective, ← h.eq]
  rw [← Finset.mem_compl, ← e, Finset.mem_image]
  exact ⟨fun hi => ⟨_,hi,p.twice i⟩, by rintro ⟨j,hj,rfl⟩; rwa [p.twice j]⟩

lemma Half.blocks (h : Half s) (n : Independent s G) (p : PM G)
    (loc : ∀ i, block e (p.mate i) = block e i) (b) [Fintype (J b)] :
    Half (active s (leg e b)) := by
  choose f eq using fun k => exists_leg e _ _ ((loc _).trans (block_leg e b k))
  apply half_of_injection (m := f)
  · intro k l kl
    apply (leg e b).injective
    apply p.twice.injective
    rw [← eq, ← eq, kl]
  · intro k
    rw [mem_active,mem_active,eq]
    exact h.across n p _

variable (g : (Σ b, J b) ≃ I)

/-- Pick the cold side in blocks admitting r, warm elsewhere. -/
def pick (s : Finset I) (r : ι → Prop) : Finset I :=
  Finset.univ.filter fun i => i ∈ s ↔ r (block g i)

@[simp] lemma mem_pick (r : ι → Prop) (i) :
    i ∈ pick g s r ↔ (i ∈ s ↔ r (block g i)) := by simp [pick]

variable [Fintype ι] [∀ b, Fintype (J b)]

lemma half_of_blocks (h : ∀ b, Half (active s (leg g b))) : Half s := by
  rw [Half,← Fintype.card_congr g,Fintype.card_sigma]
  simp_rw [show ∀ b, Fintype.card (J b) = _ from h,← Finset.mul_sum]

  congr 1
  calc
    _ = ∑ b, ∑ k, if leg g b k ∈ s then 1 else 0 := by
      simp_rw [← Finset.sum_filter]; simp [active]
    _ = ∑ i, if i ∈ s then 1 else 0 := by
      rw [← g.sum_comp (fun i => if i ∈ s then 1 else 0),Fintype.sum_sigma];rfl
    _ = _ := by simp

lemma half_pick (h : ∀ b, Half (active s (leg g b))) (r : ι → Prop) :
    Half (pick g s r) := by
  apply half_of_blocks g
  intro b
  by_cases e : r b
  · convert h b using 1
    ext; simp [e]
  · convert (h b).compl using 1
    ext; simp [e]

end BSD.P2.Exterior
end

/-! Uniqueness via cycles in the symmetric difference. -/

noncomputable section

namespace BSD.P2.Exterior

open SimpleGraph
open scoped Classical symmDiff

variable {I : Type} {G : SimpleGraph I}

def PM.sub (p : PM G) : G.Subgraph where
  verts := Set.univ
  Adj i j := p.mate i = j
  adj_sub := by rintro i _ rfl; exact p.adj i
  edge_vert := by simp
  symm := ⟨by rintro i _ rfl; exact p.twice i⟩

lemma PM.perfect (p : PM G) : p.sub.IsPerfectMatching :=
  ⟨fun _ _ => ⟨_,rfl,fun _ h => Eq.symm h⟩, fun _ => Set.mem_univ _⟩

public lemma PM.unique [Finite I] (h : G.IsAcyclic) (p q : PM G) : p = q := by
  ext i
  by_contra ne
  let H := p.sub.spanningCoe ∆ q.sub.spanningCoe
  have edge : H.Adj i (p.mate i) := by
    left
    exact ⟨rfl,Ne.symm ne⟩
  have cyc : H.IsCycles := p.perfect.symmDiff_isCycles q.perfect
  obtain ⟨_,w,c,-⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mp
    ⟨edge,cyc.reachable_deleteEdges edge⟩
  have le : H ≤ G := by
    rintro x y (a|a)
    · exact p.sub.adj_sub a.1
    · exact q.sub.adj_sub a.1
  exact h.anti le w c

variable [Fintype I]

/-- A larger side of a bipartition. -/
public lemma side (h : G.IsAcyclic) :
    ∃ s : Finset I, Fintype.card I ≤ 2*s.card ∧
      ∀ i j, G.Adj i j → (i ∈ s ↔ j ∉ s) := by
  obtain ⟨c⟩ := h.isBipartite
  let s := Finset.univ.filter fun i => c i = 0
  have ok i j (a : G.Adj i j) : i ∈ s ↔ j ∉ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    have := c.valid a
    omega
  by_cases k : Fintype.card I ≤ 2*s.card
  · exact ⟨_,k,ok⟩
  · exact ⟨sᶜ, by rw [Finset.card_compl]; omega, fun i j a => by simpa using (ok i j a).not⟩

end BSD.P2.Exterior

end
end OAI.NumberTheory.BirchSwinnertonDyer
