module

public import OAI.Geometry.PlaneColoring.Cover.BeamSymmetry
import OAI.Geometry.PlaneColoring.LocalCoverGeometry

/-!
# Path reduction for the parity classification

Each color needs two live neighbors, which bounds its degree in the graph of pair
blockers. For a four-color palette this graph is a matching. For a five-color
palette it suffices to find a spanning path of blocker pairs. The only possible
additional blocker pair connects the endpoints.
-/

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Parity

open scoped ComplexConjugate

variable {H : Cover} {x : ℂ} {a b c d e : Color} {p q : Palette}

section Degree

private lemma pair_at (h : p.card = 2) (ha : a ∈ p) : ∃ b, a ≠ b ∧ p = {a,b} := by
  obtain ⟨c,d,hcd,rfl⟩ := Finset.card_eq_two.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨_,hcd,rfl⟩
  · exact ⟨_,hcd.symm,Finset.pair_comm ..⟩

variable [H.Good]

-- No more pair blocker edges at a if already all but two neighbors accounted for
private lemma incident {s : Palette}
    (hm : (H.M x).card = s.card + 3) (ha : a ∉ s)
    (hs : ∀ b ∈ s, H.Blocker x {a,b})
    (hp : H.Blocker x p) (hcard : p.card = 2) (hap : a ∈ p) :
    ∃ b ∈ s, p = {a,b} := by
  have ham := hp.subset hap
  obtain ⟨c,d,hac,had,hcd,hc,hd⟩ := H.live_degree (by omega) ham

  have hc' : c ∉ s := fun h => (hs _ h).not_live hc
  have hd' : d ∉ s := fun h => (hs _ h).not_live hd
  have eq : insert a (insert c (insert d s)) = H.M x := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset ham (Finset.insert_subset (hc.1 (by simp))
        (Finset.insert_subset (hd.1 (by simp)) (fun _ h => (hs _ h).subset (by simp))))
    · rw [hm]
      rw [Finset.card_insert_of_notMem (by simp [hac,had,ha]),
        Finset.card_insert_of_notMem (by simp [hcd,hc']), Finset.card_insert_of_notMem hd']
  obtain ⟨b,hab,rfl⟩ := pair_at hcard hap
  refine ⟨b,?_,rfl⟩
  have hb := hp.subset (show b ∈ _ by simp)
  rw [← eq] at hb
  simp only [Finset.mem_insert] at hb
  rcases hb with rfl|rfl|rfl|h
  · contradiction
  · exact (hp.not_live hc).elim
  · exact (hp.not_live hd).elim
  · exact h

lemma four_card (hm : (H.M x).card = 4) (hp : H.Blocker x p) : p.card = 2 := by
  have := hp.two_more
  have := hp.card_ge
  omega

lemma four_disjoint (hm : (H.M x).card = 4) (hp : H.Blocker x p) (hq : H.Blocker x q)
    (ne : p ≠ q) : Disjoint p q := by
  apply Finset.disjoint_left.mpr
  intro a hap haq
  obtain ⟨b,hab,rfl⟩ := pair_at (four_card hm hp) hap
  have h := incident (s := {b}) (by simp [hm]) (by simp [hab]) (by simpa)
    hq (four_card hm hq) haq
  exact ne.symm (by simpa using h)

end Degree

/-- The pair predicate. At distinct colors this is pair blocker membership. -/
def Link (H : Cover) (x : ℂ) (a b : Color) : Prop :=
  H.Letter x {a,b}

lemma Link.block (h : Link H x a b) (hab : a ≠ b) : H.Blocker x {a,b} :=
  ⟨h,(Finset.card_pair hab).ge⟩

lemma link_relabel (σ : Equiv.Perm Color) :
    Link (H.relabel σ) x (σ a) (σ b) ↔ Link H x a b := by
  simpa [Link] using H.letter_relabel σ x {a,b}

lemma link_reflect : Link H.reflect (conj x) a b ↔ Link H x a b := by
  simp [Link]

/-- Path-test obstruction. We will rule this out for multiplicity five. -/
def Bad (H : Cover) (x : ℂ) : Prop :=
  ∀ a b c d e, H.M x = {a,b,c,d,e} →
    Link H x a b → Link H x b c → Link H x c d → Link H x d e →
    ¬ Link H x a e ∧ ((∀ i ∈ H.M x, H.Solid x i) → H.Edge x a e)

lemma Bad.relabel (h : Bad H x) (σ : Equiv.Perm Color) : Bad (H.relabel σ) x := by
  intro a b c d e
  obtain ⟨a,rfl⟩ := σ.surjective a
  obtain ⟨b,rfl⟩ := σ.surjective b
  obtain ⟨c,rfl⟩ := σ.surjective c
  obtain ⟨d,rfl⟩ := σ.surjective d
  obtain ⟨e,rfl⟩ := σ.surjective e

  have hm : ((H.relabel σ).M x = {σ a,σ b,σ c,σ d,σ e}) ↔ (H.M x = {a,b,c,d,e}) := by
    rw [Cover.M_relabel]
    simpa using (Finset.image_inj (s := H.M x) (t := {a,b,c,d,e}) σ.injective)
  rw [hm]
  simpa [link_relabel] using h a b c d e

lemma Bad.reflect (h : Bad H x) : Bad H.reflect (conj x) := by
  simpa [Bad,link_reflect] using h

lemma five_nodup (h : ({a,b,c,d,e} : Palette).card = 5) : [a,b,c,d,e].Nodup := by
  change Multiset.Nodup (↑[a,b,c,d,e] : Multiset Color)
  rw [← Multiset.toFinset_card_eq_card_iff_nodup]
  simpa using h

-- Two given edges already fill the degree at b.
private lemma internal [H.Good] (hm : (H.M x).card = 5)
    (ha : H.Blocker x {a,b}) (hc : H.Blocker x {b,c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hp : H.Blocker x p) (hcard : p.card = 2) (hb : b ∈ p) :
    p = {a,b} ∨ p = {b,c} := by
  rw [Finset.pair_comm a b] at ha ⊢
  simpa using incident (s := {a,c}) (by simp [hm,hac]) (by simp [hab.symm,hbc])
    (by simp [ha,hc]) hp hcard hb

/-- Reduction of the five-case classification to ruling out `Bad`. -/
lemma path_suffices [H.Good] (hm : (H.M x).card = 5) (h : ¬ Bad H x) :
    ∃ a b c d e : Color, H.M x = {a,b,c,d,e} ∧ [a,b,c,d,e].Nodup ∧
      (∀ p : Palette, p.card = 2 → p ≠ {a,e} →
        (H.Blocker x p ↔ p ∈ [{a,b},{b,c},{c,d},{d,e}])) ∧
      (¬ H.Blocker x {a,e} → ¬ H.Edge x a e ∧ ∀ i ∈ H.M x, H.Solid x i) := by
  unfold Bad at h
  -- Unroll the first five quantifiers and path conditions
  push Not at h
  obtain ⟨a,b,c,d,e,hM,hab,hbc,hcd,hde,hend⟩ := h
  have hnd := five_nodup (hM ▸ hm)
  refine ⟨a,b,c,d,e,hM,hnd,?_⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true,not_false_eq_true] at hnd
  obtain ⟨⟨ab,ac,_,ae⟩,⟨bc,bd,_⟩,⟨cd,ce⟩,de⟩ := hnd
  refine ⟨?_, fun h => (hend (fun ha => h (ha.block ae))).symm⟩
  replace hab := hab.block ab
  replace hbc := hbc.block bc
  replace hcd := hcd.block cd
  replace hde := hde.block de
  intro p hp ne
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  refine ⟨fun h => ?_, by rintro (rfl|rfl|rfl|rfl) <;> assumption⟩
  by_cases hb : b ∈ p
  · exact (internal hm hab hbc ab ac bc h hp hb).imp_right Or.inl
  by_cases hc : c ∈ p
  · exact Or.inr ((internal hm hbc hcd bc bd cd h hp hc).imp_right Or.inl)
  by_cases hd : d ∈ p
  · exact Or.inr (Or.inr (internal hm hcd hde cd ce de h hp hd))
  suffices p ⊆ {a,e} from (ne (Finset.eq_of_subset_of_card_le this (by simp [ae,hp]))).elim
  intro i hi
  have hmem := h.subset hi
  rw [hM] at hmem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem ⊢
  rcases hmem with h|rfl|rfl|rfl|h
  · left; exact h
  · contradiction
  · contradiction
  · contradiction
  · right; exact h

end OAI.Geometry.PlaneColoring.Parity
