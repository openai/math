module

public import OAI.Geometry.PlaneColoring.Cover.InterfaceLeaves
public import OAI.Geometry.PlaneColoring.Cover.Crown

/-!
# Blockers versus edges at a crown

Elementary graph consequences of parity. At a vertex touched by a
blocker, at most two other present colors can be nonneighbors (at
most one in the fourfold case), since edge degree is at least two.
In particular an unordered pair which is neither interface nor
blocker is unique if it exists.
-/

public section

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x : ℂ} {p q : Palette} {a b c d : Color}

variable [H.Good]

/-- By minimum degree, saturating a vertex with nonedges forces
the other edges. -/
lemma Blocker.saturated (h : H.Blocker x q) (ha : a ∈ q)
    (hs : p ⊆ H.M x) (hn : ∀ c ∈ p, ¬ H.Edge x a c)
    (hc : (H.M x).card ≤ p.card + 2)
    (hb : b ∈ H.M x) (hb' : b ∉ p) : H.Edge x a b := by
  obtain ⟨c,d,cd,e,e'⟩ := h.degree ha
  have nc : c ∉ p := fun h => hn _ h e
  have nd : d ∉ p := fun h => hn _ h e'
  have eq : insert c (insert d p) = H.M x := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.insert_subset e.right (Finset.insert_subset e'.right hs)) ?_
    simpa [cd,nc,nd] using hc
  rw [← eq, Finset.mem_insert, Finset.mem_insert] at hb
  rcases hb with rfl|rfl|hb
  · exact e
  · exact e'
  · contradiction

lemma Blocker.card_two_of_four (h : H.Blocker x p) (h4 : (H.M x).card ≤ 4) :
    p.card = 2 := by
  have := h.card_ge
  have := h.two_more
  omega

lemma Blocker.four_cross (h : H.Blocker x p) (h4 : (H.M x).card ≤ 4)
    (ha : a ∈ p) (hb : b ∈ H.M x) (hb' : b ∉ p) : H.Edge x a b := by
  have pc := h.card_two_of_four h4
  refine h.saturated ha h.subset ?_ (by omega) hb hb'
  intro c hc e
  have eq : ({a,c} : Palette) = p := by
    refine Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,ha,hc]) ?_
    simp [e.ne,pc]
  subst p
  exact h.pair_nonedge e

variable [H.HasParity]

lemma D.blocker_at (h : H.D x) (ha : a ∈ H.M x) : ∃ b, H.Blocker x {a,b} := by
  obtain ⟨h4,p,q,ne,hp,hq⟩ := h
  have eq : p ∪ q = H.M x := by
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset hp.subset hq.subset) ?_
    rw [Finset.card_union_of_disjoint (HasParity.four_matching H x h4 _ _ hp hq ne),
      hp.card_two_of_four h4.le, hq.card_two_of_four h4.le, h4]
  have key : ∀ p : Palette, H.Blocker x p → a ∈ p → ∃ b, H.Blocker x {a,b} := by
    intro p hp ha
    obtain ⟨b,c,-,rfl⟩ := Finset.card_eq_two.mp (hp.card_two_of_four h4.le)
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ⟨_,hp⟩
    · exact ⟨_,hp.pair_reverse⟩
  rw [← eq, Finset.mem_union] at ha
  exact ha.elim (key p hp) (key q hq)

lemma D.of_nonedge (h : H.D x) (ha : a ∈ H.M x) (hb : b ∈ H.M x) (ab : a ≠ b)
    (he : ¬ H.Edge x a b) : H.Blocker x {a,b} := by
  obtain ⟨c,hc⟩ := h.blocker_at ha
  by_cases bc : b = c
  · exact bc ▸ hc
  exact (he (hc.four_cross h.1.le (by simp) hb (by simp [ab.symm,bc]))).elim

lemma Blocker.of_nonedge (h : H.Blocker x {a,b}) (h' : H.Blocker x {a,c}) (bc : b ≠ c)
    (hd : d ∈ H.M x) (ad : a ≠ d) (he : ¬ H.Edge x a d) : H.Blocker x {a,d} := by
  by_cases bd : b = d
  · exact bd ▸ h
  by_cases cd : c = d
  · exact cd ▸ h'
  exfalso
  refine he (h.saturated (p := {a,b,c}) (by simp) ?_ ?_ ?_ hd
    (by simp [ad.symm,Ne.symm bd,Ne.symm cd]))
  · exact Finset.insert_subset (h.subset (by simp)) (Finset.insert_subset (h.subset (by simp))
      (Finset.singleton_subset_iff.mpr (h'.subset (by simp))))
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact fun h => h.ne rfl
    · exact h.pair_nonedge
    · exact h'.pair_nonedge
  · simpa [h.pair_ne,h'.pair_ne,bc] using HasParity.card_le H x

private lemma Crown.star (h : H.Crown x) :
    ∃ gap : Palette, gap.card ≤ 2 ∧
    ∀ a ∈ H.M x, (∃ b, H.Blocker x {a,b}) ∧
      (a ∈ gap ∨ ∀ b ∈ H.M x, a ≠ b → ¬ H.Edge x a b → H.Blocker x {a,b}) := by
  rcases h with h | h5
  · exact ⟨∅, by simp, fun a ha => ⟨h.blocker_at ha, .inr (fun _ => h.of_nonedge ha)⟩⟩
  obtain ⟨a,b,c,d,e,eq,nd,paths,-⟩ := HasParity.five H x h5
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at nd
  obtain ⟨⟨ab,ac,ad,ae,_⟩,⟨bc,bd,be,_⟩,⟨cd,ce,_⟩,⟨de,_⟩,_⟩ := nd
  have via (p : Palette) (m : Color) (hc : p.card = 2) (hm : m ∈ p)
      (am : a ≠ m) (me : m ≠ e) : p ∈ [{a,b},{b,c},{c,d},{d,e}] → H.Blocker x p :=
    (paths p hc (by rintro rfl; simp [am.symm,me] at hm)).mpr
  have ha : H.Blocker x {a,b} := via _ b (by simp [ab]) (by simp) ab be (by simp)
  have hb : H.Blocker x {b,c} := via _ b (by simp [bc]) (by simp) ab be (by simp)
  have hc : H.Blocker x {c,d} := via _ d (by simp [cd]) (by simp) ad de (by simp)
  have hd : H.Blocker x {d,e} := via _ d (by simp [de]) (by simp) ad de (by simp)
  refine ⟨{a,e}, by simp [ae], ?_⟩
  intro i hi
  simp only [eq, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨_,ha⟩,.inl (by simp)⟩
  · exact ⟨⟨_,hb⟩,.inr (fun _ => ha.pair_reverse.of_nonedge hb ac)⟩
  · exact ⟨⟨_,hc⟩,.inr (fun _ => hb.pair_reverse.of_nonedge hc bd)⟩
  · exact ⟨⟨_,hd⟩,.inr (fun _ => hc.pair_reverse.of_nonedge hd ce)⟩
  · exact ⟨⟨_,hd.pair_reverse⟩,.inl (by simp)⟩

lemma Crown.blocker_at (h : H.Crown x) (ha : a ∈ H.M x) : ∃ b, H.Blocker x {a,b} := by
  obtain ⟨_,_,hs⟩ := h.star
  exact (hs a ha).1

lemma Crown.missing_unique (h : H.Crown x)
    (ha : a ∈ H.M x) (hb : b ∈ H.M x) (ab : a ≠ b)
    (he : ¬ H.Edge x a b) (hn : ¬ H.Blocker x {a,b})
    (hc : c ∈ H.M x) (hd : d ∈ H.M x) (cd : c ≠ d)
    (he' : ¬ H.Edge x c d) (hn' : ¬ H.Blocker x {c,d}) :
    ({a,b} : Palette) = {c,d} := by
  obtain ⟨gap,hg,hs⟩ := h.star
  have key {a b : Color} (ha : a ∈ H.M x) (hb : b ∈ H.M x) (ab : a ≠ b)
      (he : ¬ H.Edge x a b) (hn : ¬ H.Blocker x {a,b}) : ({a,b} : Palette) = gap := by
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset ?_
      (Finset.singleton_subset_iff.mpr ?_)) (by simpa [ab])
    · exact (hs a ha).2.resolve_right fun h => hn (h b hb ab he)
    · exact (hs b hb).2.resolve_right fun h => hn (h a ha ab.symm (mt Edge.symm he)).pair_reverse
  rw [key ha hb ab he hn, key hc hd cd he' hn']

end OAI.Geometry.PlaneColoring.Cover
