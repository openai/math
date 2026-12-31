module

public import OAI.Geometry.PlaneColoring.Tiles.Snapshot.System

/-!
# Band immunity

Along a band we can test each side against **any** token safe for
the companion color. Both test bits are constant for a post-edge.

If the bits differ, there are two possibilities:
* one of the tiles of the band is a center, and the same center occurs
  in the post-edge;
* the whole band stays in a patch, hence is pure (not through).
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Tiles.Snapshot

open Function Grid Relation Set

variable {P : Post} {C : Carrier P} {δ : ℝ} (S : Snapshot C δ)

variable {S} {p q : S.Contact} {d : S.D} {s t : P.Token}

/-! ### Comparing on bands -/

theorem Step.bit (h : Step p q) (hs : Safe P s (S.label (S.tile p.head))) :
    S.B.b (S.tok p.tail) s = S.B.b (S.tok q.tail) s := by
  have he := h.tail
  obtain ⟨f,i,j,⟨h₁,h₂⟩,⟨h₃,_⟩,_⟩ := h
  rw [Contact.tail_rev] at h₁
  rw [Contact.head_rev] at h₂
  rw [← h₂, ← h₃, ← S.row, ← S.row]
  rcases eq_or_ne (S.rep f (i+1)) (S.rep f j) with e|e
  · rw [e]
  have hc : P.color (S.rep f i) = S.label (S.tile p.head) := by rw [S.rep_color,h₁]
  obtain ⟨_,ha,hc'⟩ := C.aa (S.rep_mem ..) (S.rep_mem ..) (S.rep_mem f i) e
    (by rw [S.rep_color,S.rep_color,h₂,h₃,he])
    (by rw [hc,S.rep_color,h₂]; exact p.ne)
  rw [hc] at hc'
  rw [S.B.symm _ s, S.B.symm _ s]
  exact of_not_not fun hn => hs (S.B.witness ha hn) hc'

theorem Track.bit (h : Track p q) (hs : Safe P s (S.label (S.tile p.head))) :
    S.B.b (S.tok p.tail) s = S.B.b (S.tok q.tail) s := by
  induction h with
  | refl => rfl
  | tail h e ih =>
    rw [ih]
    rw [Track.head h] at hs
    rcases e with e|e
    · exact e.bit hs
    · exact (e.bit (by rwa [e.head])).symm

theorem Track.edge_bit (h : Track p q) (he : P.Edge s t)
    (ht : P.color t = S.label (S.tile p.head)) :
    S.B.b (S.tok p.tail) s = S.B.b (S.tok q.tail) s :=
  h.bit (ht ▸ safe_edge he)

variable (S)

theorem rowTail (d : S.D) :
    S.B.b (S.wit d.1 d.2) = S.B.b (S.tok (S.start d).tail) :=
  S.row ..

theorem rowHead (d : S.D) :
    S.B.b (S.wit d.1 (d.2+1)) = S.B.b (S.tok (S.start d).head) :=
  S.row ..

theorem back_bit (d : S.D) (hs : Safe P s (S.label (S.tgt d))) :
    S.B.b (S.wit d.1 d.2) s = S.B.b (S.wit (S.back d).1 ((S.back d).2+1)) s := by
  rw [S.rowTail d, S.rowHead (S.back d)]
  exact (S.track_back d).bit hs

theorem back_bit' (d : S.D) (hs : Safe P s (S.label (S.src d))) :
    S.B.b (S.wit d.1 (d.2+1)) s = S.B.b (S.wit (S.back d).1 (S.back d).2) s := by
  rw [S.rowHead d, S.rowTail (S.back d)]
  exact (S.track_back d).rev.bit hs

theorem band_compare (he : P.Edge s t)
    (hs : P.color s = S.label (S.src d)) (ht : P.color t = S.label (S.tgt d)) :
    S.B.b (S.wit d.1 d.2) s = S.B.b (S.wit (S.back d).1 ((S.back d).2+1)) s ∧
    S.B.b (S.wit d.1 (d.2+1)) t = S.B.b (S.wit (S.back d).1 (S.back d).2) t :=
  ⟨S.back_bit d (ht ▸ safe_edge he),
   S.back_bit' d (hs ▸ safe_edge (P.edge_symm he))⟩

/-! ### Mismatches and patch confinement -/

variable {S}

/-- A contact not touching a center and with mismatching tests against some post-edge. -/
def Fault (p : S.Contact) : Prop :=
  ¬ S.Center (S.tile p.tail) ∧ ¬ S.Center (S.tile p.head) ∧
  ∃ s t, P.Edge s t ∧ P.color s = S.label (S.tile p.tail) ∧
    P.color t = S.label (S.tile p.head) ∧
    S.B.b (S.tok p.tail) s ≠ S.B.b (S.tok p.head) t

theorem Track.fault (h : Track p q) (hp : Fault p) : Fault q := by
  obtain ⟨hc,hc',s,t,he,hs,ht,hn⟩ := hp
  unfold Fault
  rw [← h.tail, ← h.head]
  rw [h.edge_bit he ht] at hn
  have e : S.B.b (S.tok p.head) t = S.B.b (S.tok q.head) t :=
    h.rev.edge_bit (P.edge_symm he) hs
  exact ⟨hc, hc', s, t, he, hs, ht, hn.trans_eq e⟩

variable {f : Face} {u : Set ℂ} {j k : S.J}

theorem Fault.site (hp : Fault p) {i r} (hi : f.vert i = p.tail) (hr : f.vert r = p.head) :
    S.site f ∈ ⋃₀ S.patches := by
  unfold Fault at hp
  rw [← hi, ← hr] at hp
  obtain ⟨hc,hc',s,t,he,hs,ht,hn⟩ := hp
  rw [← S.row, ← S.row] at hn
  have ne : P.color (S.rep f i) ≠ P.color (S.rep f r) := by
    rw [S.rep_color, S.rep_color, hi, hr]
    exact p.ne
  apply (S.controls.edge (S.rep_mem ..) (S.rep_mem ..) ne he
    ((S.rep_color ..).trans hs.symm) ((S.rep_color ..).trans ht.symm) hn).resolve_right
  rintro (⟨h,_⟩|⟨h,_⟩)
  · exact hc ((S.carries_rep ..).center_iff.mp h)
  · exact hc' ((S.carries_rep ..).center_iff.mp h)

theorem site_patch_iff (h : S.site f ∈ ⋃₀ S.patches) (hu : u ∈ S.patches) (i) :
    S.site f ∈ u ↔ S.pos (f.vert i) ∈ u := by
  refine ⟨fun hm => S.site_patch hu hm i, fun hm => ?_⟩
  obtain ⟨v,hv,hf⟩ := h
  exact S.patch_unique hv hu (S.site_patch hv hf i) hm ▸ hf

theorem Step.patch (h : Step p q) (hp : Fault p) (hu : u ∈ S.patches) :
    S.pos p.tail ∈ u ↔ S.pos q.tail ∈ u := by
  obtain ⟨f,i,r,⟨h₁,h₂⟩,⟨h₃,_⟩,_⟩ := h
  have hs := hp.site h₂ h₁
  rw [Contact.head_rev] at h₂
  rw [← h₂, ← h₃, ← site_patch_iff hs hu, ← site_patch_iff hs hu]

theorem Track.patch (h : Track p q) (hp : Fault p) (hu : u ∈ S.patches) :
    S.pos p.tail ∈ u ↔ S.pos q.tail ∈ u := by
  induction h with
  | refl => rfl
  | tail h e ih =>
    rw [ih]
    have hm := Track.fault h hp
    rcases e with e|e
    · exact e.patch hm hu
    · exact (e.patch (e.track.symm.fault hm) hu).symm

theorem Fault.confinement (h : Fault (S.start d)) :
    ∃ u ∈ S.patches, S.site d.1.1 ∈ u ∧ S.site (S.back d).1.1 ∈ u := by
  obtain ⟨u,hu,hm⟩ := h.site (S.start_on d).1 (S.start_on d).2
  refine ⟨u,hu,hm,?_⟩
  have ht := S.track_back d
  have he := S.start_on (S.back d)
  have hs := (ht.fault h).site he.2 he.1
  exact (site_patch_iff hs hu ((S.back d).2+1)).mpr
    ((ht.patch h hu).mp (S.site_patch hu hm d.2))

theorem colors_patch (hu : u ∈ S.patches) (hj : S.site j.1 ∈ u) (hk : S.site k.1 ∈ u) :
    S.colors j = S.colors k := by
  obtain ⟨I,hc,hi⟩ := S.patch_palette hu
  have e (l : S.J) (hl : S.site l.1 ∈ u) : S.colors l = I := by
    apply Finset.eq_of_subset_of_card_le _ (by rwa [S.colors_card])
    intro a ha
    obtain ⟨_,hm,rfl⟩ := S.hasColors l a ha
    exact hi hl hm
  rw [e _ hj,e _ hk]

theorem Fault.pure (h : Fault (S.start d)) : ¬ S.Through d := by
  obtain ⟨_,hu,hj,hk⟩ := h.confinement
  exact not_not_intro (colors_patch hu hj hk)

variable (S)

/-- The two possibilities for mismatches at a band. -/
theorem fault_or_shares (he : P.Edge s t)
    (hs : P.color s = S.label (S.src d)) (ht : P.color t = S.label (S.tgt d))
    (hn : S.B.b (S.wit d.1 d.2) s ≠ S.B.b (S.wit d.1 (d.2+1)) t) :
    Fault (S.start d) ∨ P.Shares (S.wit d.1 d.2) (S.wit d.1 (d.2+1)) s t := by
  have h₁ := (S.wit_color ..).trans hs.symm
  have h₂ := (S.wit_color ..).trans ht.symm
  by_cases hc : P.Center (S.wit d.1 d.2)
  · have e := S.B.spoke_rule hc (S.dart_edge d) he h₁ h₂ hn
    exact .inr (.inl ⟨hc,e.symm⟩)
  by_cases hc' : P.Center (S.wit d.1 (d.2+1))
  · have e := S.B.spoke_rule hc' (P.edge_symm (S.dart_edge d)) (P.edge_symm he) h₂ h₁ hn.symm
    exact .inr (.inr ⟨hc',e.symm⟩)
  rw [(S.carries_wit ..).center_iff] at hc hc'
  rw [S.rowTail d, S.rowHead d] at hn
  exact .inl ⟨hc,hc',s,t,he,hs,ht,hn⟩

/-- Through immunity. -/
theorem immunity (hd : S.Through d) (he : P.Edge s t)
    (hs : P.color s = S.label (S.src d)) (ht : P.color t = S.label (S.tgt d))
    (hn : S.B.b (S.wit d.1 d.2) s ≠ S.B.b (S.wit d.1 (d.2+1)) t) :
    P.Shares (S.wit d.1 d.2) (S.wit d.1 (d.2+1)) s t :=
  (S.fault_or_shares he hs ht hn).resolve_left fun h => h.pure hd

/-! ### Clusters -/

/-- Cluster tag: system and patch class, with singleton classes elsewhere. -/
def cluster (j : S.J) : S.Sys × Set S.J :=
  (S.sys j, {k | j = k ∨ ∃ u ∈ S.patches, S.site j.1 ∈ u ∧ S.site k.1 ∈ u})

theorem cluster_sys (h : S.cluster j = S.cluster k) : S.sys j = S.sys k :=
  congrArg Prod.fst h

theorem cluster_cases (h : S.cluster j = S.cluster k) :
    j = k ∨ ∃ u ∈ S.patches, S.site j.1 ∈ u ∧ S.site k.1 ∈ u := by
  change k ∈ (S.cluster j).2
  rw [h]
  exact .inl rfl

theorem cluster_patch (hu : u ∈ S.patches) (hj : S.site j.1 ∈ u) :
    (S.cluster j).2 = {k | S.site k.1 ∈ u} := by
  ext k
  constructor
  · rintro (rfl|⟨_,hv,hj',hk⟩)
    · exact hj
    · rw [← S.patch_unique hv hu hj' hj]
      exact hk
  · exact fun hk => .inr ⟨_,hu,hj,hk⟩

theorem cluster_dist (h : S.cluster j = S.cluster k) :
    dist (C.proj (S.site j.1)) (C.proj (S.site k.1)) < δ := by
  rcases S.cluster_cases h with rfl|⟨_,hu,hj,hk⟩
  · rw [dist_self]; exact S.posδ
  exact S.patch_diam hu hj hk

theorem profile_cluster {i r} (h : S.cluster j = S.cluster k)
    (he : S.label (S.region j i) = S.label (S.region k r)) (hs : P.Firm s) :
    S.B.b (S.wit j i) s = S.B.b (S.wit k r) s := by
  rcases S.cluster_cases h with rfl|⟨_,hu,hj,hk⟩
  · rw [S.color_inj _ he]
  rw [← S.wit_color, ← S.wit_color] at he
  exact S.patch_firm hu hj hk (S.wit_mem ..) (S.wit_mem ..) he hs

theorem mismatch (hp : P.Tame) (he : P.Edge s t)
    (hs : P.color s = S.label (S.src d)) (ht : P.color t = S.label (S.tgt d))
    (hn : S.B.b (S.wit d.1 d.2) s ≠ S.B.b (S.wit d.1 (d.2+1)) t) :
    S.cluster d.1 = S.cluster (S.back d).1 := by
  rcases S.fault_or_shares he hs ht hn with h|(⟨hc,_⟩|⟨hc,_⟩)
  · obtain ⟨_,hu,hj,hk⟩ := h.confinement
    exact Prod.ext (S.sys_back _ h.pure).symm
      ((S.cluster_patch hu hj).trans (S.cluster_patch hu hk).symm)
  · exact (P.tame_noCenter hp _ hc).elim
  · exact (P.tame_noCenter hp _ hc).elim

end OAI.Geometry.PlaneColoring.Tiles.Snapshot
