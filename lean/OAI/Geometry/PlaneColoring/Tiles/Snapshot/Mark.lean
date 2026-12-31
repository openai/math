module

public import OAI.Geometry.PlaneColoring.Tiles.Snapshot.Query

/-!
# Gap marks

A mark consists of a set of grid vertices with a palette of at most
three colors, with same-color tokens comparing near across the set.

Each contact gets a mark based on the system at the start of its track;
where no such system exists we mark based on the pair of tiles instead.
For a contact with no through-band link, this is unchanged under reversal.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Tiles.Snapshot

open Function Grid Relation Set

variable {P : Post} {C : Carrier P} {δ : ℝ} (S : Snapshot C δ)

@[ext] structure Mark where
  pal : Finset Color
  support : Set V
  card : pal.card ≤ 3
  mem {v} : v ∈ support → S.label (S.tile v) ∈ pal
  near {v w} : v ∈ support → w ∈ support →
    S.label (S.tile v) = S.label (S.tile w) → S.B.b (S.tok v) (S.tok w) = true

variable {S} {p q : S.Contact} {d e : S.D}

/-! ### Diameter bound for any mark -/

namespace Mark

variable (m : S.Mark)

theorem site_bound {f g : Face} {i r}
    (hi : f.vert i ∈ m.support) (hr : g.vert r ∈ m.support)
    (h : S.label (S.tile (f.vert i)) = S.label (S.tile (g.vert r))) :
    dist (C.proj (S.site f)) (C.proj (S.site g)) ≤ 1 + δ := by
  refine S.B.pos_bound ?_ (C.position (S.rep_mem f i)) (C.position (S.rep_mem g r))
  rw [S.row, S.B.symm, S.row, S.B.symm]
  exact m.near hi hr h

theorem bound {v w v' w' : V} (h : Adj v w) (h' : Adj v' w')
    (hv : v ∈ m.support) (hw : w ∈ m.support)
    (hv' : v' ∈ m.support) (hw' : w' ∈ m.support)
    (hne : S.label (S.tile v) ≠ S.label (S.tile w))
    (hne' : S.label (S.tile v') ≠ S.label (S.tile w')) :
    dist (S.pos v) (S.pos v') ≤ 1 + 5 * δ := by
  obtain ⟨f,i,rfl,rfl⟩ := h
  obtain ⟨g,r,rfl,rfl⟩ := h'
  apply S.dist_bound (S.site_near ..) (S.site_near ..)
  rcases shared_color m.card (m.mem hv) (m.mem hw) hne (m.mem hv') (m.mem hw') hne' with
    (e|e)|(e|e)
  · exact m.site_bound hv hv' e
  · exact m.site_bound hv hw' e
  · exact m.site_bound hw hv' e
  · exact m.site_bound hw hw' e

end Mark

/-! ### System marks -/

theorem Track.tail_src (h : Track (S.start d) p) : S.tile p.tail = S.src d :=
  h.tail.symm

theorem Track.system_near (h : Track (S.start d) p) (h' : Track (S.start e) q)
    (hs : S.sys d.1 = S.sys e.1)
    (he : S.label (S.tile p.tail) = S.label (S.tile q.tail)) :
    S.B.b (S.tok p.tail) (S.tok q.tail) = true := by
  rw [h.tail_src, h'.tail_src] at he
  have ho : S.Occurs (S.sys d.1) (S.tile q.tail) := by
    rw [hs, h'.tail_src]
    exact S.occurs ..
  have ha : Safe P (S.tok q.tail) (S.label (S.tgt d)) :=
    ho.safe (S.carries_tok _) (S.label_mem ..)
  have hb : Safe P (S.wit d.1 d.2) (S.label (S.tgt e)) :=
    (S.occurs ..).safe (S.carries_wit ..) (by rw [hs]; exact S.label_mem ..)
  rw [← h.bit ha, ← S.rowTail, S.B.symm, ← h'.bit hb, ← S.rowTail, S.B.symm]
  exact S.sys_near hs he

variable (S)

/-- Support consists of tails of all oriented tracks whose starting
junction belongs to the system. -/
def systemMark (R : S.Sys) : S.Mark where
  pal := S.triple R
  support := {v | ∃ d : S.D, S.sys d.1 = R ∧ ∃ p, Track (S.start d) p ∧ v = p.tail}
  card := (S.triple_card R).le
  mem := by
    rintro _ ⟨d,rfl,_,h,rfl⟩
    rw [h.tail_src]
    exact S.label_mem ..
  near := by
    rintro _ _ ⟨d,rfl,_,h,rfl⟩ ⟨e,hs,_,h',rfl⟩
    exact h.system_near h' hs.symm

def pairMark (p : S.Contact) : S.Mark where
  pal := {S.label (S.tile p.tail), S.label (S.tile p.head)}
  support := {v | S.tile v = S.tile p.tail ∨ S.tile v = S.tile p.head}
  card := by simp [p.ne]
  mem := by
    rintro v (e|e) <;> simp [e]
  near := by
    intro v w hv hw h
    have he : S.tile v = S.tile w := by
      rcases hv with e|e <;> rcases hw with f|f <;> rw [e,f] at h ⊢
      · exact (p.ne h).elim
      · exact (p.ne h.symm).elim
    exact S.near_refl _ (S.carries_tok _) (by rw [he]; exact S.carries_tok _)

/-- Each contact gets a mark, according to its oriented track. -/
def tag (p : S.Contact) : S.Mark :=
  open Classical in
  if h : ∃ d, Track (S.start d) p then S.systemMark (S.sys h.choose.1) else S.pairMark p

variable {S}

theorem tag_system (h : Track (S.start d) p) : S.tag p = S.systemMark (S.sys d.1) := by
  have hx : ∃ d, Track (S.start d) p := ⟨_,h⟩
  rw [tag, dite_eq_left hx, S.start_unique (hx.choose_spec.trans h.symm)]

theorem tag_tail (p : S.Contact) : p.tail ∈ (S.tag p).support := by
  unfold tag
  split
  next h => exact ⟨_,rfl,_,h.choose_spec,rfl⟩
  exact .inl rfl

theorem Track.tag_eq (h : Track p q) : S.tag p = S.tag q := by
  by_cases hp : ∃ d, Track (S.start d) p
  · obtain ⟨_,hd⟩ := hp
    rw [tag_system hd, tag_system (hd.trans h)]
  have hq : ¬∃ d, Track (S.start d) q := by
    rintro ⟨_,hd⟩; exact hp ⟨_, hd.trans h.symm⟩
  rw [tag, dite_eq_right hp, tag, dite_eq_right hq]
  exact Mark.ext (by simp only [pairMark,h.tail,h.head])
    (by simp only [pairMark,h.tail,h.head])

theorem Track.rev_start (h : Track (S.start d) p) :
    Track (S.start (S.back d)) p.rev :=
  ((S.track_back d).symm.trans h).rev

theorem tag_rev (hp : ¬ S.Link (S.tile p.tail) (S.tile p.head)) :
    S.tag p.rev = S.tag p := by
  by_cases h : ∃ d, Track (S.start d) p
  · obtain ⟨d,hd⟩ := h
    rw [← hd.tail, ← hd.head] at hp
    have hn : ¬ S.Through d := fun ht => hp ht.link
    rw [tag_system hd.rev_start, tag_system hd, S.sys_back d hn]
  have h' : ¬∃ d, Track (S.start d) p.rev := by
    rintro ⟨_,hd⟩; exact h ⟨_,hd.rev_start⟩
  rw [tag, dite_eq_right h', tag, dite_eq_right h]
  apply Mark.ext
  · exact Finset.pair_comm ..
  · ext; exact or_comm

/-! ### Gap marks -/

variable (S)

def blank : S.Mark where
  pal := ∅
  support := ∅
  card := by simp
  mem := by simp
  near := by simp

def Gap (v w : V) : Prop :=
  Adj v w ∧ S.tile v ≠ S.tile w ∧ ¬ S.Link (S.tile v) (S.tile w)

variable {S} {v w v' w' : V}

theorem Gap.symm (h : S.Gap v w) : S.Gap w v :=
  ⟨h.1.symm,h.2.1.symm,fun h' => h.2.2 h'.symm⟩

theorem Gap.ne (h : S.Gap v w) : S.label (S.tile v) ≠ S.label (S.tile w) :=
  fun e => h.2.1 (S.tile_eq h.1 e)

def Gap.contact (h : S.Gap v w) : S.Contact :=
  ⟨_,_,h.1,h.ne⟩

variable (S)

def mark (v w : V) : S.Mark :=
  open Classical in if h : S.Gap v w then S.tag h.contact else S.blank

theorem mark_gap (h : S.Gap v w) : S.mark v w = S.tag h.contact := dite_eq_left h

theorem mark_symm (v w) : S.mark v w = S.mark w v := by
  by_cases h : S.Gap v w
  · rw [S.mark_gap h, S.mark_gap h.symm]
    exact (tag_rev (p := h.contact) h.2.2).symm
  have h' : ¬ S.Gap w v := fun g => h g.symm
  rw [mark, dite_eq_right h, mark, dite_eq_right h']

theorem mark_support (h : S.Gap v w) :
    v ∈ (S.mark v w).support ∧ w ∈ (S.mark v w).support := by
  constructor
  · rw [S.mark_gap h]
    exact tag_tail _
  · rw [mark_symm, S.mark_gap h.symm]
    exact tag_tail _

theorem mark_label (h : S.Gap v w) : S.label (S.tile v) ∈ (S.mark v w).pal :=
  (S.mark v w).mem (S.mark_support h).1

theorem mark_dist (h : S.Gap v w) (h' : S.Gap v' w') (e : S.mark v w = S.mark v' w') :
    dist (S.pos v) (S.pos v') ≤ 1 + 5 * δ := by
  have ⟨hv,hw⟩ := S.mark_support h
  rw [e] at hv hw
  have ⟨hv',hw'⟩ := S.mark_support h'
  exact (S.mark v' w').bound h.1 h'.1 hv hw hv' hw' h.ne h'.ne

theorem mark_triangle (f : Face) (i j)
    (hi : S.Gap (f.vert i) (f.vert (i+1))) (hj : S.Gap (f.vert j) (f.vert (j+1))) :
    S.mark (f.vert i) (f.vert (i+1)) = S.mark (f.vert j) (f.vert (j+1)) := by
  rcases eq_or_ne i j with rfl|hne
  · rfl
  by_cases h : S.Tri f
  · rw [S.mark_gap hi, S.mark_gap hj]
    let k : S.J := ⟨f,h⟩
    have hm (i) : S.tag (S.start (k,i)) = S.systemMark (S.sys k) :=
      tag_system (d := (k,i)) Track.refl
    exact (hm i).trans (hm j).symm
  rw [S.mark_symm, S.mark_gap hi.symm, S.mark_gap hj]
  have e : Step hi.symm.contact hj.contact :=
    ⟨f, i, j, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, hne, h⟩
  exact e.track.tag_eq

end OAI.Geometry.PlaneColoring.Tiles.Snapshot
