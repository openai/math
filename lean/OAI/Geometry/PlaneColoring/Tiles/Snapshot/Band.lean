module

public import OAI.Geometry.PlaneColoring.Tiles.Snapshot.Junction

/-!
# Band tracks

We work with contacts (ordered grid edges of different labels). Taking
a step along the interface, across a bichromatic face, is a partial
bijection. Contacts originating at tricolor triangles are precisely
the sources of the step relation. Each component/track is finite by
the bounds on tiles, so each source has a matching sink. This gives
the back-pairing of band darts.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Tiles.Snapshot

open Function Grid Relation Set

variable {P : Post} {C : Carrier P} {δ : ℝ} (S : Snapshot C δ)

/-- Ordered contact between two tiles. -/
@[ext] structure Contact where
  tail : V
  head : V
  adj : Adj tail head
  ne : S.label (S.tile tail) ≠ S.label (S.tile head)

variable {S}

def Contact.rev (p : S.Contact) : S.Contact := ⟨_,_,p.adj.symm,p.ne.symm⟩

def Contact.On (p : S.Contact) (f : Face) (i : Fin 3) : Prop :=
  f.vert i = p.tail ∧ f.vert (i+1) = p.head

/-- A directed step. -/
def Step (p q : S.Contact) : Prop :=
  ∃ f i j, p.rev.On f i ∧ q.On f j ∧ i ≠ j ∧ ¬ S.Tri f

/-- Contacts on the same track/oriented interface. -/
def Track : S.Contact → S.Contact → Prop :=
  ReflTransGen (fun p q => Step p q ∨ Step q p)

variable {p q r : S.Contact} {f g : Face} {i j : Fin 3}

namespace Contact

@[simp] theorem rev_rev (p : S.Contact) : p.rev.rev = p := rfl

@[simp] theorem tail_rev (p : S.Contact) : p.rev.tail = p.head := rfl
@[simp] theorem head_rev (p : S.Contact) : p.rev.head = p.tail := rfl

theorem exists_on (p : S.Contact) : ∃ f i, p.On f i := p.adj

theorem On.unique (h : p.On f i) (h' : p.On g j) : f = g ∧ i = j :=
  Face.side_unique (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

theorem On.eq (h : p.On f i) (h' : q.On f i) : p = q :=
  Contact.ext (h.1.symm.trans h'.1) (h.2.symm.trans h'.2)

theorem On.ne (h : p.On f i) :
    S.label (S.tile (f.vert i)) ≠ S.label (S.tile (f.vert (i+1))) := by
  rw [h.1,h.2]
  exact p.ne

private theorem neighboring (h : i ≠ j) : i = j+1 ∨ j = i+1 :=
  (by decide : ∀ i j : Fin 3, i ≠ j → i = j+1 ∨ j = i+1) i j h

theorem On.eq_of_tile (h : p.On f i) (h' : q.On f j)
    (ht : S.tile p.tail = S.tile q.tail) (hh : S.tile p.head = S.tile q.head) :
    p = q := by
  by_cases e : i = j
  · subst j; exact h.eq h'
  apply False.elim
  rcases neighboring e with rfl|rfl
  · exact p.ne (congrArg _ (by rw [hh, ← h.1, h'.2]))
  · exact p.ne (congrArg _ (by rw [ht, ← h'.1, h.2]))

private theorem labels_flip {a : Fin 3 → Color} (h : ¬ Injective a)
    (hne : i ≠ j) (hi : a i ≠ a (i+1)) (hj : a j ≠ a (j+1)) :
    a (i+1) = a j := by
  rcases neighboring hne with rfl|rfl
  · by_contra ne
    apply h
    have e : j+1+1 = j+2 := by rw [add_assoc]; rfl
    rw [e] at hi ne
    intro x y
    have := index_cases j x
    have hy := index_cases j y
    grind
  rfl

theorem On.tile (hp : p.On f i) (hq : q.On f j) (hne : i ≠ j) (h : ¬S.Tri f) :
    S.tile p.head = S.tile q.tail := by
  rw [← hp.2, ← hq.1]
  exact S.tile_face (labels_flip h hne hp.ne hq.ne)

private theorem other_side {a : Fin 3 → Color} (hi : a i ≠ a (i+1)) :
    ∃ j ≠ i, a j ≠ a (j+1) := by
  by_contra! he
  apply hi.symm
  calc
    a (i+1) = a (i+2) := by rw [he _ (next_ne i).symm, add_assoc]; rfl
    _ = a i := by rw [he _ (prev_ne i).symm, add_assoc, show (2+1 : Fin 3) = 0 from rfl, add_zero]

theorem On.source (hp : p.On f i) : (∀ q, ¬ Step q p) ↔ S.Tri f := by
  constructor
  · intro h
    by_contra nt
    obtain ⟨j,hj,ne⟩ := other_side (a := fun j => S.label (S.tile (f.vert j))) hp.ne
    exact h ⟨_,_,(f.adj j).symm,ne.symm⟩ ⟨_,j,i,⟨rfl,rfl⟩,hp,hj,nt⟩
  · rintro ht q ⟨_,_,_,_,hp',_,nt⟩
    exact nt ((hp.unique hp').1 ▸ ht)

end Contact

theorem Step.rev (h : Step p q) : Step q.rev p.rev := by
  obtain ⟨f,i,j,hp,hq,hne,hn⟩ := h
  exact ⟨_,_,_,hq,hp,hne.symm,hn⟩

theorem Step.tail (h : Step p q) : S.tile p.tail = S.tile q.tail := by
  obtain ⟨f,i,j,hp,hq,hne,hn⟩ := h
  exact hp.tile hq hne hn

theorem Step.head (h : Step p q) : S.tile p.head = S.tile q.head :=
  h.rev.tail.symm

theorem Step.eq (h : Step p r) (h' : Step q r) : p = q := by
  obtain ⟨_,_,_,hp,hr,_⟩ := id h
  obtain ⟨_,_,_,hq,hr',_⟩ := id h'
  obtain ⟨rfl,_⟩ := hr.unique hr'
  have e := hp.eq_of_tile hq (h.head.trans h'.head.symm) (h.tail.trans h'.tail.symm)
  exact congrArg Contact.rev e

theorem Step.track (h : Step p q) : Track p q :=
  ReflTransGen.single (.inl h)

namespace Track

theorem refl : Track p p := ReflTransGen.refl

theorem trans (h : Track p q) (h' : Track q r) : Track p r :=
  ReflTransGen.trans h h'

theorem symm (h : Track p q) : Track q p := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ReflTransGen.trans (.single e.symm) ih

theorem rev (h : Track p q) : Track p.rev q.rev := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ReflTransGen.tail ih (e.symm.imp Step.rev Step.rev)

theorem tail (h : Track p q) : S.tile p.tail = S.tile q.tail := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (e.elim Step.tail fun h => h.tail.symm)

theorem head (h : Track p q) : S.tile p.head = S.tile q.head := h.rev.tail

theorem finite (p : S.Contact) : {q | Track p q}.Finite := by
  have hi : Injective (fun q : S.Contact => (q.tail, q.head)) :=
    fun _ _ e => Contact.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  refine (((S.finite_fiber (S.tile p.tail)).prod
    (S.finite_fiber (S.tile p.head))).preimage hi.injOn).subset ?_
  intro q (h : Track p q)
  exact ⟨h.tail.symm,h.head.symm⟩

theorem directed (h : Track p q) (hp : ∀ x, ¬Step x p) : ReflTransGen Step p q := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    rcases e with e|e
    · exact ih.tail e
    cases ih with
    | refl => exact (hp _ e).elim
    | tail h e' => exact (e'.eq e) ▸ h

theorem exists_sink (hp : ∀ x, ¬Step x p) : ∃ q, Track p q ∧ ∀ x, ¬Step q x := by
  by_contra! hn
  let K := {q | Track p q}
  have : Finite K := finite p
  have total (q : K) : ∃ r : K, Step q.val r.val := by
    have hq : Track p q.val := q.2
    obtain ⟨r,h⟩ := hn q.val hq
    exact ⟨⟨r, hq.trans h.track⟩, h⟩
  choose f hf using total
  have hi : Injective f := by
    intro q q' e
    exact Subtype.ext ((hf q).eq (by rw [e]; exact hf q'))
  obtain ⟨q,h⟩ := Finite.surjective_of_injective hi ⟨p,refl⟩
  exact hp q.val (by simpa only [h] using hf q)

end Track

variable (S)

/-- First contact of a band. -/
def start (d : S.D) : S.Contact :=
  ⟨_,_,d.1.1.adj d.2,S.dart_ne d⟩

theorem start_on (d : S.D) : (S.start d).On d.1.1 d.2 := ⟨rfl,rfl⟩

theorem start_source (d) : ∀ p, ¬Step p (S.start d) :=
  (S.start_on d).source.mpr d.1.2

theorem source_start {p : S.Contact} (hp : ∀ q, ¬Step q p) : ∃ d, S.start d = p := by
  obtain ⟨f,i,h⟩ := p.exists_on
  exact ⟨(⟨f,h.source.mp hp⟩, i), (S.start_on _).eq h⟩

theorem start_inj : Injective S.start := by
  intro d e h
  have hd := S.start_on d
  rw [h] at hd
  obtain ⟨h,h'⟩ := hd.unique (S.start_on e)
  exact Prod.ext (Subtype.ext h) h'

theorem start_unique {d e} (h : Track (S.start d) (S.start e)) : d = e := by
  apply S.start_inj
  rcases (h.directed (S.start_source d)).cases_tail with he|⟨_,_,he⟩
  · exact he.symm
  exact (S.start_source e _ he).elim

theorem exists_back (d) : ∃ e, Track (S.start d) (S.start e).rev := by
  obtain ⟨p,h,hp⟩ := Track.exists_sink (S.start_source d)
  obtain ⟨e,he⟩ := S.source_start (p := p.rev) (fun q h => hp _ h.rev)
  exact ⟨e, by rw [he]; exact h⟩

/-- Back-pairing of band darts. -/
def back (d) := (S.exists_back d).choose

theorem track_back (d) : Track (S.start d) (S.start (S.back d)).rev :=
  (S.exists_back d).choose_spec

theorem back_back (d) : S.back (S.back d) = d :=
  (S.start_unique ((S.track_back d).trans (S.track_back (S.back d)).rev)).symm

theorem src_back (d) : S.src (S.back d) = S.tgt d :=
  (S.track_back d).head.symm

theorem tgt_back (d) : S.tgt (S.back d) = S.src d :=
  (S.track_back d).tail.symm

theorem back_ne (d) : (S.back d).1 ≠ d.1 := by
  intro e
  have hs := S.src_back d
  have ht := S.tgt_back d
  unfold src tgt at hs ht
  rw [e] at hs ht
  rw [S.corner_inj _ hs, add_assoc] at ht
  exact prev_ne _ (S.corner_inj _ ht.symm)

end OAI.Geometry.PlaneColoring.Tiles.Snapshot
