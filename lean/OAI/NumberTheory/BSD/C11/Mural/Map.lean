module
public import OAI.NumberTheory.BSD.C11.Mural.Pi
public import OAI.NumberTheory.BSD.C11.Mural.Prod
public import OAI.NumberTheory.BSD.Cat.LinkCoherence

/-! # Exact transport of framed gradings -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Finite ι] [Finite κ]
variable {C : Stage} {X Y X' Y' : C.Obj}

namespace Mural

theorem eq_of_tracks {m n : Mural ι X Y} (h : m.Tracks n id X.id Y.id) : m = n :=
  Matches.eq (.of_tracks h)

open ShaFiniteness.Stage.AddFun (Link)

variable {D E : Stage} {F : AddFun C D} [F.LExact] [F.RExact]
variable {x y x' y' : D.Obj} (m : Mural ι X Y) (l : F.Link X x) (r : F.Link Y y)

def linkBLH : BoundedLatticeHom X.Cut x.Cut where
  toFun := l.cut
  map_bot' := l.cut_bot
  map_top' := l.cut_top
  map_inf' := l.cut_inf
  map_sup' := l.cut_sup

@[simp] theorem linkBLH_apply (U) : linkBLH l U = l.cut U := rfl

theorem plan_map :
    Plan (m.net.map (linkBLH l))
      (fun i => (F.root _).map l (m.net.hi i).incl)
      (fun i => (F.root _).map r (m.paint i))
      (fun i => r.map r (m.pin i)) where
  dom i := by simp [← Link.cut_range]
  ker i := by
    rw [Net.map_lo, linkBLH_apply, ← Link.cut_ker, ← Link.cut_comap, m.plan.ker]
  diag := m.diag.map r.mapEnd
  range i := by rw [← Link.cut_range, ← Link.cut_range, range_paint, range_pin]

/-- Transport along an exact functor with chosen input/output links. -/
def map : Mural ι x y := (m.plan_map l r).build

@[simp] theorem net_map : (m.map l r).net = m.net.map (linkBLH l) := rfl

theorem presents_map (i) :
    (m.map l r).Presents i ((F.root _).map l (m.net.hi i).incl)
      ((F.root _).map r (m.paint i)) :=
  (m.plan_map l r).presents i

@[simp] theorem pin_map (i) : (m.map l r).pin i = r.map r (m.pin i) :=
  congrFun (m.plan_map l r).pin_build i

@[simp] theorem piece_map (i) : (m.map l r).piece i = r.cut (m.piece i) := by
  rw [← range_pin, pin_map, ← Link.cut_range, range_pin]

@[simp] theorem apply_map (i U) : (m.map l r).apply i (l.cut U) = r.cut (m.apply i U) := by
  rw [(m.presents_map l r i).apply_eq, ← Link.cut_comap, ← Link.cut_map]; rfl

@[simp] theorem back_map (i V) : (m.map l r).back i (r.cut V) = l.cut (m.back i V) := by
  rw [(m.presents_map l r i).back_eq, ← Link.cut_comap, ← Link.cut_map]; rfl

theorem Split.cut {m : Mural ι X Y} {V} (h : m.Split V) :
    (m.map l r).Split (r.cut V) := by
  intro i; rw [pin_map, ← Link.cut_map]
  exact r.cut_mono (h i)

@[simp] theorem split_map_iff [F.Faithful] (V) :
    (m.map l r).Split (r.cut V) ↔ m.Split V := by
  simp only [Split, pin_map, ← Link.cut_map, Link.cut_le_cut]

@[simp] theorem linear_map [C.Full] [D.Full] (U) :
    (m.map l r).linear (l.cut U) = r.cut (m.linear U) := by
  refine ((m.map l r).split_linear _).ext ((m.split_linear _).cut l r) ?_
  intro i
  simp [back_linear]

theorem pack_map [C.Full] [D.Full] {U : m.net.Gr} {u : (m.map l r).net.Gr}
    (h : ∀ i, (u i).val = l.cut (U i)) :
    (m.map l r).pack u = r.cut (m.pack U) := by
  refine ((m.map l r).split_pack _).ext ((m.split_pack _).cut l r) ?_
  intro i; simp [h]

section
variable {m} {S : C.Obj} {s : D.Obj} {a : S ⟶ₒ X} {b : S ⟶ₒ Y} {i : ι}

theorem Marks.map (k : F.Link S s) (h : m.Marks i a b) :
    (m.map l r).Marks i (k.map l a) (k.map r b) := by
  have ht := (m.presents_map l r i).marks.comp (k.map (F.root _) h.lift)
  rwa [← Link.map_comp, ← Link.map_comp, h.incl_lift, h.paint_lift] at ht

theorem Presents.map (k : F.Link S s) (h : m.Presents i a b) :
    (m.map l r).Presents i (k.map l a) (k.map r b) :=
  ⟨h.marks.map l r k, by rw [← Link.cut_range, h.dom]; rfl⟩

theorem Presents.map_rel {l : F.Link X x} {r : F.Link Y y} {k : F.Link S s}
    {a' b'} (h : m.Presents i a b)
    (ha : k.relHom l a a') (hb : k.relHom r b b') :
    (m.map l r).Presents i a' b' :=
  ha.eq ▸ hb.eq ▸ h.map l r k

end

section

variable {m} {n : Mural κ X' Y'} (l' : F.Link X' x') (r' : F.Link Y' y')

theorem Tracks.map {e f g} (h : m.Tracks n e f g) :
    (m.map l r).Tracks (n.map l' r') e (l.map l' f) (r.map r' g) := by
  intro i _ _ t
  refine (m.presents_map l r i).tracks_cell ?_ t
  rw [← Link.map_comp, ← Link.map_comp]
  exact (h.marks (m.presents i).marks).map l' r' _

theorem Matches.map {e f g} (h : m.Matches n e f g) :
    (m.map l r).Matches (n.map l' r') e (l.mapIso l' f) (r.mapIso r' g) :=
  .of_tracks (h.tracks.map l r l' r')

variable {l r l' r'}

theorem Tracks.map_rel {e f g f' g'} (h : m.Tracks n e f g)
    (hf : l.relHom l' f f') (hg : r.relHom r' g g') :
    (m.map l r).Tracks (n.map l' r') e f' g' :=
  hf.eq ▸ hg.eq ▸ h.map l r l' r'

theorem Matches.map_rel {e f g f' g'} (h : m.Matches n e f g)
    (hf : l.relIso l' f f') (hg : r.relIso r' g g') :
    (m.map l r).Matches (n.map l' r') e f' g' :=
  hf.eq ▸ hg.eq ▸ h.map l r l' r'

end

theorem matches_map (l' : F.Link X x') (r' : F.Link Y y') :
    (m.map l r).Matches (m.map l' r') (.refl _) (l.change l') (r.change r') :=
  (Matches.refl m).map_rel (l.rel_change l') (r.rel_change r')

theorem linearize_map (e : ι ≃ κ) (he : Monotone e) :
    (m.map l r).linearize e he = (m.linearize e he).map l r :=
  (m.map l r).linearize_eq _ _
    ((m.tracks_linearize e he).map_rel l.rel_id r.rel_id)

/-- Extensionality by common presentations. -/
theorem eq_of_presents {m n : Mural ι X Y}
    (h : ∀ i, ∃ (S : C.Obj) (a : S ⟶ₒ X) (b : S ⟶ₒ Y),
      m.Presents i a b ∧ n.Presents i a b) :
    m = n := by
  refine ext fun i x y => ?_
  obtain ⟨_,_,_,hm,hn⟩ := h i
  rw [hm.ink_iff, hn.ink_iff]

@[simp] theorem map_id : m.map (Link.id X) (Link.id Y) = m := by
  refine eq_of_presents fun i => ⟨_,_,_,?_,m.presents i⟩
  simpa using (m.presents i).map (Link.id X) (Link.id Y) (Link.id _)

theorem map_comp {G : AddFun D E} [G.LExact] [G.RExact] {u v : E.Obj}
    (k : G.Link x u) (s : G.Link y v) :
    (m.map l r).map k s = m.map (k.comp l) (s.comp r) := by
  refine eq_of_presents fun i =>
    ⟨_,_,_,(m.presents_map l r i).map k s (G.root _), ?_⟩
  rw [← Link.comp_map, ← Link.comp_map]
  exact (m.presents i).map _ _ _

theorem map_pull {G : AddFun C D} [G.LExact] [G.RExact] (e : G.NatIso F) :
    m.map (l.pull e) (r.pull e) = m.map l r := by
  refine eq_of_presents fun i => ⟨_,_,_,?_,m.presents_map l r i⟩
  simpa using (m.presents i).map (l.pull e) (r.pull e) ((F.root _).pull e)

theorem map_prod (n : Mural ι X' Y') (l' : F.Link X' x') (r' : F.Link Y' y') :
    (m.prod n).map (l.prod l') (r.prod r') = (m.map l r).prod (n.map l' r') :=
  eq_of_tracks (((m.tracks_fst n).map_rel (l.rel_fst l') (r.rel_fst r')).prod
    ((m.tracks_snd n).map_rel (l.rel_snd l') (r.rel_snd r')))

theorem map_pi {J : Type} [Finite J] {A B : J → C.Obj} {a b : J → D.Obj}
    (n : ∀ j, Mural ι (A j) (B j)) (l : ∀ j, F.Link (A j) (a j)) (r : ∀ j, F.Link (B j) (b j)) :
    (pi n).map (Link.pi l) (Link.pi r) = pi (fun j => (n j).map (l j) (r j)) :=
  eq_of_tracks (tracks_pi fun j =>
    (tracks_eval n j).map_rel (Link.rel_eval l j) (Link.rel_eval r j))

theorem map_cp (J : Type) [Finite J] :
    (m.cp J).map (Link.pi fun _ => l) (Link.pi fun _ => r) = (m.map l r).cp J :=
  map_pi ..

/-- Change along isomorphisms of input and output. -/
def change (f : X ≅ₒ X') (g : Y ≅ₒ Y') : Mural ι X' Y' :=
  m.map ((Link.id X).relink f) ((Link.id Y).relink g)

theorem matches_change (f : X ≅ₒ X') (g : Y ≅ₒ Y') :
    m.Matches (m.change f g) (.refl _) f g := by
  simpa only [map_id, Link.change_relink, change] using
    m.matches_map (Link.id X) (Link.id Y) ((Link.id X).relink f) ((Link.id Y).relink g)

theorem Matches.eq_change {m : Mural ι X Y} {n : Mural ι X' Y'} {f g}
    (h : m.Matches n (.refl _) f g) : n = m.change f g :=
  h.target_unique (m.matches_change _ _)

@[simp] theorem change_refl : m.change (.refl X) (.refl Y) = m :=
  (Matches.refl m).eq_change.symm

theorem rel_hi (i) : l.relCut (m.net.hi i) ((m.map l r).net.hi i) := rfl
theorem rel_lo (i) : l.relCut (m.net.lo i) ((m.map l r).net.lo i) := rfl

theorem rel_paint (i) :
    (l.sub (m.rel_hi l r i)).relHom r (m.paint i) ((m.map l r).paint i) := by
  have t := (m.presents i).map l r (l.sub (m.rel_hi l r i))
  rw [(l.rel_incl (m.rel_hi l r i)).eq] at t
  exact Hom.ext fun u => (t.marks u).unique ((m.map l r).ink_paint i u)

theorem rel_slot (i) :
    (l.interval (m.rel_lo l r i) (m.rel_hi l r i)).relHom r
      (m.slot i) ((m.map l r).slot i) :=
  (Link.rel_cls (m.rel_lo l r i) (m.rel_hi l r i)).cancel_right
    (Cut.cls_surjective _ _) (m.rel_paint l r i)

theorem rel_read (i) :
    r.relHom (l.interval (m.rel_lo l r i) (m.rel_hi l r i))
      (m.read i) ((m.map l r).read i) :=
  (m.rel_slot l r i).cancel_left ((m.map l r).slot_injective i)
    (m.pin_map l r i).symm

end Mural
end OAI.NumberTheory.BSD
