module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air.Gale

/-!

# Operating within the halo

Work relative to a pool within the halo of an ambient footprint.
Then all prototype identifications are supported within that halo.
Transfer the calculus of diagonal arrows to the packets.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air
open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {D E G : Backdrop C} {p q r : Packet}
variable {P : Pool C} {s : Set ℝ}

structure Dock (P : Pool C) (s : Set ℝ) (D : Backdrop C) (p : Packet) : Prop where
  fit : D.foot p.face ⊆ s
  zone : FreshZone P s
  active : P.active ⊆ C.halo s

namespace Dock

lemma one (D : Backdrop C) (hp : Here C p.face) :
    Dock (D.reference p) (D.foot p.face) D p :=
  ⟨le_rfl,D.fresh hp (D.reference_free p),D.reference_active hp⟩

lemma pair (D E : Backdrop C) (hp : Here C p.face) (hq : Here C q.face) :
    ∃ P : Pool C,
      Dock P (D.foot p.face ∪ E.foot q.face) D p ∧
      Dock P (D.foot p.face ∪ E.foot q.face) E q := by
  obtain ⟨P,u,v,w⟩ := fresh_pair (D := D) (E := E) hp hq
  have z : FreshZone P (D.foot p.face ∪ E.foot q.face) :=
    ⟨Set.union_subset (D.foot_axes hp) (E.foot_axes hq),
      Set.disjoint_union_right.mpr ⟨u,v⟩⟩
  exact ⟨P,⟨Set.subset_union_left,z,w⟩,Set.subset_union_right,z,w⟩

variable (d : Dock P s D p) (e : Dock P s E q) (g : Dock P s G r) {Y Z W : Primary}
include d

lemma smaller (l : q.face ⊆ p.face) : Dock P s D q :=
  ⟨(D.foot_mono l).trans d.fit,d.zone,d.active⟩

lemma here : Here C p.face :=
  (D.face_foot _).trans (d.fit.trans d.zone.axes)

lemma alive : (D.stalk p).Alive s :=
  (D.alive d.here).mono d.fit

lemma free : Free P (D.foot p.face) :=
  d.zone.free.mono_right d.fit

lemma sub : C.halo (D.foot p.face) ∪ P.active ⊆ C.halo s :=
  Set.union_subset (C.halo_mono d.fit) d.active

lemma union_sub : s ∪ P.active ⊆ C.halo s :=
  Set.union_subset (C.subset_halo s) d.active

abbrev rope (Y : Primary) := D.tether Y d.here d.free

abbrev move (f : (D.stalk p).prototype P Y ⟶ (E.stalk q).prototype P Z) :=
  via (d.rope Y) (e.rope Z) f

lemma move_over {f : (D.stalk p).prototype P Y ⟶ (E.stalk q).prototype P Z}
    (hf : f.over (C.inBlockQ (s ∪ P.active))) :
    (d.move e f).over (C.inBlockQ (C.halo s)) :=
  (Stem.widen d.sub (D.tether_over Y d.here d.free).1).comp
    ((Stem.widen d.union_sub hf).comp (Stem.widen e.sub (E.tether_over Z e.here e.free).2))

lemma move_id (Y : Primary) :
    d.move d (𝟙 ((D.stalk p).prototype P Y)) = 𝟙 _ := by simp [move,via]

lemma move_zero (Y Z : Primary) :
    d.move e (0 : (D.stalk p).prototype P Y ⟶ (E.stalk q).prototype P Z) = 0 := by
  simp [move,via]

lemma move_add (f h : (D.stalk p).prototype P Y ⟶ (E.stalk q).prototype P Z) :
    d.move e (f+h) = d.move e f + d.move e h := by simp [move,via]

lemma move_move (f : (D.stalk p).prototype P Y ⟶ (E.stalk q).prototype P Z)
    (h : (E.stalk q).prototype P Z ⟶ (G.stalk r).prototype P W) :
    d.move e f ≫ e.move g h = d.move g (f ≫ h) := by simp [move,via]

lemma send_eq (f : Y ⟶ Z) : D.send f p = d.move d ((D.stalk p).hand P f) := by
  rw [← cancel_mono (d.rope Z).hom,D.send_tether,move,via_hom]

/-- Apply a diagonal operator. -/
def castLink (Y : Primary) (f : (D.stalk p).Links (E.stalk q)) :=
  d.move e ((D.stalk p).link _ P Y f)

variable (Y)

lemma fly_eq (b : D ≤ E) (h : Contact Y.height p q) :
    fly b Y h = d.castLink e Y (breeze D p E q) := by
  rw [← cancel_mono (e.rope Y).hom,
    fly_tether b Y h d.here e.here d.free e.free (breeze D p E q) (by intros; rfl),
    castLink,move,via_hom]

lemma id : d.castLink d Y (fun _ => 𝟙 _) = 𝟙 _ := by
  rw [castLink,d.zone.link_id d.alive,d.move_id]

lemma zero : d.castLink e Y (fun _ => 0) = 0 := by
  rw [castLink,Stem.link_zero,d.move_zero]

lemma add (f h) :
    d.castLink e Y (fun j => f j + h j) = d.castLink e Y f + d.castLink e Y h := by
  rw [castLink,Stem.link_add,d.move_add]
  rfl

lemma same (f h) (k : ∀ j, 0 < j → j ≤ Y.height → f j = h j) :
    d.castLink e Y f = d.castLink e Y h := by
  rw [castLink,castLink, Stem.link_congr _ _ _ _ f h k]

lemma over {f} (hf : ∀ j, 0 < j → j ≤ Y.height → (f j).over (C.inBlockQ s)) :
    (d.castLink e Y f).over (C.inBlockQ (C.halo s)) :=
  d.move_over e (d.alive.link_over e.alive P Y _ hf)

lemma pair_cast {f} (hf : ∀ j, 0 < j → j ≤ Y.height → (f j).over (C.inBlockQ s)) (t) :
    d.castLink e Y f ≫ e.castLink g Y t =
    d.castLink g Y (fun j => f j ≫ t j) := by
  rw [castLink,castLink,castLink,d.move_move,d.zone.link_link d.alive e.alive Y _ _ hf]

include e in
lemma breeze_over (b : D ≤ E) (h : Contact Y.height p q) :
    ∀ j, 0 < j → j ≤ Y.height → (breeze D p E q j).over (C.inBlockQ s) :=
  fun _ _ le => Stem.widen (Set.union_subset d.fit e.fit)
    (plumb_over b (h.weaken le).spanway e.here)

end Dock

lemma fly_over (b : D ≤ E) (Y : Primary) (h : Contact Y.height p q) :
    (fly b Y h).over (C.inBlockQ (C.halo (D.foot p.face ∪ E.foot q.face))) := by
  by_cases hq : Here C q.face
  · obtain ⟨_,d,e⟩ := Dock.pair D E (here_of_spanway h.spanway hq) hq
    rw [d.fly_eq e Y b h]
    exact d.over e Y (d.breeze_over e Y b h)
  · rw [(E.K_out Y q hq).eq_of_tgt (fly b Y h) 0]; exact .zero

lemma send_over (D : Backdrop C) {Y Z : Primary} (j : Y ⟶ Z) (p) :
    (D.send j p).over (C.inBlockQ (C.halo (D.foot p.face))) := by
  by_cases hp : Here C p.face
  · have d := Dock.one D hp
    rw [d.send_eq j]
    exact d.move_over d (d.alive.hand_over _ j)
  · rw [(D.K_out Z p hp).eq_of_tgt (D.send j p) 0]; exact .zero

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air
