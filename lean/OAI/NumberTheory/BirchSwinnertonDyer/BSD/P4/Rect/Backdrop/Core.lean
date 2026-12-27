module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Tentpole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Stem.ProtoUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Reset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Flint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Stream

/-!
# Augmented activation using prototypes

We also allow activation from the blank seat (empty face), using
one pool, restricting to faces disjoint from it (`Aloft`). As
for plates, use the horizontal prototype models given by
weightwise scalar jets. Then activation is just diagonal on
weights. The same is true for retraction at one axis along a long
subband, using `reset`; natural on the positive weights, so
coefficient-compatible.

The freedom in the model for blank is recorded via `Brace`. At
nominal backdrop we can fit the packed Lie quotient there.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
open _root_.CategoryTheory CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

open Seat Stem

variable {C : Context} (D : Backdrop C) (P : Pool C) (Y : Primary)
variable {a b c : Seat} {i : ℝ} {I : Slab} {Q : Pool C}
variable {Z : Primary}

/-! ## Scalar tower of a seat -/

@[instance_reducible]
def seatStem (a : Seat) : Stem C where
  z j := (D.tab a j).raw
  res {n k} _ := match a with
    | blank => 𝟙 _
    | placed A => D.dial (placed A) n D (placed A) k

lemma seatStem_res {n k} (l : k ≤ n) :
    (D.seatStem a).res l = D.dial a n D a k := by
  cases a with
  | blank => exact (D.dial_blank n k).symm
  | placed => rfl

lemma seatStem_alive (ha : Here C a.face) :
    (D.seatStem a).Alive (D.foot a.face) where
  over _ := D.tabZ_over ha _
  res_over _ l := by
    rw [seatStem_res]; exact D.dial_over_self le_rfl l ha
  id _ := by
    rw [seatStem_res]; exact D.dial_id ha _
  comp _ l m := by
    rw [seatStem_res,seatStem_res,seatStem_res]
    exact dial_dial le_rfl le_rfl l le_rfl le_rfl m ha

/-! ## Weightwise activation and retraction -/

def ascent (a b : Seat) :=
  (D.seatStem a).link (D.seatStem b) P Y (fun j ↦ D.dial a j D b j)

def descent (Q : Pool C) (i : ℝ) (I : Slab) (a b : Seat) :=
  (D.seatStem b).link (D.seatStem a) P Y (D.reset Q i I a b)

lemma podium_mono (h : a ≤ b) : D.podium P a ⊆ D.podium P b :=
  Set.union_subset_union (C.halo_mono (D.foot_mono h.1)) le_rfl

lemma podium_base (a) : D.foot a.face ∪ P.active ⊆ D.podium P a :=
  Set.union_subset_union (C.subset_halo _) le_rfl

variable {D P}

namespace Aloft

lemma freshZone (o : D.Aloft P b) : FreshZone P (D.foot b.face) :=
  ⟨D.foot_axes o.here, o.free⟩

lemma alive (o : D.Aloft P b) (h : a ≤ b) :
    (D.seatStem a).Alive (D.foot b.face) :=
  (D.seatStem_alive (o.of_le h).here).mono (D.foot_mono h.1)

lemma over (o : D.Aloft P c) (h : a ≤ b) (k : b ≤ c) (j) :
    (D.dial a j D b j).over (C.inBlockQ (D.foot c.face)) :=
  widen (D.foot_mono k.1) (D.dial_over_self h le_rfl (o.of_le k).here)

end Aloft

lemma ascent_id (o : D.Aloft P a) : D.ascent P Y a a = 𝟙 _ := by
  rw [ascent,← o.freshZone.link_id (o.alive le_rfl)]
  exact link_congr _ _ _ _ _ _ (fun _ _ _ ↦ D.dial_id o.here _)

lemma ascent_comp (h : a ≤ b) (k : b ≤ c) (o : D.Aloft P c) :
    D.ascent P Y a b ≫ D.ascent P Y b c = D.ascent P Y a c := by
  unfold ascent
  rw [o.freshZone.link_link (o.alive (h.trans k)) (o.alive k) _ _ _
    (fun j _ _ ↦ o.over h k j)]
  apply link_congr
  exact fun _ _ _ ↦ dial_dial le_rfl h le_rfl le_rfl k le_rfl o.here

lemma ascent_over (h : a ≤ b) (o : D.Aloft P b) :
    (D.ascent P Y a b).over (C.inBlockQ (D.podium P b)) :=
  widen (D.podium_base P b) ((o.alive h).link_over (o.alive le_rfl) _ _ _
    (fun j _ _ ↦ o.over h le_rfl j))

lemma ascent_descent (d : Drop i I a b) (s : D.Span P Q i I b) :
    D.ascent P Y a b ≫ D.descent P Y Q i I a b = 𝟙 _ := by
  have o := s.toAloft
  rw [ascent,descent,o.freshZone.link_link (o.alive d.le) (o.alive le_rfl) _ _ _
    (fun j _ _ ↦ o.over d.le le_rfl j), ← o.freshZone.link_id (o.alive d.le)]
  apply link_congr
  exact fun _ hj _ ↦ dial_reset d s hj

namespace Span

lemma freshZone (s : D.Span P Q i I b) :
    FreshZone P (D.foot b.face ∪ Q.active) :=
  ⟨Set.union_subset (D.foot_axes s.here) Q.active_subset,
    Set.disjoint_union_right.mpr ⟨s.free,s.apart.symm⟩⟩

lemma alive (s : D.Span P Q i I b) (h : a ≤ b) :
    (D.seatStem a).Alive (D.foot b.face ∪ Q.active) :=
  (s.toAloft.alive h).mono Set.subset_union_left

end Span

lemma descent_ascent {a' b'} (d : Drop i I a b) (e : Drop i I a' b')
    (h : a ≤ a') (k : b ≤ b') (s : D.Span P Q i I b') :
    D.descent P Y Q i I a b ≫ D.ascent P Y a a' =
      D.ascent P Y b b' ≫ D.descent P Y Q i I a' b' := by
  unfold descent ascent
  rw [s.freshZone.link_link (s.alive k) (s.alive (d.le.trans k)) _ _ _
      (fun _ hj _ ↦ widen (Set.union_subset_union (D.foot_mono k.1) le_rfl)
        (reset_over d (s.of_le k) hj)),
    s.toAloft.freshZone.link_link (s.toAloft.alive k) (s.toAloft.alive le_rfl) _ _ _
      (fun j _ _ ↦ s.toAloft.over k le_rfl j)]
  apply link_congr
  exact fun _ hj _ ↦ reset_dial d e h k s hj le_rfl

lemma descent_over (d : Drop i I a b) (s : D.Span P Q i I b) :
    (D.descent P Y Q i I a b).over (C.inBlockQ (D.podium P b ∪ Q.active)) := by
  refine widen ?_ ((s.alive le_rfl).link_over (s.alive d.le) _ _ _ (fun _ hj _ ↦ reset_over d s hj))
  rintro x ((hx|hx)|hx)
  · exact .inl (.inl (C.subset_halo _ hx))
  · exact .inr hx
  · exact .inl (.inr hx)

/-! ## Compatibility across grades -/

variable {Y}

lemma dial_res (D : Backdrop C) (h : a ≤ b) (hb : Here C b.face) {k j} (l : k ≤ j) :
    D.dial a j D b j ≫ (D.seatStem b).res l =
      (D.seatStem a).res l ≫ D.dial a k D b k := by
  rw [seatStem_res,seatStem_res,
    dial_dial le_rfl h le_rfl le_rfl le_rfl l hb,
    dial_dial le_rfl le_rfl l le_rfl h le_rfl hb]

lemma hand_ascent (g : Y ⟶ Z) (h : a ≤ b) (o : D.Aloft P b) :
    (D.seatStem a).hand P g ≫ D.ascent P Z a b =
      D.ascent P Y a b ≫ (D.seatStem b).hand P g :=
  o.freshZone.hand_link (o.alive h) (o.alive le_rfl) g _
    (fun j _ ↦ o.over h le_rfl j) (fun {_} _ {_} l ↦ D.dial_res h o.here l)

lemma hand_descent (g : Y ⟶ Z) (d : Drop i I a b) (s : D.Span P Q i I b) :
    (D.seatStem b).hand P g ≫ D.descent P Z Q i I a b =
      D.descent P Y Q i I a b ≫ (D.seatStem a).hand P g := by
  apply s.freshZone.hand_link (s.alive le_rfl) (s.alive d.le) g _
    (fun _ hj ↦ reset_over d s hj)
  intro k hk j l
  rw [seatStem_res,seatStem_res]
  exact reset_dial d d le_rfl le_rfl s hk l

variable (Y) in
lemma ascent_row (h : a ≤ b) (o : D.Aloft P b) (p : Nat.Primes) (k) (u) :
    (D.ascent P Y a b).toFinite p ≫ (D.seatStem b).row P Y p k u =
      (D.seatStem a).row P Y p k u ≫ (D.dial a k D b k).toFinite p :=
  o.freshZone.link_row (o.alive h) (o.alive le_rfl) _
    (fun j _ _ ↦ o.over h le_rfl j) (fun _ l _ ↦ D.dial_res h o.here l) u

/-! ## Awning construction -/

variable {H : Log.Raw C.R.A}

variable (D P Y) in
/-- Data at blank. -/
structure Brace (H : Log.Raw C.R.A) where
  e : (payQ C).obj H ≅ (D.seatStem blank).prototype P Y
  hom : e.hom.over (C.inBlockQ (D.podium P blank))
  inv : e.inv.over (C.inBlockQ (D.podium P blank))

namespace Brace

variable (r : D.Brace P Y H)

/-- Identification with prototype at each seat. -/
def tether (o : D.Aloft P a) : D.seat Y H a ≅ (D.seatStem a).prototype P Y :=
  match a with
  | blank => r.e
  | placed A => D.tether Y (p := .cell A) o.here o.free

lemma tether_over (o : D.Aloft P a) :
    (r.tether o).hom.over (C.inBlockQ (D.podium P a)) ∧
    (r.tether o).inv.over (C.inBlockQ (D.podium P a)) := by
  cases a with
  | blank => exact ⟨r.hom,r.inv⟩
  | placed A => exact D.tether_over Y (p := .cell A) o.here o.free

open Classical in
def up (h : a ≤ b) : D.seat Y H a ⟶ D.seat Y H b :=
  match a, b with
  | blank, blank => 𝟙 _
  | blank, placed B =>
      if o : D.Aloft P (placed B) then
        (r.tether (o.of_le h)).hom ≫ D.ascent P Y blank (placed B) ≫ (r.tether o).inv
      else 0
  | placed _, blank => False.elim (Seat.not_blank h)
  | placed _, placed _ => D.act Y (placed_le.mp h)

open Classical in
def undo (Q : Pool C) (i : ℝ) (I : Slab) (a b : Seat) : D.seat Y H b ⟶ D.seat Y H a :=
  if h : D.Aloft P a ∧ D.Aloft P b then
    (r.tether h.2).hom ≫ D.descent P Y Q i I a b ≫ (r.tether h.1).inv
  else 0

@[reassoc] lemma up_tether (h : a ≤ b) (o : D.Aloft P b) :
    r.up h ≫ (r.tether o).hom =
      (r.tether (o.of_le h)).hom ≫ D.ascent P Y a b := by
  cases a <;> cases b
  · rw [ascent_id Y o,up,Category.id_comp,Category.comp_id]
  · rw [up,dite_eq_left o,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  · exact (Seat.not_blank h).elim
  · rename_i A B
    exact fly_tether (le_refl D) Y (.act (placed_le.mp h))
      (o.of_le h).here o.here (o.of_le h).free o.free
      (fun j ↦ D.dial (placed A) j D (placed B) j)
      (fun _ _ _ ↦ rfl)

@[reassoc] lemma undo_tether (d : Drop i I a b) (s : D.Span P Q i I b) :
    r.undo Q i I a b ≫ (r.tether (s.toAloft.of_le d.le)).hom =
      (r.tether s.toAloft).hom ≫ D.descent P Y Q i I a b := by
  rw [undo,dite_eq_left (And.intro (s.toAloft.of_le d.le) s.toAloft),
    Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

lemma up_eq (h : a ≤ b) (o : D.Aloft P b) :
    r.up h = (r.tether (o.of_le h)).hom ≫ D.ascent P Y a b ≫ (r.tether o).inv := by
  rw [← r.up_tether_assoc h o,Iso.hom_inv_id,Category.comp_id]

lemma undo_eq (d : Drop i I a b) (s : D.Span P Q i I b) :
    r.undo Q i I a b = (r.tether s.toAloft).hom ≫ D.descent P Y Q i I a b ≫
      (r.tether (s.toAloft.of_le d.le)).inv :=
  dite_eq_left (And.intro (s.toAloft.of_le d.le) s.toAloft)

/-- Build an awning: activation and undo are both diagonal in the prototype. -/
def awning : D.Awning Y P H where
  up := r.up
  undo := r.undo
  placed_up _ := rfl
  up_id a := by
    cases a with
    | blank => rfl
    | placed A => exact D.go_id Y (.cell A)
  up_up h k o := by
    rw [← cancel_mono (r.tether o).hom,Category.assoc,r.up_tether,r.up_tether_assoc,
      ascent_comp Y h k o,r.up_tether]
  up_undo d s := by
    rw [← cancel_mono (r.tether (s.toAloft.of_le d.le)).hom,Category.assoc,
      r.undo_tether d s,r.up_tether_assoc,ascent_descent Y d s,Category.comp_id,Category.id_comp]
  undo_up d e h k s := by
    rw [← cancel_mono (r.tether (s.toAloft.of_le e.le)).hom,
      Category.assoc,r.up_tether,r.undo_tether_assoc d (s.of_le k),
      Category.assoc,r.undo_tether e s,r.up_tether_assoc,
      descent_ascent Y d e h k s]
  seat_over o := by
    obtain ⟨f,g⟩ := r.tether_over o
    have := f.comp g
    rw [Iso.hom_inv_id] at this
    exact this
  up_over h o := by
    rw [r.up_eq h o]
    exact (widen (D.podium_mono P h) (r.tether_over (o.of_le h)).1).comp
      ((ascent_over Y h o).comp (r.tether_over o).2)
  undo_over d s := by
    rw [r.undo_eq d s]
    exact (widen Set.subset_union_left (r.tether_over s.toAloft).1).comp
      ((descent_over Y d s).comp
        (widen ((D.podium_mono P d.le).trans Set.subset_union_left)
          (r.tether_over (s.toAloft.of_le d.le)).2))

end Brace

variable (D P Y) in
lemma has_awning : ∃ H, Nonempty (D.Awning Y P H) := by
  let H := (D.seatStem blank).reed P Y
  have o := ((D.seatStem_alive (a := blank) (by simp [Here])).prototype_over P Y).id
  have o' := widen (D.podium_base P blank) o
  let r : D.Brace P Y H := ⟨Iso.refl _,o',o'⟩
  exact ⟨H, ⟨r.awning⟩⟩

/-! ## Nominal backdrop -/

namespace Nominal

open P3.Raw (Sheet)

lemma flame_kindle (C : Context) : Kindle (Sheet.flame C) :=
  ⟨Sheet.flame_hom_over C _, Sheet.flame_inv_over C _⟩

variable (P Y) in
/-- Fit the packed Lie quotient as the blank, via nominal spectators ≅ unit. -/
def brace : (nominal C).Brace P Y (P.J Y) where
  e := (flame_kindle C).boot P Y
  hom := widen Set.subset_union_right ((flame_kindle C).hom_over P Y)
  inv := widen Set.subset_union_right ((flame_kindle C).inv_over P Y)

-- Keep the exported nominal model opaque.
variable (P Y) in
structure Realization where
  model : (nominal C).Awning Y P (P.J Y)
  eq : model = (brace P Y).awning

variable (P Y) in
noncomputable opaque realization : Realization P Y := ⟨_,rfl⟩

variable (g : Y ⟶ Z)

@[reassoc] lemma send_tether (o : (nominal C).Aloft P a) :
    (nominal C).seatSend g (P.mapJ g) a ≫ ((brace P Z).tether o).hom =
      ((brace P Y).tether o).hom ≫ ((nominal C).seatStem a).hand P g := by
  cases a with
  | blank => exact ((flame_kindle C).natural P g).symm
  | placed A => exact (nominal C).send_tether g (p := .cell A) o.here o.free

lemma up_send (h : a ≤ b) (o : (nominal C).Aloft P b) :
    (realization P Y).model.up h ≫ (nominal C).seatSend g (P.mapJ g) b =
      (nominal C).seatSend g (P.mapJ g) a ≫ (realization P Z).model.up h := by
  rw [Realization.eq,Realization.eq]
  change (brace P Y).up h ≫ _ = _ ≫ (brace P Z).up h
  rw [← cancel_mono ((brace P Z).tether o).hom,
    Category.assoc,send_tether,Brace.up_tether_assoc,
    Category.assoc,Brace.up_tether,send_tether_assoc,hand_ascent g h o]

lemma undo_send (d : Drop i I a b) (s : (nominal C).Span P Q i I b) :
    (realization P Y).model.undo Q i I a b ≫ (nominal C).seatSend g (P.mapJ g) a =
      (nominal C).seatSend g (P.mapJ g) b ≫ (realization P Z).model.undo Q i I a b := by
  rw [Realization.eq,Realization.eq]
  change (brace P Y).undo Q i I a b ≫ _ = _ ≫ (brace P Z).undo Q i I a b
  rw [← cancel_mono ((brace P Z).tether (s.toAloft.of_le d.le)).hom,
    Category.assoc,send_tether,(brace P Y).undo_tether_assoc d s,
    Category.assoc,(brace P Z).undo_tether d s,send_tether_assoc,hand_descent g d s]

end Nominal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
