module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SightLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.ExactPair

/-!
# Finite laws: Wide, Step and Plate operations

Pointwise exactness and functoriality requirements on the raw quiver.
The further cube/MV tests are separate. Recover a Wide at every
star/cutoff (Band data *literally* independent of cutoff).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Wide

universe v u

variable {p : Cfg} {C : Type u} [Category.{v} C] [Abelian C]

/-- Operational requirements on a raw frame. -/
structure FrameLaw (X : Raw p C) (r : Rate p) : Prop extends SightLaw X.sight where
  /-- A convention of zero at high vertices below threshold. -/
  high_out {s c a} (h : ¬r.High s c a) : IsZero (X.high s c a)
  high_dead (s : p.Plays) (c a) (h : s.val.mask = ∅) : IsZero (X.high s c a)
  band_dead (s : p.Plays) (v k l) (h : s.val.mask = ∅) : IsZero (X.band s v k l)
  band_empty (s v) {k l} (h : l ≤ k) : IsZero (X.band s v k l)
  scroll_id (s v k l) : X.scroll (le_refl s) v k l k l = 𝟙 _
  scroll_scroll {s t u v k l k' l' k'' l''}
    (a : r.Cost s t v k l k' l') (b : r.Cost t u v k' l' k'' l'')
    (c : r.Cost s u v k l k'' l'') :
    X.scroll a.le v k l k' l' ≫ X.scroll b.le v k' l' k'' l'' =
      X.scroll c.le v k l k'' l''

  band_ses (s v) {k l m} (kl : k ≤ l) (lm : l ≤ m) :
    IsSES (X.scroll (le_refl s) v l m k m) (X.scroll le_rfl v k m k l)
  carry_id (s c a) : X.carry (le_refl s) c a c a = 𝟙 _
  carry_carry {s t u c a d b e g} (h : r.Trip s t c a d b)
    (j : r.Trip t u d b e g) (k : r.Trip s u c a e g) :
    X.carry h.le c a d b ≫ X.carry j.le d b e g = X.carry k.le c a e g
  expand_scroll {s t c a d b v k l k' l'}
    (h : r.Trip s t c a d b) (g : r.Cost s t v k l k' l')
    (ka : k ≤ -a v) (kb : k' ≤ -b v) :
    X.expand s c a v k l ka ≫ X.scroll h.le v k l k' l' =
      X.carry h.le c a d b ≫ X.expand t d b v k' l' kb
  expand_ses {s c a b v} (h : r.High s c a) (uv : Bump v a b) :
    IsSES (X.carry (le_refl s) c a c b)
      (X.expand s c b v (-b v) (-a v) le_rfl)
  expand_detect {s c a b v} (h : r.Low s c a) (uv : Bump v a b) :
    Mono (X.expand s c b v (-b v) (-a v) le_rfl)
  see_ses {s c d a} (cd : c ≤ d) (h : r.High s d a) :
    IsSES (X.carry (le_refl s) c a d a) (X.see s d a ⟨c,d⟩)

  see_turn {s t c a d b I J} (h : r.Trip s t c a d b) (pass : Pass s t I J) :
    X.see s c a I ≫ X.sight.turn pass =
      X.carry h.le c a d b ≫ X.see t d b J
  thick_act {s t c a d b A B} (h : r.Trip s t c a d b) (ab : A ≤ B)
    (x : Thick p.height s A) (y : Thick p.height t B) :
    X.see s c a _ ≫ X.sight.showCell x ≫ X.sight.act ab =
      X.carry h.le c a d b ≫ X.see t d b _ ≫ X.sight.showCell y

namespace FrameLaw
attribute [reassoc] scroll_scroll carry_carry expand_scroll see_turn thick_act

variable {X : Raw p C} {r : Rate p} (h : FrameLaw X r) {s : p.Plays}

@[instance_reducible]
def band (s : p.Plays) (v : p.V) : Band C where
  B := X.band s v
  tr _ _ := X.scroll le_rfl v _ _ _ _
  empty := h.band_empty s v
  tr_refl := h.scroll_id s v
  tr_tr i j k l := h.scroll_scroll (.self i j) (.self k l)
    (.self (k.trans i) (l.trans j))
  concat _ _ _ i j := (h.band_ses s v i j).wideSES


include h in
@[reassoc] theorem carry_expand {c a b} (ha : r.High s c a) (ab : a ≤ b)
    (v) {k} (l) (hk : k ≤ -b v) :
    X.carry (le_refl s) c a c b ≫ X.expand s c b v k l hk =
      X.expand s c a v k l (hk.trans (neg_le_neg (ab v))) := by
  have u := h.expand_scroll (ha.inc ab) (.self le_rfl (le_refl l))
    (hk.trans (neg_le_neg (ab v))) hk
  rw [h.scroll_id, Category.comp_id] at u
  exact u.symm

include h in
@[reassoc] theorem expand_scroll_self {c a} (ha : r.High s c a)
    (v) {k l k' l'} (hk : k ≤ -a v) (i : k' ≤ k) (j : l' ≤ l) :
    X.expand s c a v k l hk ≫ X.scroll le_rfl v k l k' l' =
      X.expand s c a v k' l' (i.trans hk) := by
  rw [h.expand_scroll ha.refl (.self i j) hk (i.trans hk), h.carry_id, Category.id_comp]


/-- Section system at one star and cutoff. -/
@[instance_reducible]
def wide (s : p.Plays) (c : ℝ) : Wide p.V C where
  ceil := r.ceil s c
  floor := r.floor s c
  localData v := (h.band s v).toBandData
  E := X.high s c
  inc _ _ := X.carry le_rfl _ _ _ _
  read v _ _ _ _ hk := X.expand s c _ v _ _ hk
  inc_refl _ := h.carry_id ..
  inc_inc ha ab bc :=
    h.carry_carry (Rate.High.inc ha ab) ((Rate.High.mono ha ab).inc bc)
      (Rate.High.inc ha (ab.trans bc))
  inc_read ha ab := h.carry_expand ha ab
  read_tr v _ _ _ _ _ ha := h.expand_scroll_self ha v
  exact := {
    band v := (h.band s v).concat
    bump ha uv := (h.expand_ses ha uv).wideSES
    detect ha _ uv := h.expand_detect ha uv
  }


include h

@[reassoc] theorem carry_see {c a d b} (q : r.Trip s s c a d b) (I : Slab) :
    X.carry (le_refl s) c a d b ≫ X.see s d b I = X.see s c a I := by
  rw [← h.see_turn q (Pass.self s le_rfl), h.toSightLaw.turn_id, Category.comp_id]

@[reassoc] theorem see_low (s : p.Plays) (a : PVec p) {c} (I : Slab) (hc : c ≤ I.lo) :
    X.see s c a I = 0 := by
  by_cases ha : r.High s c a
  · obtain rev | pos := le_total I.hi I.lo
    · exact (h.toSightLaw.step_empty s I rev).eq_of_tgt _ _
    obtain ⟨b,hb,ab⟩ :=
      ((r.eventually_high s I.hi).and (Filter.eventually_ge_atTop a)).exists
    rw [← h.carry_see (ha.trip (hb.lower pos) hc ab), ← h.carry_see (hb.cut pos),
      (h.see_ses pos hb).zero, comp_zero]
  · exact (h.high_out ha).eq_of_src _ _

end FrameLaw
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
