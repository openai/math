module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Venue.Seats
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.CoreRaw

/-!
# Venue as H geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat H2 CategoryTheory MonoidalCategory
open Mat hiding pull pull_one
open Band
open scoped Classical

variable {I J K R : Type} [Nonempty I] [Field K] {M : Menu I} [CommRing R] [CharZero R]
  {X Y Z W X' Y' Z' : M.rig R}

namespace Venue

variable (v : Venue J K M R)

variable {v} {a a' : v.Seat X} {b b' : v.Seat Y} {c : v.Seat Z}
  {x : v.Bands X} {y : v.Bands Y} {z : v.Bands Z}

def act (e : X ≅ Y) (a : v.Seat X) : v.Seat Y :=
  v.usher Y (v.valid_act e a.holds.ok)

def ten (a : v.Seat X) (b : v.Seat Y) : v.Seat (X ⊗ Y) :=
  v.usher _ (v.valid_bind a.holds.ok b.holds.ok)

def blk (s : SumFrame X Y Z) (a : v.Seat X) (b : v.Seat Y) : v.Seat Z :=
  v.usher Z (v.valid_pair s a.holds.ok b.holds.ok)

def proj (s : SumFrame X Y Z) (c : v.Seat Z) : v.Seat X :=
  v.usher X (v.valid_proj s c.holds.ok)

def restr (s : SumFrame X Y Z) (c : v.Seat Z) : v.Seat Y :=
  v.usher Y (v.valid_restr s c.holds.ok)

theorem Holds.act (e : X ≅ Y) (hx : Holds a x) :
    Holds (act e a) (push (v.mat e.hom) x) :=
  desc _ (v.valid_act e) (push_mono _) (fun h k _ g => by
    rw [v.total_act e h,v.total_act e k,g]) hx

theorem Holds.ten (hx : Holds a x) (hy : Holds b y) :
    Holds (ten a b) (bind x y) :=
  desc₂ _ v.valid_bind (fun h k => bind_mono h k)
    (fun h k g l e f => by rw [v.total_bind h g,v.total_bind k l,e,f]) hx hy


section
variable (s : SumFrame X Y Z)

theorem Holds.blk (hx : Holds a x) (hy : Holds b y) :
    Holds (blk s a b) (v.pair s x y) :=
  desc₂ _ (v.valid_pair s) (fun h k => sup_le_sup (push_mono _ h) (push_mono _ k))
    (fun h k g l e f => by rw [v.total_pair s h g,v.total_pair s k l,e,f]) hx hy

private theorem grade_eq {w : v.Bands Z} (hz : v.Valid Z z) (hw : v.Valid Z w)
    (h : z ≤ w) (e : v.total Z z = v.total Z w) :
    v.total X (push (v.mat s.fst) z) = v.total X (push (v.mat s.fst) w) ∧
      v.total Y (pull (v.mat s.inr) z) = v.total Y (pull (v.mat s.inr) w) := by
  have hl := (v.valid_proj s hz).mono (v.valid_proj s hw) (push_mono _ h)
  have hr := (v.valid_restr s hz).mono (v.valid_restr s hw) (pull_mono _ h)
  rw [← v.total_grade s hz,← v.total_grade s hw] at e
  unfold total at *
  constructor <;> linarith

theorem Holds.proj (hz : Holds c z) :
    Holds (proj s c) (push (v.mat s.fst) z) :=
  desc _ (v.valid_proj s) (push_mono _) (fun h k g e => (grade_eq s h k g e).1) hz

theorem Holds.restr (hz : Holds c z) :
    Holds (restr s c) (pull (v.mat s.inr) z) :=
  desc _ (v.valid_restr s) (pull_mono _) (fun h k g e => (grade_eq s h k g e).2) hz

end

/-! ## Laws -/

namespace Laws


theorem act_refl (a : v.Seat X) : act (.refl _) a = a :=
  (a.holds.act _).eq a.holds (by simp)

theorem act_trans (e : X ≅ Y) (f : Y ≅ Z) (a : v.Seat X) :
    act (e ≪≫ f) a = act f (act e a) :=
  (a.holds.act _).eq ((a.holds.act e).act f) (by simp [mat_comp])

theorem act_zero (v : Venue J K M R) (e : X ≅ Y) :
    act e (0 : v.Seat X) = 0 :=
  ((v.holds_zero _).act e).eq (v.holds_zero _) (v.frame e).blank_eq

theorem act_sup (e : X ≅ Y) (a a' : v.Seat X) :
    act e (a ⊔ a') = act e a ⊔ act e a' :=
  ((a.holds.sup a'.holds).act e).eq ((a.holds.act e).sup (a'.holds.act e)) (push_sup ..)

theorem act_shift (e : X ≅ Y) (t) (a : v.Seat X) :
    act e (shift t a) = shift t (act e a) :=
  ((a.holds.shift _).act e).eq ((a.holds.act e).shift _) (push_raise ..)

theorem vol_act (e : X ≅ Y) (a : v.Seat X) :
    vol (act e a) = vol a := by
  rw [(a.holds.act e).vol,a.holds.vol,v.total_act e a.holds.ok,wt_iso e]

theorem act_tensor (e : X ≅ X') (f : Y ≅ Y') (a : v.Seat X) (b : v.Seat Y) :
    act (e ⊗ᵢ f) (ten a b) = ten (act e a) (act f b) := by
  apply ((a.holds.ten b.holds).act _).eq ((a.holds.act e).ten (b.holds.act f))
  rw [tensorIso_hom,mat_tensor]

  exact bind_basis (v.frame e).basis (v.frame f).basis _ _

theorem act_assoc (a : v.Seat X) (b : v.Seat Y) (c : v.Seat Z) :
    act (α_ X Y Z) (ten (ten a b) c) = ten a (ten b c) := by
  apply (((a.holds.ten b.holds).ten c.holds).act _).eq (a.holds.ten (b.holds.ten c.holds))
  rw [v.mat_assoc]
  exact a.holds.ok.bind_assoc b.holds.ok c.holds.ok

theorem act_braid (a : v.Seat X) (b : v.Seat Y) :
    act (β_ X Y) (ten a b) = ten b a := by
  apply ((a.holds.ten b.holds).act _).eq (b.holds.ten a.holds)
  rw [v.mat_braid]
  exact a.holds.ok.bind_swap b.holds.ok

theorem ten_zero_zero (v : Venue J K M R) (X Y : M.rig R) :
    ten (0 : v.Seat X) (0 : v.Seat Y) = 0 :=
  ((v.holds_zero _).ten (v.holds_zero _)).eq (v.holds_zero _) bind_blank

theorem inf_ten (a a' : v.Seat X) (b : v.Seat Y) :
    ten (a ⊓ a') b = ten a b ⊓ ten a' b :=
  ((a.holds.inf a'.holds).ten b.holds).eq
    ((a.holds.ten b.holds).inf (a'.holds.ten b.holds))
    (a.holds.ok.bind_inf a'.holds.ok b.holds.ok)

theorem shift_ten (t) (a : v.Seat X) (b : v.Seat Y) :
    ten (shift t a) b = shift t (ten a b) :=
  ((a.holds.shift _).ten b.holds).eq ((a.holds.ten b.holds).shift _) (bind_raise ..)


theorem sup_ten (a a' : v.Seat X) (b : v.Seat Y) :
    ten (a ⊔ a') b = ten a b ⊔ ten a' b := by
  have h := (a.holds.sup a'.holds).ten b.holds
  have k := (a.holds.ten b.holds).sup (a'.holds.ten b.holds)
  exact (k.eq_of h (k.le h (sup_le (bind_mono le_sup_left le_rfl)
    (bind_mono le_sup_right le_rfl))) (a.holds.ok.value_bind_sup a'.holds.ok b.holds.ok)).symm

theorem gap_ten (a a' : v.Seat X) (b : v.Seat Y) :
    gap (ten a b) (ten a' b) = gap a a' := by
  rw [(a.holds.ten b.holds).gap (a'.holds.ten b.holds),a.holds.gap a'.holds,
    v.lot_tensor,gain.bind_id a.holds.ok a'.holds.ok b.holds.ok,v.size_wt,wt_tensor]
  exact mul_div_mul_right _ _ (wt_pos _).ne'

private theorem of_gap (f : v.Seat X → v.Seat Y)
    (hg : ∀ a b, gap (f a) (f b) = gap a b)
    (hs : ∀ t a, f (shift t a) = shift t (f a)) (a b) :
    dist (f a) (f b) = dist a b := by
  change areaDist _ _ = areaDist _ _
  simp only [areaDist,area,← hs,hg]

theorem dist_act (e : X ≅ Y) (a a' : v.Seat X) :
    dist (act e a) (act e a') = dist a a' :=
  of_gap _ (fun _ _ => by simp [gap,← act_sup,vol_act]) (act_shift e) _ _


theorem dist_ten_right (a a' : v.Seat X) (b : v.Seat Y) :
    dist (ten a b) (ten a' b) = dist a a' :=
  of_gap (ten · b) (fun _ _ => gap_ten ..) (fun _ _ => shift_ten ..) _ _

theorem dist_ten_left (a : v.Seat X) (b b' : v.Seat Y) :
    dist (ten a b) (ten a b') = dist b b' := by
  rw [← dist_act (β_ X Y),act_braid,act_braid,dist_ten_right]

theorem blk_zero (v : Venue J K M R) (s : SumFrame X Y Z) :
    blk s (0 : v.Seat X) 0 = 0 :=
  ((v.holds_zero _).blk s (v.holds_zero _)).eq (v.holds_zero _) (v.pair_blank s)

section
variable (s : SumFrame X Y Z)

theorem blk_sup (a a' : v.Seat X) (b b' : v.Seat Y) :
    blk s (a ⊔ a') (b ⊔ b') = blk s a b ⊔ blk s a' b' :=
  ((a.holds.sup a'.holds).blk s (b.holds.sup b'.holds)).eq
    ((a.holds.blk s b.holds).sup (a'.holds.blk s b'.holds)) (v.pair_sup ..)

theorem blk_inf (a a' : v.Seat X) (b b' : v.Seat Y) :
    blk s (a ⊓ a') (b ⊓ b') = blk s a b ⊓ blk s a' b' :=
  ((a.holds.inf a'.holds).blk s (b.holds.inf b'.holds)).eq
    ((a.holds.blk s b.holds).inf (a'.holds.blk s b'.holds)) (v.pair_inf ..)

theorem blk_shift (t) (a : v.Seat X) (b : v.Seat Y) :
    blk s (shift t a) (shift t b) = shift t (blk s a b) :=
  ((a.holds.shift t).blk s (b.holds.shift t)).eq ((a.holds.blk s b.holds).shift t)
    (v.pair_raise ..)

theorem blk_swap (b : v.Seat Y) (a : v.Seat X) :
    blk s.swap b a = blk s a b :=
  (b.holds.blk _ a.holds).eq (a.holds.blk s b.holds) (v.pair_swap ..)


theorem vol_blk (a : v.Seat X) (b : v.Seat Y) :
    vol (blk s a b) = share X Y * vol a + share Y X * vol b := by
  rw [(a.holds.blk s b.holds).vol,a.holds.vol,b.holds.vol,v.total_pair s a.holds.ok b.holds.ok]
  unfold share
  rw [add_comm (wt Y),← s.wt_eq]
  field_simp [(wt_pos _).ne']

theorem gap_blk (a a' : v.Seat X) (b b' : v.Seat Y) :
    gap (blk s a b) (blk s a' b') = share X Y * gap a a' + share Y X * gap b b' := by
  simp only [gap,← blk_sup,vol_blk]
  ring

open MeasureTheory

theorem area_blk (a a' : v.Seat X) (b b' : v.Seat Y) :
    area (blk s a b) (blk s a' b') = share X Y * area a a' + share Y X * area b b' := by
  simp only [area,← blk_shift,gap_blk]
  rw [integral_add ((integrable_gap ..).const_mul _) ((integrable_gap ..).const_mul _),
      integral_const_mul,integral_const_mul]
  ring

theorem dist_blk_sq (a : v.Seat X) (b : v.Seat Y) (a' b') :
    dist (blk s a b) (blk s a' b') ^ 2 = share X Y * dist a a' ^ 2 + share Y X * dist b b' ^ 2 := by
  simp only [← (near _ _).area_sum,area_blk]
  ring

theorem act_mapIso_blk (t : SumFrame X' Y' Z') (e : X ≅ X') (f : Y ≅ Y')
    (a : v.Seat X) (b : v.Seat Y) :
    act (s.mapIso t e f) (blk s a b) = blk t (act e a) (act f b) :=
  ((a.holds.blk s b.holds).act _).eq ((a.holds.act e).blk t (b.holds.act f)) (v.pair_map ..)

theorem blk_ten (a : v.Seat X) (b : v.Seat Y) (c : v.Seat W) :
    ten (blk s a b) c = blk (s.right W) (ten a c) (ten b c) :=
  ((a.holds.blk s b.holds).ten c.holds).eq
    ((a.holds.ten c.holds).blk _ (b.holds.ten c.holds)) (v.pair_bind ..)

theorem le_upper (c : v.Seat Z) :
    c ≤ blk s (proj s c) (proj s.swap c) :=
  c.holds.le ((c.holds.proj s).blk s (c.holds.proj _)) (v.le_upper s _)

theorem upper_le (c : v.Seat Z) (a : v.Seat X) :
    blk s (proj s c) (proj s.swap c) ≤ c ⊔ blk s a (proj s.swap c) :=
  ((c.holds.proj s).blk s (c.holds.proj _)).le
    (c.holds.sup (a.holds.blk s (c.holds.proj _))) (v.upper_le s _ _)

theorem lower_le (c : v.Seat Z) :
    blk s (restr s.swap c) (restr s c) ≤ c :=
  ((c.holds.restr _).blk s (c.holds.restr s)).le c.holds (v.lower_le s _)


theorem le_lower (c : v.Seat Z) (b : v.Seat Y) :
    c ⊓ blk s (restr s.swap c) b ≤ blk s (restr s.swap c) (restr s c) :=
  (c.holds.inf ((c.holds.restr _).blk s b.holds)).le
    ((c.holds.restr _).blk s (c.holds.restr s)) (v.le_lower s _ _)

end

theorem blk_assoc (s : SumFrame X' Z W) (l : SumFrame X Y X') (r : SumFrame Y Z Y')
    (a : v.Seat X) (b : v.Seat Y) (c : v.Seat Z) :
    blk (s.assoc l r) a (blk r b c) = blk s (blk l a b) c :=
  (a.holds.blk _ (b.holds.blk r c.holds)).eq ((a.holds.blk l b.holds).blk s c.holds)
    (v.pair_assoc ..)

theorem shear_id (s : SumFrame X X Z) (h : a ≤ a') :
    act (s.shearIso (𝟙 X)) (blk s a a') = blk s a a' := by
  have k := a.holds.blk s (a.holds.larger a'.holds h)
  exact (k.act _).eq k (v.shear_id s le_sup_left)

end Laws


@[instance_reducible] def raw (v : Venue J K M R) : Raw (M.rig R) where
  pt := v.Seat
  act := act
  ten := ten
  mass_eq _ := rfl
  blk := blk
  proj := proj
  restr := restr
  act_refl := Laws.act_refl
  act_trans := Laws.act_trans
  dist_act := Laws.dist_act
  dist_ten_left := Laws.dist_ten_left
  dist_ten_right := Laws.dist_ten_right
  act_tensor := Laws.act_tensor
  act_assoc := Laws.act_assoc
  act_braid := Laws.act_braid
  act_zero := Laws.act_zero v
  act_sup := Laws.act_sup
  act_shift := Laws.act_shift
  ten_zero_zero := Laws.ten_zero_zero v
  sup_ten := Laws.sup_ten
  inf_ten := Laws.inf_ten
  shift_ten := Laws.shift_ten
  blk_zero := Laws.blk_zero v
  blk_sup := Laws.blk_sup
  blk_inf := Laws.blk_inf
  blk_shift := Laws.blk_shift
  dist_blk_sq := Laws.dist_blk_sq
  blk_swap := Laws.blk_swap
  blk_assoc := Laws.blk_assoc
  act_mapIso_blk := Laws.act_mapIso_blk
  blk_ten := Laws.blk_ten
  shear_id s := Laws.shear_id s
  le_upper := Laws.le_upper
  upper_le := Laws.upper_le
  lower_le := Laws.lower_le
  le_lower := Laws.le_lower

instance : Tight (v.raw.pt X) := by change Tight (v.Seat X); infer_instance

end Venue
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
