module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame.SumFrameTools
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame.SumFrameShear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Weave

/-!
# A venue for row geometry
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

/-- Venue: interpretation of a menu rig on a Hub. -/
structure Venue (J K : Type) [Field K] (_M : Menu I) (R : Type) [CommRing R] where
  hub : Hub J K
  axis : Axis
  index : J → I
  cast : R →+* K
  good (j r) : (hub.p j).logVal (cast r) ≤ 0

namespace Venue
variable (v : Venue J K M R)

@[instance_reducible] def shape (X : M.rig R) : Shape J := X.shape.pull v.index

@[instance_reducible] def lot (X : M.rig R) : Lot J :=
  ⟨X.grade ∘ v.index,fun _ => X.grade_pos _⟩

theorem lot_eq (h : Gd X Y) : v.lot X = v.lot Y :=
  Subtype.ext (congrArg (· ∘ v.index) ((rig_gd ..).mp h))

theorem card (X : M.rig R) (j) :
    (v.shape X).card j = cnt X * (v.lot X).val j :=
  (X.card _).trans (mul_comm ..)

theorem fits (X : M.rig R) : (v.lot X).Fits (v.shape X) := Lot.fits (v.card X)

theorem size_wt (X : M.rig R) :
    (v.lot X).size v.hub (v.shape X) = wt X :=
  Lot.size_eq (v.card X)

theorem size_pos (X : M.rig R) :
    0 < (v.lot X).size v.hub (v.shape X) := by rw [v.size_wt]; exact wt_pos X

theorem shape_tensor (X Y : M.rig R) :
    v.shape (X ⊗ Y) = v.shape X * v.shape Y := rfl

theorem lot_tensor (X Y : M.rig R) :
    v.lot (X ⊗ Y) = v.lot X * v.lot Y := rfl

section

variable {A B C D : Shape I}

/-- Interpretation of arbitrary matrix. -/
def scalarMap : Mat A B R →+ Mat (A.pull v.index) (B.pull v.index) K where
  toFun a := Mat.map v.cast (a.pull v.index)
  map_zero' := map_zero _
  map_add' _ _ := map_add ..

omit [Nonempty I] [CharZero R] in
theorem scalarMap_ok (a : Mat A B R) : v.hub.OK (v.scalarMap a) :=
  Hub.ok_of_ev (.of_forall fun _ _ _ => v.good ..)

omit [Nonempty I] [CharZero R] in
theorem scalarMap_one : v.scalarMap (1 : Mat A A R) = 1 := Mat.map_one _

omit [Nonempty I] [CharZero R] in
theorem scalarMap_mm (a : Mat A B R) (b : Mat B C R) :
    v.scalarMap (a ◆ b) = v.scalarMap a ◆ v.scalarMap b :=
  Mat.map_mm v.cast (a.pull v.index) (b.pull v.index)

omit [Nonempty I] [CharZero R] in
theorem scalarMap_cols (a : Mat A B R) (b : Mat A D R) :
    v.scalarMap (cols a b) = cols (v.scalarMap a) (v.scalarMap b) :=
  Mat.map_cols v.cast (a.pull v.index) (b.pull v.index)

end


/-- Interpretation of a morphism. -/
def mat : (X ⟶ Y) →+ Mat (v.shape Y) (v.shape X) K := v.scalarMap.comp Reg.matAdd

theorem ok (f : X ⟶ Y) : v.hub.OK (v.mat f) := v.scalarMap_ok _

@[simp] theorem mat_id : v.mat (𝟙 X) = 1 := v.scalarMap_one

theorem mat_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    v.mat (f ≫ g) = v.mat g ◆ v.mat f := v.scalarMap_mm (Reg.mat g) (Reg.mat f)

theorem mat_tensor (f : X ⟶ X') (g : Y ⟶ Y') :
    v.mat (f ⊗ₘ g) = v.mat f ⍟ v.mat g :=
  Mat.map_kron v.cast ((Reg.mat f).pull v.index) ((Reg.mat g).pull v.index)

theorem mat_right (f : X ⟶ X') (Y : M.rig R) :
    v.mat (f ▷ Y) = v.mat f ⍟ (1 : Mat (v.shape Y) (v.shape Y) K) := by
  rw [← v.mat_id,← v.mat_tensor]
  rfl

def pullIx (e : Reg.Renum X Y) : Reindex (v.shape X) (v.shape Y) :=
  fun j => e.reix (v.index j)

theorem mat_perm (e : Reg.Renum X Y) :
    v.mat (Menu.perm e).hom = (v.pullIx e).mat K :=
  Mat.map_mat v.cast (v.pullIx e)

theorem mat_assoc (X Y Z : M.rig R) :
    v.mat (α_ X Y Z).hom = (Reindex.assoc (v.shape X) (v.shape Y) (v.shape Z)).mat K :=
  v.mat_perm (Reg.Renum.assoc X Y Z)


theorem mat_braid (X Y : M.rig R) :
    v.mat (β_ X Y).hom = (Reindex.swap (v.shape X) (v.shape Y)).mat K :=
  v.mat_perm (Reg.Renum.swap X Y)

theorem frame (e : X ≅ Y) : v.hub.Frame (v.mat e.hom) (v.mat e.inv) :=
  ⟨⟨by simp [← mat_comp],by simp [← mat_comp]⟩,v.ok _,v.ok _⟩

theorem parts (s : SumFrame X Y Z) :
    v.hub.Parts (v.mat s.inl) (v.mat s.snd) (v.mat s.fst) (v.mat s.inr) := by
  refine ⟨v.ok _,v.ok _,v.ok _,v.ok _,?_,?_,?_,?_,?_⟩
  all_goals try solve | simp [← mat_comp]
  rw [← mat_comp,← mat_comp,← map_add,s.total,mat_id]

theorem mat_inl (h : X.grade = Y.grade) :
    v.mat (Menu.frame h).inl = inl (v.shape X) (v.shape Y) K :=
  Mat.map_inl v.cast (A:=v.shape X) (B:=v.shape Y)

theorem mat_inr (h : X.grade = Y.grade) :
    v.mat (Menu.frame h).inr = inr (v.shape X) (v.shape Y) K :=
  Mat.map_inr v.cast (A:=v.shape X) (B:=v.shape Y)

theorem mat_fst (h : X.grade = Y.grade) :
    v.mat (Menu.frame h).fst = fst (v.shape X) (v.shape Y) K :=
  Mat.map_fst v.cast (A:=v.shape X) (B:=v.shape Y)

theorem mat_snd (h : X.grade = Y.grade) :
    v.mat (Menu.frame h).snd = snd (v.shape X) (v.shape Y) K :=
  Mat.map_snd v.cast (A:=v.shape X) (B:=v.shape Y)



abbrev Bands (X : M.rig R) := Band v.hub (v.shape X)

/-- Direct sum of bands in block coordinates. -/
def pair (s : SumFrame X Y Z) (x : v.Bands X) (y : v.Bands Y) : v.Bands Z :=
  push (v.mat s.inl) x ⊔ push (v.mat s.inr) y

section
variable (s : SumFrame X Y Z) (x x' : v.Bands X) (y y' : v.Bands Y)

theorem pair_cols : v.pair s x y =
    push (cols (v.mat s.inl) (v.mat s.inr)) (blockSum x y) :=
  (push_cols ..).symm

theorem pair_pull : v.pair s x y =
    pull (v.mat s.fst) x ⊓ pull (v.mat s.snd) y := by
  rw [pair_cols,← (v.parts s).frame.symm.pull_eq,pull_rows]

theorem pair_frame (h : X.grade = Y.grade) :
    v.pair (Menu.frame h) x y = blockSum x y := by rw [pair,v.mat_inl,v.mat_inr]; rfl

theorem pair_blank :
    v.pair s (blank _ _) (blank _ _) = blank _ _ := by
  rw [pair_cols,blockSum_blank,(v.parts s).frame.blank_eq]

theorem pair_sup :
    v.pair s (x ⊔ x') (y ⊔ y') = v.pair s x y ⊔ v.pair s x' y' := by
  simp only [pair,push_sup]; exact sup_sup_sup_comm ..

theorem pair_inf :
    v.pair s (x ⊓ x') (y ⊓ y') = v.pair s x y ⊓ v.pair s x' y' := by
  simp only [pair_pull,pull_inf]; exact inf_inf_inf_comm ..


theorem pair_raise (t) :
    v.pair s (raise t x) (raise t y) = raise t (v.pair s x y) := by simp [pair]

theorem pair_swap : v.pair s.swap y x = v.pair s x y := sup_comm ..

theorem pair_map (t : SumFrame X' Y' Z') (e : X ≅ X') (f : Y ≅ Y') :
    push (v.mat (s.mapIso t e f).hom) (v.pair s x y) =
      v.pair t (push (v.mat e.hom) x) (push (v.mat f.hom) y) := by
  simp [pair,← mat_comp]

theorem pair_bind (z : v.Bands W) :
    bind (v.pair s x y) z = v.pair (s.right W) (bind x z) (bind y z) := by
  rw [pair_cols]
  have h := bind_basis (v.parts s).frame.basis (v.hub.frame_one (v.shape W)).basis
    (blockSum x y) z
  rw [push_one] at h
  rw [← h,bind_blocks]
  simp only [push_sup,push_push,kron_mm,cols_inl,cols_inr,one_mm,← v.mat_right]
  rfl

end

theorem pair_assoc (s : SumFrame X' Z W) (l : SumFrame X Y X') (r : SumFrame Y Z Y')
    (x : v.Bands X) (y : v.Bands Y) (z : v.Bands Z) :
    v.pair (s.assoc l r) x (v.pair r y z) = v.pair s (v.pair l x y) z := by
  simp [pair,← mat_comp,sup_assoc,SumFrame.assoc]


theorem shear_id (s : SumFrame X X Z) {x y : v.Bands X} (h : x ≤ y) :
    push (v.mat (s.shearIso (𝟙 X)).hom) (v.pair s x y) = v.pair s x y := by
  apply le_antisymm
  · simp [pair,← mat_comp]
    exact (push_add _ _ _).trans (sup_le_sup le_rfl (push_mono _ h))
  · rw [← (v.frame _).symm.pull_eq,← push_le]
    simp [pair,← mat_comp]
    rw [sub_eq_add_neg]
    refine (push_add _ _ _).trans ?_
    rw [push_neg]; exact sup_le_sup le_rfl (push_mono _ h)

section
variable (s : SumFrame X Y Z) (z : v.Bands Z)

theorem le_upper :
    z ≤ v.pair s (push (v.mat s.fst) z) (push (v.mat s.snd) z) := by
  rw [pair_pull]; exact le_inf (le_pull_push _ _) (le_pull_push _ _)

theorem lower_le :
    v.pair s (pull (v.mat s.inl) z) (pull (v.mat s.inr) z) ≤ z :=
  sup_le (push_pull_le _ _) (push_pull_le _ _)


theorem upper_le (x : v.Bands X) :
    v.pair s (push (v.mat s.fst) z) (push (v.mat s.snd) z) ≤
      z ⊔ v.pair s x (push (v.mat s.snd) z) := by
  simp only [pair,push_push]
  refine sup_le ?_ (le_sup_of_le_right le_sup_right)
  rw [eq_sub_of_add_eq (v.parts s).total,sub_eq_add_neg]
  refine (push_add _ _ _).trans ?_
  rw [push_one,push_neg]; exact sup_le_sup le_rfl le_sup_right

theorem le_lower (y : v.Bands Y) :
    z ⊓ v.pair s (pull (v.mat s.inl) z) y ≤
      v.pair s (pull (v.mat s.inl) z) (pull (v.mat s.inr) z) := by
  simp only [pair_pull,pull_pull]
  refine le_inf (inf_le_of_right_le inf_le_left) ?_
  rw [eq_sub_of_add_eq (v.parts s).swap.total,sub_eq_add_neg,← push_le]
  refine (push_add _ _ _).trans ?_
  rw [push_one,push_neg]
  exact sup_le inf_le_left (by rw [push_le];exact inf_le_of_right_le inf_le_left)
end


/-- Tickets for seating. -/
abbrev Valid (X : M.rig R) (x : v.Bands X) := Ready v.axis (v.lot X) x

/-- Total value. -/
abbrev total (X : M.rig R) (x : v.Bands X) := bill v.axis (v.lot X) x

variable {x : v.Bands X} {y : v.Bands Y} {z : v.Bands Z}

theorem valid_act (e : X ≅ Y) (hx : v.Valid X x) :
    v.Valid Y (push (v.mat e.hom) x) := by
  unfold Valid
  rw [← v.lot_eq (gd_iso e)]
  exact hx.basis (v.frame e).basis

theorem total_act (e : X ≅ Y) (hx : v.Valid X x) :
    v.total Y (push (v.mat e.hom) x) = v.total X x := by
  unfold total
  rw [← v.lot_eq (gd_iso e)]
  exact hx.value_frame (v.frame e)

theorem valid_bind (hx : v.Valid X x) (hy : v.Valid Y y) :
    v.Valid (X ⊗ Y) (bind x y) := hx.bound hy


theorem total_bind (hx : v.Valid X x) (hy : v.Valid Y y) :
    v.total (X ⊗ Y) (bind x y) = v.total X x * wt Y + wt X * v.total Y y := by
  rw [← v.size_wt,← v.size_wt]; exact hx.value_bind hy

variable (s : SumFrame X Y Z)

theorem valid_pair (hx : v.Valid X x) (hy : v.Valid Y y) :
    v.Valid Z (v.pair s x y) := by
  unfold Valid at hx hy
  rw [v.lot_eq s.gd₁] at hx; rw [v.lot_eq s.gd₂] at hy
  rw [pair_cols]
  exact (hx.blocks hy).basis (v.parts s).frame.basis

theorem total_pair (hx : v.Valid X x) (hy : v.Valid Y y) :
    v.total Z (v.pair s x y) = v.total X x + v.total Y y := by
  unfold total
  unfold Valid at hx hy
  rw [v.lot_eq s.gd₁] at hx ⊢; rw [v.lot_eq s.gd₂] at hy ⊢
  rw [pair_cols, (hx.blocks hy).value_frame (v.parts s).frame,hx.value_blocks hy]

theorem valid_proj (hz : v.Valid Z z) :
    v.Valid X (push (v.mat s.fst) z) := by
  unfold Valid at hz
  rw [← v.lot_eq s.gd₁] at hz
  exact hz.proj (v.parts s).swap.split

theorem valid_restr (hz : v.Valid Z z) :
    v.Valid Y (pull (v.mat s.inr) z) := by
  unfold Valid at hz
  rw [← v.lot_eq s.gd₂] at hz
  exact hz.restrict (v.parts s).swap.split


theorem total_grade (hz : v.Valid Z z) :
    v.total Y (pull (v.mat s.inr) z) + v.total X (push (v.mat s.fst) z) = v.total Z z := by
  unfold total
  rw [v.lot_eq s.gd₁,v.lot_eq s.gd₂]
  exact hz.grade (v.parts s).swap.split

end Venue
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
