module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Basic

/-!
# Binary biproducts

`X.zip Y x y` is the element of `X ⊞ Y` with the given coordinates.
This file has the basic arrow and element API; see also Box, Graph.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

namespace Ob

@[simp] theorem src_fst (X Y : C.Ob) : (X.fst Y).src = X ⊞ Y := rfl
@[simp] theorem tgt_fst (X Y : C.Ob) : (X.fst Y).tgt = X := rfl
@[simp] theorem src_snd (X Y : C.Ob) : (X.snd Y).src = X ⊞ Y := rfl
@[simp] theorem tgt_snd (X Y : C.Ob) : (X.snd Y).tgt = Y := rfl
@[simp] theorem src_inl (X Y : C.Ob) : (X.inl Y).src = X := rfl
@[simp] theorem tgt_inl (X Y : C.Ob) : (X.inl Y).tgt = X ⊞ Y := rfl
@[simp] theorem src_inr (X Y : C.Ob) : (X.inr Y).src = Y := rfl
@[simp] theorem tgt_inr (X Y : C.Ob) : (X.inr Y).tgt = X ⊞ Y := rfl

variable (X Y)

theorem fst_mem (z : C.El) : X.fst Y z ∈ X.full := (X.fst Y).apply_mem _
theorem snd_mem (z : C.El) : X.snd Y z ∈ Y.full := (X.snd Y).apply_mem _

def zip (x y : C.El) : C.El := X.inl Y x + X.inr Y y

@[simp] theorem zip_mem (x y : C.El) : X.zip Y x y ∈ (X ⊞ Y).full :=
  Cut.add_mem _ ((X.inl Y).apply_mem _) ((X.inr Y).apply_mem _)

@[simp] theorem fst_zip (x y : C.El) : X.fst Y (X.zip Y x y) = X.id x := C.fst_pair _ _ _ _
@[simp] theorem snd_zip (x y : C.El) : X.snd Y (X.zip Y x y) = Y.id y := C.snd_pair _ _ _ _

@[simp] theorem zip_fst_snd (z : C.El) :
    X.zip Y (X.fst Y z) (X.snd Y z) = (X ⊞ Y).id z := C.pair_fst_snd _ _ _

@[simp] theorem zip_zero_right (x : C.El) : X.zip Y x 0 = X.inl Y x := by simp [zip]
@[simp] theorem zip_zero_left (y : C.El) : X.zip Y 0 y = X.inr Y y := by simp [zip]

theorem zip_zero_zero : X.zip Y 0 0 = 0 := by simp

@[simp] theorem id_zip (x y : C.El) : (X ⊞ Y).id (X.zip Y x y) = X.zip Y x y :=
  id_apply (zip_mem ..)

@[simp] theorem zip_id_left (x y : C.El) : X.zip Y (X.id x) y = X.zip Y x y := by
  rw [zip, apply_id (src_inl X Y)]; rfl
@[simp] theorem zip_id_right (x y : C.El) : X.zip Y x (Y.id y) = X.zip Y x y := by
  rw [zip, apply_id (src_inr X Y)]; rfl

theorem zip_add (x x' y y' : C.El) :
    X.zip Y (x+x') (y+y') = X.zip Y x y + X.zip Y x' y' := by
  simp only [zip, map_add]
  exact add_add_add_comm ..

theorem zip_neg (x y : C.El) : X.zip Y (-x) (-y) = -X.zip Y x y := by
  rw [zip, zip, map_neg, map_neg, neg_add]

theorem zip_sub (x x' y y' : C.El) :
    X.zip Y (x-x') (y-y') = X.zip Y x y - X.zip Y x' y' := by
  simp only [sub_eq_add_neg, zip_add, zip_neg]

@[simp] theorem fst_inl_apply (x : C.El) :
    X.fst Y (X.inl Y x) = X.id x := by
  rw [← zip_zero_right, fst_zip]

@[simp] theorem fst_inl : X.fst Y ⊚ X.inl Y = X.id :=
  Arr.ext rfl rfl (fst_inl_apply X Y)

@[simp] theorem fst_inr_apply (x : C.El) :
    X.fst Y (X.inr Y x) = 0 := by
  rw [← zip_zero_left, fst_zip, map_zero]

@[simp] theorem fst_inr : X.fst Y ⊚ X.inr Y = Y.zero X :=
  Arr.ext rfl rfl (fst_inr_apply X Y)

@[simp] theorem snd_inl_apply (x : C.El) :
    X.snd Y (X.inl Y x) = 0 := by
  rw [← zip_zero_right, snd_zip, map_zero]

@[simp] theorem snd_inl : X.snd Y ⊚ X.inl Y = X.zero Y :=
  Arr.ext rfl rfl (snd_inl_apply X Y)

@[simp] theorem snd_inr_apply (x : C.El) :
    X.snd Y (X.inr Y x) = Y.id x := by
  rw [← zip_zero_left, snd_zip]

@[simp] theorem snd_inr : X.snd Y ⊚ X.inr Y = Y.id :=
  Arr.ext rfl rfl (snd_inr_apply X Y)

variable {X Y}

theorem unzip (hz : z ∈ (X ⊞ Y).full) : X.zip Y (X.fst Y z) (X.snd Y z) = z := by
  rw [zip_fst_snd, id_apply hz]

theorem exists_zip (hz : z ∈ (X ⊞ Y).full) :
    ∃ x ∈ X.full, ∃ y ∈ Y.full, X.zip Y x y = z :=
  ⟨_, fst_mem .., _, snd_mem .., unzip hz⟩

theorem plus_ext (hx : x ∈ (X ⊞ Y).full) (hy : y ∈ (X ⊞ Y).full)
    (h : X.fst Y x = X.fst Y y) (k : X.snd Y x = X.snd Y y) : x = y :=
  (unzip hx).symm.trans ((congrArg₂ _ h k).trans (unzip hy))

theorem zip_eq_iff (hx : x ∈ X.full) (hy : y ∈ Y.full)
    (hx' : x' ∈ X.full) (hy' : y' ∈ Y.full) :
    X.zip Y x y = X.zip Y x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    constructor
    · simpa only [fst_zip, id_apply hx, id_apply hx'] using congrArg (X.fst Y).run h
    · simpa only [snd_zip, id_apply hy, id_apply hy'] using congrArg (X.snd Y).run h
  · rintro ⟨rfl, rfl⟩; rfl

end Ob

namespace Arr

@[simp] theorem src_pair (f g : C.Arr) : (f.pair g).src = f.src := rfl
@[simp] theorem tgt_pair (f g : C.Arr) : (f.pair g).tgt = f.tgt ⊞ g.tgt := rfl
@[simp] theorem src_copair (f g : C.Arr) : (f.copair g).src = f.src ⊞ g.src := rfl
@[simp] theorem tgt_copair (f g : C.Arr) : (f.copair g).tgt = f.tgt := rfl
@[simp] theorem src_plus (f g : C.Arr) : (f ⊞ g).src = f.src ⊞ g.src := rfl
@[simp] theorem tgt_plus (f g : C.Arr) : (f ⊞ g).tgt = f.tgt ⊞ g.tgt := rfl

theorem On.pair (hf : f :ₒ X ⟶ Y) (hg : g :ₒ X ⟶ Z) :
    f.pair g :ₒ X ⟶ Y ⊞ Z := ⟨hf.src, by rw [tgt_pair, hf.tgt, hg.tgt]⟩

theorem On.copair (hf : f :ₒ X ⟶ Z) (hg : g :ₒ Y ⟶ Z) :
    f.copair g :ₒ X ⊞ Y ⟶ Z := ⟨by simp [hf.src, hg.src], hf.tgt⟩

theorem On.plus {W : C.Ob} (hf : f :ₒ X ⟶ Z) (hg : g :ₒ Y ⟶ W) :
    f ⊞ g :ₒ X ⊞ Y ⟶ Z ⊞ W := by simp [hf.src, hg.src, hf.tgt, hg.tgt]

theorem pair_apply' (f g : C.Arr) (x : C.El) :
    f.pair g x = f.tgt.zip g.tgt (f x) (g (f.src.id x)) := by
  unfold zip
  exact congrArg (_ + ·) (id_apply_apply (f := f.tgt.inr g.tgt) rfl _)

theorem pair_apply (h : f.src = g.src) (x : C.El) :
    f.pair g x = f.tgt.zip g.tgt (f x) (g x) := by
  rw [pair_apply', apply_id h.symm]

theorem On.pair_apply (hf : f :ₒ X ⟶ Y) (hg : g :ₒ X ⟶ Z) (x : C.El) :
    f.pair g x = Y.zip Z (f x) (g x) := by
  rw [Arr.pair_apply (hf.src.trans hg.src.symm), hf.tgt, hg.tgt]

theorem copair_apply' (f g : C.Arr) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + f.tgt.id (g (f.src.snd g.src z)) :=
  congrArg (fun t => _ + f.tgt.id (g t)) (apply_id (f := f.src.snd g.src) rfl z)

theorem copair_apply (h : f.tgt = g.tgt) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + g (f.src.snd g.src z) := by
  rw [copair_apply', id_apply_apply h.symm]

@[simp] theorem copair_zip (hf : f.src = X) (hg : g.src = Y) (h : f.tgt = g.tgt)
    (x y : C.El) : f.copair g (X.zip Y x y) = f x + g y := by
  rw [copair_apply h, hf, hg, fst_zip, snd_zip, apply_id hf, apply_id hg]

theorem plus_apply (f g : C.Arr) (z : C.El) :
    (f ⊞ g) z = f.tgt.zip g.tgt (f (f.src.fst g.src z)) (g (f.src.snd g.src z)) :=
  pair_apply (f := f ⊚ f.src.fst g.src) (g := g ⊚ f.src.snd g.src) rfl _

@[simp] theorem plus_zip (hf : f.src = X) (hg : g.src = Y) (x y : C.El) :
    (f ⊞ g) (X.zip Y x y) = f.tgt.zip g.tgt (f x) (g y) := by
  rw [plus_apply, hf, hg, fst_zip, snd_zip, apply_id hf, apply_id hg]

theorem On.plus_zip {W : C.Ob} (hf : f :ₒ X ⟶ Z) (hg : g :ₒ Y ⟶ W) (x y : C.El) :
    (f ⊞ g) (X.zip Y x y) = Z.zip W (f x) (g y) := by
  rw [Arr.plus_zip hf.src hg.src, hf.tgt, hg.tgt]

@[simp] theorem fst_comp_pair_apply (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.fst Y (f.pair g x) = f x := by
  subst X Y
  simp [pair_apply']

@[simp] theorem fst_comp_pair (hf : f.tgt = X) (hg : g.tgt = Y) :
    X.fst Y ⊚ f.pair g = f :=
  Arr.ext rfl hf.symm (fst_comp_pair_apply hf hg)

@[simp] theorem copair_inl_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    f.copair g (X.inl Y x) = f x := by
  subst X Y
  simp [copair_apply']

@[simp] theorem copair_inl (hf : f.src = X) (hg : g.src = Y) :
    f.copair g ⊚ X.inl Y = f :=
  Arr.ext hf.symm rfl (copair_inl_apply hf hg)

@[simp] theorem fst_plus_apply (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.fst Y ((f ⊞ g) x) = f (f.src.fst g.src x) := by
  subst X Y
  simp [plus_apply]

@[simp] theorem fst_plus (hf : f.tgt = X) (hg : g.tgt = Y) :
    X.fst Y ⊚ (f ⊞ g) = f ⊚ f.src.fst g.src :=
  Arr.ext rfl hf.symm (fst_plus_apply hf hg)

@[simp] theorem plus_inl_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    (f ⊞ g) (X.inl Y x) = f.tgt.inl g.tgt (f x) := by
  subst X Y
  simp [plus_apply]

@[simp] theorem plus_inl (hf : f.src = X) (hg : g.src = Y) :
    (f ⊞ g) ⊚ X.inl Y = f.tgt.inl g.tgt ⊚ f :=
  Arr.ext hf.symm rfl (plus_inl_apply hf hg)

@[simp] theorem snd_comp_pair_apply (hf : f.tgt = X) (hg : g.tgt = Y)
    (h : f.src = g.src) (x : C.El) :
    X.snd Y (f.pair g x) = g x := by
  subst X Y
  simp [pair_apply h]

@[simp] theorem snd_comp_pair (hf : f.tgt = X) (hg : g.tgt = Y)
    (h : f.src = g.src) :
    X.snd Y ⊚ f.pair g = g :=
  Arr.ext h hg.symm (snd_comp_pair_apply hf hg h)

@[simp] theorem copair_inr_apply (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) (x : C.El) :
    f.copair g (X.inr Y x) = g x := by
  subst X Y
  simp [copair_apply h]

@[simp] theorem copair_inr (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) :
    f.copair g ⊚ X.inr Y = g :=
  Arr.ext hg.symm h (copair_inr_apply hf hg h)

@[simp] theorem snd_plus_apply (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.snd Y ((f ⊞ g) x) = g (f.src.snd g.src x) := by
  subst X Y
  simp [plus_apply]

@[simp] theorem snd_plus (hf : f.tgt = X) (hg : g.tgt = Y) :
    X.snd Y ⊚ (f ⊞ g) = g ⊚ f.src.snd g.src :=
  Arr.ext rfl hg.symm (snd_plus_apply hf hg)

@[simp] theorem plus_inr_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    (f ⊞ g) (X.inr Y x) = f.tgt.inr g.tgt (g x) := by
  subst X Y
  simp [plus_apply]

@[simp] theorem plus_inr (hf : f.src = X) (hg : g.src = Y) :
    (f ⊞ g) ⊚ X.inr Y = f.tgt.inr g.tgt ⊚ g :=
  Arr.ext hg.symm rfl (plus_inr_apply hf hg)

@[simp] theorem pair_fst_snd_id (X Y : C.Ob) : (X.fst Y).pair (X.snd Y) = (X ⊞ Y).id := by
  refine Arr.ext rfl rfl ?_
  intro z
  rw [pair_apply, tgt_fst, tgt_snd, zip_fst_snd]
  rfl

@[simp] theorem copair_inl_inr (X Y : C.Ob) : (X.inl Y).copair (X.inr Y) = (X ⊞ Y).id := by
  refine Arr.ext rfl rfl ?_
  intro z
  rw [copair_apply]
  · exact zip_fst_snd ..
  · rfl

theorem inl_fst_add_inr_snd (X Y : C.Ob) :
    X.inl Y ⊚ X.fst Y + X.inr Y ⊚ X.snd Y = (X ⊞ Y).id :=
  pair_fst_snd_id X Y

@[simp] theorem id_plus_id (X Y : C.Ob) : X.id ⊞ Y.id = (X ⊞ Y).id := by
  refine Arr.ext rfl rfl ?_
  simp [plus_apply]

theorem pair_comp (h : f.src = g.src) (a : C.Arr) :
    f.pair g ⊚ a = (f ⊚ a).pair (g ⊚ a) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, pair_apply h, pair_apply] <;> rfl

theorem comp_copair (a : C.Arr) (h : f.tgt = g.tgt) :
    a ⊚ f.copair g = (a ⊚ f).copair (a ⊚ g) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, copair_apply h, copair_apply, map_add] <;> rfl

@[simp] theorem plus_pair (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (f ⊞ g) ⊚ a.pair b = (f ⊚ a).pair (g ⊚ b) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, pair_apply', pair_apply', plus_zip ha.symm hb.symm]
  rfl

@[simp] theorem copair_plus (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    f.copair g ⊚ (a ⊞ b) = (f ⊚ a).copair (g ⊚ b) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, copair_apply', copair_apply',
    fst_plus_apply ha hb, snd_plus_apply ha hb]
  rfl

@[simp] theorem plus_comp_plus (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (f ⊞ g) ⊚ (a ⊞ b) = (f ⊚ a) ⊞ (g ⊚ b) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, plus_apply (f ⊚ a), plus_apply a, plus_zip ha.symm hb.symm]
  rfl

theorem copair_pair (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    f.copair g ⊚ a.pair b = f ⊚ a + g ⊚ b := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, copair_apply', pair_apply', ha, hb, fst_zip, snd_zip,
    apply_id rfl, apply_id rfl]
  rfl

@[simp] theorem pair_eta (h : f.tgt = X ⊞ Y) :
    (X.fst Y ⊚ f).pair (X.snd Y ⊚ f) = f := by
  rw [← pair_comp, pair_fst_snd_id, id_comp h]
  rfl

@[simp] theorem copair_eta (h : f.src = X ⊞ Y) :
    (f ⊚ X.inl Y).copair (f ⊚ X.inr Y) = f := by
  rw [← comp_copair, copair_inl_inr, comp_id h]
  rfl

theorem tgt_plus_ext (hf : f.tgt = X ⊞ Y) (hg : g.tgt = X ⊞ Y)
    (h : X.fst Y ⊚ f = X.fst Y ⊚ g) (k : X.snd Y ⊚ f = X.snd Y ⊚ g) : f = g :=
  (pair_eta hf).symm.trans ((congrArg₂ _ h k).trans (pair_eta hg))

theorem src_plus_ext (hf : f.src = X ⊞ Y) (hg : g.src = X ⊞ Y)
    (h : f ⊚ X.inl Y = g ⊚ X.inl Y) (k : f ⊚ X.inr Y = g ⊚ X.inr Y) : f = g :=
  (copair_eta hf).symm.trans ((congrArg₂ _ h k).trans (copair_eta hg))

theorem plus_eq_pair (f g : C.Arr) :
    f ⊞ g = (f ⊚ f.src.fst g.src).pair (g ⊚ f.src.snd g.src) := rfl

theorem plus_eq_copair (f g : C.Arr) :
    f ⊞ g = (f.tgt.inl g.tgt ⊚ f).copair (f.tgt.inr g.tgt ⊚ g) := rfl

theorem pair_zero_right (f : C.Arr) (X Y : C.Ob) :
    f.pair (X.zero Y) = f.tgt.inl Y ⊚ f := by
  refine Arr.ext rfl rfl ?_
  simp [pair_apply']

theorem pair_zero_left (Y : C.Ob) (h : f.src = X) :
    (X.zero Y).pair f = Y.inr f.tgt ⊚ f := by
  refine Arr.ext h.symm rfl ?_
  simp [pair_apply', h]

theorem copair_zero_right (f : C.Arr) (X Y : C.Ob) :
    f.copair (X.zero Y) = f ⊚ f.src.fst X := by
  refine Arr.ext rfl rfl ?_
  simp [copair_apply']

theorem copair_zero_left (X : C.Ob) (h : f.tgt = Y) :
    (X.zero Y).copair f = f ⊚ X.snd f.src := by
  refine Arr.ext rfl h.symm ?_
  simp [copair_apply', h]

@[simp] theorem pair_zero_zero (X Y Z W : C.Ob) :
    (X.zero Y).pair (Z.zero W) = X.zero (Y ⊞ W) := by simp [pair_zero_right]

@[simp] theorem copair_zero_zero (X Y Z W : C.Ob) :
    (X.zero Y).copair (Z.zero W) = (X ⊞ Z).zero Y := by simp [copair_zero_right]

@[simp] theorem zero_plus_zero (X Y Z W : C.Ob) :
    X.zero Y ⊞ Z.zero W = (X ⊞ Z).zero (Y ⊞ W) := by simp [plus_eq_pair]

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
