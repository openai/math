module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

/-!
# Renderings: generic fibers of carpet realizations

A `Render` gives an interpretation of each symbol, identified up to iso.
Using `Link`s carrying such identifications we get strict formulas (no
global strict choice assumed).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio}

structure Render (P : Carpet S) (G : Sheet) [G.Tensor] [G.Rectangle] [G.Length] where
  Link : S.Obj → Type 1
  ob {A} : Link A → G.Ob
  arr {A B} : Link A → Link B → S.Hom A B → G.Arr
  cut {A} : Link A → P.Cut A → G.Cut

  pick (A) : Link A
  zero : Link S.zero
  one : Link 1
  plus {A B} : Link A → Link B → Link (S.plus A B)
  mul {A B} : Link A → Link B → Link (A * B)

  ob_zero : ob zero = 0
  ob_one : ob one = 1
  ob_plus {A B} (l : Link A) (m : Link B) : ob (plus l m) = ob l ⊞ ob m
  ob_mul {A B} (l : Link A) (m : Link B) : ob (mul l m) = ob l * ob m
  ext_link {A} {l m : Link A} : arr l m (S.id A) = (ob l).id → l = m
  lift_iso {A} (l : Link A) (g : G.Arr) :
    g.Iso → g.src = ob l → ∃ m, arr l m (S.id A) = g

  arr_on {A B} (l : Link A) (m : Link B) (f) :
    arr l m f :ₒ ob l ⟶ ob m
  arr_id {A} (l : Link A) : arr l l (S.id A) = (ob l).id
  arr_comp {A B C} (m : Link B) (l : Link A) (n : Link C)
      (g : S.Hom B C) (f : S.Hom A B) :
    arr l n (S.comp g f) = arr m n g ⊚ arr l m f
  arr_add {A B} (l : Link A) (m : Link B) (f g) :
    arr l m (f + g) = arr l m f + arr l m g
  arr_inl {A B} (l : Link A) (m : Link B) :
    arr l (plus l m) (S.inl A B) = (ob l).inl (ob m)
  arr_inr {A B} (l : Link A) (m : Link B) :
    arr m (plus l m) (S.inr A B) = (ob l).inr (ob m)
  arr_tensor {A B C D} (l : Link A) (m : Link B) (n : Link C) (p : Link D) (f g) :
    arr (mul l m) (mul n p) (S.tensor f g) = arr l n f * arr m p g
  arr_braid {A B} (l : Link A) (m : Link B) :
    arr (mul l m) (mul m l) (S.braid A B) = (ob l).swap (ob m)
  coherence_one_mul {A} (l : Link A) :
    arr (mul one l) l (S.transport (one_mul A)) = (ob l).id
  coherence_mul_one {A} (l : Link A) :
    arr (mul l one) l (S.transport (mul_one A)) = (ob l).id
  coherence_mul_assoc {A B C} (l : Link A) (m : Link B) (n : Link C) :
    arr (mul (mul l m) n) (mul l (mul m n)) (S.transport (mul_assoc A B C)) =
      (ob l * ob m * ob n).id

  cut_top {A} (l : Link A) : cut l ⊤ = (ob l).full
  cut_le_cut {A} (l : Link A) (x y) : cut l x ≤ cut l y ↔ x ≤ y
  cut_surj {A} (l : Link A) {u} : u ≤ (ob l).full → ∃ x, cut l x = u
  len_cut {A} (l : Link A) (x) : len (cut l x) = len x
  cut_map {A B} (l : Link A) (m : Link B) (f : S.Hom A B) (x) :
    cut m (P.map f x) = (arr l m f).map (cut l x)
  cut_box {A B} (l : Link A) (m : Link B) (x y) :
    cut (mul l m) (P.box x y) = cut l x * cut m y

end OAI.NumberTheory.BSD.RADCOM.Carpet
