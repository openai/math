module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection

/-!
# Transporting tensor structure

Given a fully faithful total map from C to a tensor sheet D, a
monoid on C object labels, and coherent splitting isomorphisms
(`Splits`), we equip C with tensor structure, and the map with
symmetric monoidal structure with exactly the prescribed unit and split.
Also works when only faithful if the tensor products of arrows
and swaps in D can be lifted.

Use `s.liftTensor` and `s.liftSym`, then transfer further properties
along the symmetric map. When the object mapping is multiplicative,
can use `F.strictSplits`.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Ob Arr
variable {C D : Sheet} [Monoid C.Ob] [D.Tensor]

namespace Splits
variable {F : C.Map D} (s : Splits F.Dom F.ob)

/-- Hypothesis for lifting in the non-full case. -/
class Liftable : Prop where
  mul (f g : C.Arr) :
    ∃ h, (h :ₒ f.src * g.src ⟶ f.tgt * g.tgt) ∧
      F.arr h =
        (s.split f.tgt g.tgt).inv ⊚ F.arr f * F.arr g ⊚ s.split f.src g.src
  swap (X Y : C.Ob) :
    ∃ h, (h :ₒ X * Y ⟶ Y * X) ∧
      F.arr h =
        (s.split Y X).inv ⊚ (F.ob X).swap (F.ob Y) ⊚ s.split X Y

instance [F.Total] [F.Full] : s.Liftable where
  mul _ _ := F.arr_surj (by wt) (by wt) (by wt)
  swap _ _ := F.arr_surj (by wt) (by wt) (by wt)

@[no_expose] def mulArr (f g : C.Arr) : C.Arr :=
  F.liftArr (f.src * g.src) (f.tgt * g.tgt)
    ((s.split f.tgt g.tgt).inv ⊚ F.arr f * F.arr g ⊚ s.split f.src g.src)

@[no_expose] def swapArr (X Y : C.Ob) : C.Arr :=
  F.liftArr (X * Y) (Y * X)
    ((s.split Y X).inv ⊚ (F.ob X).swap (F.ob Y) ⊚ s.split X Y)

@[wt] theorem src_mulArr (f g : C.Arr) : (s.mulArr f g).src = f.src * g.src :=
  F.src_liftArr ..
@[wt] theorem tgt_mulArr (f g : C.Arr) : (s.mulArr f g).tgt = f.tgt * g.tgt :=
  F.tgt_liftArr ..
@[wt] theorem src_swapArr (X Y : C.Ob) : (s.swapArr X Y).src = X * Y :=
  F.src_liftArr ..
@[wt] theorem tgt_swapArr (X Y : C.Ob) : (s.swapArr X Y).tgt = Y * X :=
  F.tgt_liftArr ..

variable [F.Total] [s.Liftable]

theorem natural_mulArr (f g : C.Arr) :
    F.arr f * F.arr g ⊚ s.split f.src g.src = s.split f.tgt g.tgt ⊚ F.arr (s.mulArr f g) := by
  rwₒ [mulArr, F.arr_liftArr_of_exists (Liftable.mul (s := s) f g),
    ← comp_assoc, Iso.comp_inv, id_comp]

theorem natural_swapArr (X Y : C.Ob) :
    (F.ob X).swap (F.ob Y) ⊚ s.split X Y = s.split Y X ⊚ F.arr (s.swapArr X Y) := by
  rwₒ [swapArr, F.arr_liftArr_of_exists (Liftable.swap (s := s) X Y),
    ← comp_assoc, Iso.comp_inv, id_comp]

theorem arr_mulArr (l m n p : F.Link) {f g : C.Arr}
    (hf : f :ₒ l.src ⟶ n.src) (hg : g :ₒ m.src ⟶ p.src) :
    (s.mul l m).arr (s.mul n p) (s.mulArr f g) = l.arr n f * m.arr p g := by
  rwₒ [s.arr_mul_iff, ← hf.src, ← hf.tgt, ← hg.src, ← hg.tgt, natural_mulArr]

theorem arr_swapArr (l m : F.Link) {X Y} (h : X = l.src) (k : Y = m.src) :
    (s.mul l m).arr (s.mul m l) (s.swapArr X Y) = l.tgt.swap m.tgt := by
  rwₒ [h, k, s.arr_swap_iff, natural_swapArr]

variable [F.Faithful]

theorem mulArr_assoc (f g h : C.Arr) :
    s.mulArr (s.mulArr f g) h = s.mulArr f (s.mulArr g h) := by
  rwₒ [← Link.arr_inj
    (s.mul (s.mul (F.link f.src) (F.link g.src)) (F.link h.src))
    (s.mul (s.mul (F.link f.tgt) (F.link g.tgt)) (F.link h.tgt)),
    arr_mulArr, arr_mulArr, s.mul_assoc, s.mul_assoc, arr_mulArr, arr_mulArr, _root_.mul_assoc]

@[instance_reducible] def liftTensor : C.Tensor where
  arrMonoid := {
    mul := s.mulArr
    one := (1 : C.Ob).id
    mul_assoc := s.mulArr_assoc
    one_mul f := by
      change s.mulArr (1 : C.Ob).id f = f
      rwₒ [← Link.arr_inj (s.mul s.one (F.link f.src)) (s.mul s.one (F.link f.tgt)),
        arr_mulArr, Link.arr_id_of, tgt_one, id_one, _root_.one_mul, s.one_mul, s.one_mul]
    mul_one f := by
      change s.mulArr f (1 : C.Ob).id = f
      rwₒ [← Link.arr_inj (s.mul (F.link f.src) s.one) (s.mul (F.link f.tgt) s.one),
        arr_mulArr, Link.arr_id_of, tgt_one, id_one, _root_.mul_one, s.mul_one, s.mul_one]
  }
  braid := s.swapArr
  src_mul := s.src_mulArr
  tgt_mul := s.tgt_mulArr
  id_one := rfl
  id_mul X Y := by
    change _ = s.mulArr X.id Y.id
    rwₒ [← Link.arr_inj (s.mul (F.link X) (F.link Y)) (s.mul (F.link X) (F.link Y)),
      Link.arr_id_of, arr_mulArr, Link.arr_id_of, Link.arr_id_of, tgt_mul, id_mul]
  comp_mul_comp {f g h k} _ _ := by
    change s.mulArr (f ⊚ g) (h ⊚ k) = s.mulArr f h ⊚ s.mulArr g k
    rwₒ [← Link.arr_inj (s.mul (F.link g.src) (F.link k.src))
      (s.mul (F.link f.tgt) (F.link h.tgt)),
      Link.arr_comp _ (s.mul (F.link f.src) (F.link h.src)),
      arr_mulArr, arr_mulArr, arr_mulArr, Link.arr_comp _ (F.link f.src),
      Link.arr_comp _ (F.link h.src), comp_mul_comp]
  add_mul {f g} _ h := by
    change s.mulArr (f + g) h = s.mulArr f h + s.mulArr g h
    rwₒ [← Link.arr_inj (s.mul (F.link g.src) (F.link h.src))
      (s.mul (F.link g.tgt) (F.link h.tgt)),
      Link.arr_add, arr_mulArr, arr_mulArr, arr_mulArr, Link.arr_add, add_mul_arr]
  braid_on _ _ := by wt
  braid_braid X Y := by
    rwₒ [← Link.arr_inj (s.mul (F.link Y) (F.link X)) (s.mul (F.link Y) (F.link X)),
      Link.arr_comp _ (s.mul (F.link X) (F.link Y)),
      arr_swapArr, arr_swapArr, Link.arr_id_of, swap_swap, tgt_mul]
  braid_nat f g := by
    change s.swapArr _ _ ⊚ s.mulArr f g = s.mulArr g f ⊚ s.swapArr _ _
    rwₒ [← Link.arr_inj (s.mul (F.link f.src) (F.link g.src))
      (s.mul (F.link g.tgt) (F.link f.tgt)),
      Link.arr_comp _ (s.mul (F.link f.tgt) (F.link g.tgt)),
      Link.arr_comp _ (s.mul (F.link g.src) (F.link f.src)),
      arr_swapArr, arr_swapArr, arr_mulArr, arr_mulArr,
      swap_nat_of_tgt, Link.src_arr, Link.src_arr]
  braid_mul X Y Z := by
    change _ = s.mulArr (s.swapArr X Z) Y.id ⊚ s.mulArr X.id (s.swapArr Y Z)
    rwₒ [← Link.arr_inj (s.mul (s.mul (F.link X) (F.link Y)) (F.link Z))
      (s.mul (F.link Z) (s.mul (F.link X) (F.link Y))),
      arr_swapArr, tgt_mul,
      ← s.mul_assoc,
      Link.arr_comp _ (s.mul (s.mul (F.link X) (F.link Z)) (F.link Y)),
      arr_mulArr, s.mul_assoc, s.mul_assoc, arr_mulArr, arr_swapArr, arr_swapArr,
      Link.arr_id_of, Link.arr_id_of, swap_mul_left]

@[instance_reducible] def liftSym : let := s.liftTensor; F.Sym := by
  let := s.liftTensor
  exact {
    toSplits := s
    natural f g _ _ _ _ := s.natural_mulArr f g
    swap X Y _ _ := s.natural_swapArr X Y
  }

end Splits

section
variable (F : C.Map D) [F.Total]
    (one : F.ob 1 = 1)
    (mul : ∀ X Y, F.ob (X * Y) = F.ob X * F.ob Y)

def strictSplits (one : F.ob 1 = 1) (mul : ∀ X Y, F.ob (X * Y) = F.ob X * F.ob Y) :
    Splits F.Dom F.ob where
  dom_one := by wt
  dom_mul _ _ := by wt
  unit := 1
  split X Y := (F.ob X * F.ob Y).id
  unit_on := by wt
  split_on _ _ := by wt
  unit_iso := by wt
  split_iso _ _ _ _ := by wt
  split_one_mul _ _ := by simp [one]
  split_mul_one _ _ := by simp [one]
  split_assoc _ _ _ _ _ _ := by simp [mul, ← id_mul, mul_assoc]

theorem strictSplits_liftable
    (a : ∀ f g : C.Arr, ∃ h, (h :ₒ f.src * g.src ⟶ f.tgt * g.tgt) ∧ F.arr h = F.arr f * F.arr g)
    (b : ∀ X Y, ∃ h, (h :ₒ X * Y ⟶ Y * X) ∧ F.arr h = (F.ob X).swap (F.ob Y)) :
    (F.strictSplits one mul).Liftable := by
  have inv_id (Z : D.Ob) : Z.id.inv = Z.id :=
    (iso_id Z).inv_eq_of_right rfl (by simp)
  constructor
  · intro f g; simpa [strictSplits, inv_id] using a f g
  · intro X Y; simpa [strictSplits, inv_id] using b X Y

theorem strictSplits_strictMul [F.Faithful] [(F.strictSplits one mul).Liftable] :
    letI := (F.strictSplits one mul).liftTensor
    let := (F.strictSplits one mul).liftSym
    F.StrictMul :=
  let := (F.strictSplits one mul).liftTensor
  let := (F.strictSplits one mul).liftSym
  ⟨rfl, fun _ _ _ _ => rfl⟩

end

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
