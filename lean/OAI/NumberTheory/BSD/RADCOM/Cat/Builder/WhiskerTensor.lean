module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WhiskerRects
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.RectTemplate

/-!
# Building the tensor
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet Ob Arr

namespace Whiskering.Lift
variable {C : Sheet} {t : Whiskering C} {w : Wires C} (l : t.Lift w)
variable {X Y Z : C.Ob} {U V W : C.Cut} {f g : C.Arr}

def tensorArr (f g : C.Arr) :=
  (l.L f.tgt).arr g ⊚ (l.R g.src).arr f

@[simp] theorem src_tensorArr (f g) : (l.tensorArr f g).src = t.prod f.src g.src := by
  simp [tensorArr]

@[simp] theorem tgt_tensorArr (f g) : (l.tensorArr f g).tgt = t.prod f.tgt g.tgt := by
  simp [tensorArr]

@[simp] theorem tensorL (X : C.Ob) (g) : l.tensorArr X.id g = (l.L X).arr g := by
  simp [tensorArr, Map.arr_idT]

@[simp] theorem tensorR (f) (Y : C.Ob) : l.tensorArr f Y.id = (l.R Y).arr f := by
  simp [tensorArr, Map.arr_idT]

theorem tensorAssoc (f g h) :
    l.tensorArr (l.tensorArr f g) h = l.tensorArr f (l.tensorArr g h) := by
  rw [tensorArr, tgt_tensorArr]
  conv => rhs; rw [tensorArr, src_tensorArr]
  unfold tensorArr
  rw [l.LL, Map.arr_compT, l.RL, l.RR, Map.arr_compT, comp_assoc]
  all_goals simp

theorem tensorAdd (p : f.Par g) (h) :
    l.tensorArr (f + g) h = l.tensorArr f h + l.tensorArr g h := by
  unfold tensorArr
  rw [tgt_add, Map.arr_addT _ p, comp_add _ (Map.arr_par _ p), p.tgt]

open OAI.NumberTheory.HeckeWeil.AR
variable [C.Length] [C.Ranked] (r : t.RankTest len)
include r

theorem tensorBraid (f g) :
    t.braid f.tgt g.tgt ⊚ l.tensorArr f g =
      l.tensorArr g f ⊚ t.braid f.src g.src := by
  have e := l.inter r g f
  unfold Inter at e
  unfold tensorArr
  rw [← comp_assoc, l.braidL, comp_assoc, l.braidR, ← comp_assoc, e]

theorem tensorComp {h k : C.Arr} (e : g.tgt = f.src) (e' : k.tgt = h.src) :
    l.tensorArr (f ⊚ g) (h ⊚ k) = l.tensorArr f h ⊚ l.tensorArr g k := by
  have i := l.inter r f k
  unfold Inter at i
  unfold tensorArr
  rw [tgt_comp, src_comp, Map.arr_compT _ e', Map.arr_compT _ e, comp_assoc]
  rw [← comp_assoc ((l.L f.tgt).arr k), i, e', e]
  simp only [comp_assoc]

@[instance_reducible]
def tensor : C.Tensor where
  obMonoid := {
    one := t.unit
    mul := t.prod
    one_mul := l.unit_prod
    mul_one := l.prod_unit
    mul_assoc := l.prod_assoc
  }
  arrMonoid := {
    one := t.unit.id
    mul := l.tensorArr
    one_mul f := (l.tensorL _ f).trans (l.unitL f)
    mul_one f := (l.tensorR f _).trans (l.unitR f)
    mul_assoc := l.tensorAssoc
  }
  braid := t.braid
  src_mul := l.src_tensorArr
  tgt_mul := l.tgt_tensorArr
  id_one := rfl
  id_mul X Y := by
    change (t.prod X Y).id = l.tensorArr X.id Y.id
    rw [l.tensorL, Map.arr_idT, l.obL]
  comp_mul_comp := l.tensorComp r
  add_mul := l.tensorAdd
  braid_on := l.braid_on
  braid_braid X Y := l.braid_braid Y X
  braid_nat := l.tensorBraid r
  braid_mul X Y Z := by
    change t.braid (t.prod X Y) Z =
      l.tensorArr (t.braid X Z) Y.id ⊚ l.tensorArr X.id (t.braid Y Z)
    rw [l.tensorR, l.tensorL]; exact l.hex ..

def template : @RectTemplate C (l.tensor r) :=
  let := l.tensor r
  {
    op := l.box
    unit hu := (l.box_full_right hu t.unit).trans (l.unitRcut hu)
    assoc := l.box_assoc
    full X Y := (l.box_full_left X le_rfl).trans (l.fullL X Y)
    sup := l.box_sup r
    map {f g _ _} hu hv := by
      change (l.tensorArr f g).map _ = _
      rw [tensorArr, map_comp, l.mapR_box r hu hv, l.mapL_box r (map_le_full ..) hv]
    swap := l.swap_box
  }

include l
theorem hasExtension : t.HasExtension w := by
  let := l.tensor r
  let := (l.template r).rectangle
  have mul {X Y : C.Ob} {U V} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
      U * V = l.box X Y U V := (l.template r).mul_eq hu hv
  have left (X : C.Ob) {Y : C.Ob} {V} (hv : V ≤ Y.full) :
      X.full * V = (l.L X).cut V := (mul le_rfl hv).trans (l.box_full_left X hv)
  have right {X : C.Ob} {U} (Y : C.Ob) (hu : U ≤ X.full) :
      U * Y.full = (l.R Y).cut U := (mul hu le_rfl).trans (l.box_full_right hu Y)
  refine ⟨l.tensor r, (l.template r).rectangle, ?_, ?_⟩
  · exact {
      inf_mul := fun hu hv hw => by
        rw [mul (inf_le_left.trans hu) hw, mul hu hw, mul hv hw, l.box_inf hu hv]
      comap_mul := fun {f Y _ _} hu hv => by
        rw [mul (comap_le_full ..) hv, mul hu hv, left _ hv,
          show f * Y.id = _ from l.tensorR f Y, l.comap_box (l.slides r f) hu hv]
      exchange := fun hu hv => by rw [right _ hu, left _ hv, mul hu hv]; rfl
    }
  · exact {
      one := rfl
      mul _ _ := rfl
      swap _ _ := rfl
      left X _ wg := (l.tensorL X _).trans (l.arrL X wg)
      right Y wf := (l.tensorR _ Y).trans (l.right Y wf)
      cyl X _ _ hv := (left X hv).trans (l.cutL X hv)
      cylR Y hu := (right Y hu).trans (l.cutR Y hu)
      rect hu hv := (mul hu hv).trans (l.box_eq hu hv)
    }

end Whiskering.Lift

end OAI.NumberTheory.BSD.RADCOM.Builder
