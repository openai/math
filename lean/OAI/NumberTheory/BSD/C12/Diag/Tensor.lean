module

public import OAI.NumberTheory.BSD.C12.Diag.Core
public import OAI.NumberTheory.BSD.C08.Ext.SyncTensor
public import OAI.NumberTheory.BSD.C06.Decor.Tensor
public import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN
import OAI.NumberTheory.BSD.C03.Form.TensorMaps
import OAI.NumberTheory.BSD.C03.Form.LatTensor

/-!
# Tensor structure on diagrams

Here just the operations on objects. The calculus is developed later.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Deck.Screen
open AC

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
variable {X Y : s.B.G.Obj}
variable {a b c : I → ℝ}

namespace Rep
variable (r : s.Rep f X) (t : s.Rep f Y)

@[implicit_reducible] def tens : s.Rep f (X ⊗ₒ Y) where
  amb i := r.amb i ⊗ᵦ t.amb i
  val i z := r.val i z ⊗ᵦ t.val i z
  base i z := ((r.base i z).bundle ⊗ᵦ (t.base i z).bundle).raw
  pose i z := (r.pose i z).tens (t.pose i z)
  out z := (r.bundle z ⊗ᵦ t.bundle z).raw
  link z := (r.link z).tens (t.link z)
  sync := r.sync.tens t.sync

theorem tens_bundle (z) : (r.tens t).bundle z = r.bundle z ⊗ᵦ t.bundle z := rfl

@[simp] theorem tens_form (z) : (r.tens t).form z = (r.form z).tens (t.form z) :=
  Bundle.tens_form ..

theorem rotate_tens (z) : (r.tens t).rotate z = (r.rotate z).tens (t.rotate z) := rfl

variable {r t}

theorem Valid.tens (hr : r.Valid a) (ht : t.Valid b) : (r.tens t).Valid (a + b) where
  shift hf i z := by
    change (r.val i z ⊗ᵦ t.val i z).form =
      D.v.shift _ ((r.base i z).bundle ⊗ᵦ (t.base i z).bundle).form
    rw [Pi.add_apply, add_mul, Bundle.tens_form, Bundle.tens_form,
      D.v.shift_tens_add, hr.shift hf, ht.shift hf]

theorem Valid.tensAs (hr : r.Valid a) (ht : t.Valid b) (e : a + b = c) :
    (r.tens t).Valid c := e ▸ hr.tens ht

end Rep

section
variable (s f)

@[implicit_reducible] def unit : s.Rep f s.B.G.unit :=
  s.plain f s.tr.unit (fun _ => D.A.neutral_unit)

theorem unit_bundle (z) : (s.unit f).bundle z = s.B.unit := rfl

@[simp] theorem unit_form (z) : (s.unit f).form z = s.B.unit.form := rfl

@[simp] theorem rotate_unit (z) : (s.unit f).rotate z = s.unit f := rfl

theorem valid_unit : (s.unit f).Valid 0 := s.valid_plain ..

def unitMark : (s.decor f 0).Mark s.B.G.unit := (s.valid_unit f).mark

end

def tensorRaw (e : a + b = c) (x : (s.decor f a).Raw X) (y : (s.decor f b).Raw Y) :
    (s.decor f c).Raw (X ⊗ₒ Y) :=
  (Rep.Valid.tensAs x.property y.property e).raw

variable (s f) in
def tensorAs (e : a + b = c) :
    (s.decor f a).Tensor (s.decor f b) (s.decor f c) :=
  .ofRaw (tensorRaw e)

abbrev tensor (s : D.Screen I) (f : Facet) (a b : I → ℝ) :
    (s.decor f a).Tensor (s.decor f b) (s.decor f (a + b)) :=
  s.tensorAs f rfl

theorem tensorAs_eq (e : a + b = c)
    (x : (s.decor f a).Mark X) (y : (s.decor f b).Mark Y) :
    (s.tensorAs f e).map x y = (x.rep_valid.tensAs y.rep_valid e).mark := rfl

end OAI.NumberTheory.BSD.Deck.Screen
