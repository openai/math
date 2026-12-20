module

public import OAI.NumberTheory.BSD.Cat.FunDefs
public import OAI.NumberTheory.BSD.AG.Marks.Core

/-!
# Voice and Duet: data

For diagonal-width pencil systems. A Voice is a univariate action on a
fixed family. A Duet is a system of two actions on a bivariate family.

Data here is raw (over all rational weights, all `MarkVal`). Validity
will be a separate predicate, only asserting properties on a specified
domain and for section inputs of corresponding degree.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C07

variable {C D : Stage}

/-- Raw univariate action on a fixed family. -/
@[ext] structure Voice (X : ℚ → C.Obj) where
  op (d d' : ℚ) : MarkVal → (X d ⟶ₒ X d')

namespace Voice

variable {X Y : ℚ → C.Obj}

instance : Zero (Voice X) where
  zero := ⟨fun _ _ _ => 0⟩

@[simp] theorem zero_op (d d') (p) : (0 : Voice X).op d d' p = 0 := rfl

variable (v : Voice X)

def shift (s : ℚ) : Voice (fun d => X (d + s)) where
  op d d' := v.op (d + s) (d' + s)

@[simp] theorem shift_op (s d d') (p) :
    (v.shift s).op d d' p = v.op (d + s) (d' + s) p := rfl

def push (F : AddFun C D) : Voice (fun d => F.obj (X d)) where
  op d d' p := F.map (v.op d d' p)

@[simp] theorem push_op (F : AddFun C D) (d d') (p) :
    (v.push F).op d d' p = F.map (v.op d d' p) := rfl

def changeObj (e : ∀ d, X d ≅ₒ Y d) : Voice Y where
  op d d' p := (e d').hom.comp ((v.op d d' p).comp (e d).symm.hom)

theorem changeObj_op (e : ∀ d, X d ≅ₒ Y d) (d d') (p) :
    (v.changeObj e).op d d' p = (e d').hom.comp ((v.op d d' p).comp (e d).symm.hom) := rfl

end Voice

/-- Raw bivariate actions on a fixed family. -/
@[ext] structure Duet (X : ℚ → ℚ → C.Obj) where
  a (e : ℚ) : Voice (fun d => X d e)
  b (d : ℚ) : Voice (fun e => X d e)

namespace Duet

variable {X Y : ℚ → ℚ → C.Obj} (u : Duet X)

instance : Zero (Duet X) where
  zero := ⟨fun _ => 0, fun _ => 0⟩

@[simp] theorem zero_a (e) : (0 : Duet X).a e = 0 := rfl
@[simp] theorem zero_b (d) : (0 : Duet X).b d = 0 := rfl

def swap : Duet (fun e d => X d e) := ⟨u.b, u.a⟩

@[simp] theorem swap_a (d) : u.swap.a d = u.b d := rfl
@[simp] theorem swap_b (e) : u.swap.b e = u.a e := rfl
@[simp] theorem swap_swap : u.swap.swap = u := rfl

def push (F : AddFun C D) : Duet (fun d e => F.obj (X d e)) where
  a e := (u.a e).push F
  b d := (u.b d).push F

@[simp] theorem push_a (F : AddFun C D) (e) : (u.push F).a e = (u.a e).push F := rfl
@[simp] theorem push_b (F : AddFun C D) (d) : (u.push F).b d = (u.b d).push F := rfl

end Duet
end OAI.NumberTheory.BSD.C07
