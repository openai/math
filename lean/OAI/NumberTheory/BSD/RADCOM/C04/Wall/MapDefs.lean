module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Mark
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# Mapping wall and marker systems

Raw data of the image under a functor. Includes tensoring with an object.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {C C' : Sheet}

namespace WallRep

variable {J : Type} (W : WallRep C J) (F : C.Map C')

def map : WallRep C' J where
  X A := F.ob (W.X A)
  d p A := F.arr (W.d p A)

@[simp] theorem map_X (A) : (W.map F).X A = F.ob (W.X A) := rfl

@[simp] theorem map_d (p A) : (W.map F).d p A = F.arr (W.d p A) := rfl

theorem map_into (p A) : (W.map F).into p A = F.arr (W.into p A) := rfl

theorem map_shift (B) : (W.shift B).map F = (W.map F).shift B := rfl

/-- Objects are in the domain of definition of the functor. -/
def InDom (D : WallDom) : Prop := ∀ ⦃A⦄, D.Valid A → F.Dom (W.X A)

variable [C.Tensor] (x : C.Ob)

abbrev tensorLeft : WallRep C J := W.map x.tensorLeft
abbrev tensorRight : WallRep C J := W.map x.tensorRight

@[simp] theorem tensorLeft_X (A) : (W.tensorLeft x).X A = x * W.X A := rfl

@[simp] theorem tensorRight_X (A) : (W.tensorRight x).X A = W.X A * x := rfl

@[simp] theorem tensorLeft_d (p A) : (W.tensorLeft x).d p A = x.id * W.d p A := rfl

@[simp] theorem tensorRight_d (p A) : (W.tensorRight x).d p A = W.d p A * x.id := rfl

end WallRep

namespace MarkMap

variable {T : Tower} (m : MarkMap T C) (F : C.Map C')

def map : MarkMap T C' := fun H A s => F.arr (m H A s)

@[simp] theorem map_apply (H A s) : m.map F H A s = F.arr (m H A s) := rfl

theorem map_shift (B) : (m.shift B).map F = (m.map F).shift B := rfl

variable [C.Tensor] (x : C.Ob)

abbrev tensorLeft : MarkMap T C := m.map x.tensorLeft
abbrev tensorRight : MarkMap T C := m.map x.tensorRight

@[simp] theorem tensorLeft_apply (H A s) : m.tensorLeft x H A s = x.id * m H A s := rfl

@[simp] theorem tensorRight_apply (H A s) : m.tensorRight x H A s = m H A s * x.id := rfl

end MarkMap

end OAI.NumberTheory.BSD.RADCOM
