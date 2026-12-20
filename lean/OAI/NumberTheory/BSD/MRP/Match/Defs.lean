module

public import OAI.NumberTheory.BSD.MRP.Join
public import OAI.NumberTheory.BSD.MRP.Mux
public import OAI.NumberTheory.BSD.Cat.Conj
public import OAI.NumberTheory.BSD.Cat.NEnd
public import OAI.NumberTheory.BSD.C08.Slot.JointDefs

/-!
# Matched pair actions

For each family of endomorphisms indexed by position pairs, we assemble
the action on the tensor product of the bank's positions, for any matching.
Then in combination with a sector register, we can apply this action for
a matching depending on the sector.

We use slots to formulate the single-pair actions on the common tensor
product. The key (downstream) fact is that, on matching, these slots are
also the individual slots in the tensor presentation induced by that matching.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.MRP

open ShaFiniteness Stage Obj Equiv

variable {C : Stage} [C.Tensor] {ι : Type} [Finite ι]

namespace Bank
variable (B : Bank C ι)

/-- Slot for a left position. -/
def leftSlot (i : ι) : Slot (B.left i) B.obj :=
  (Slot.left _ _).comp (Slot.single B.left i)

/-- Slot for a right position. -/
def rightSlot (j : ι) : Slot (B.right j) B.obj :=
  (Slot.right _ _).comp (Slot.single B.right j)

/-- Slot for a position pair. -/
def pairSlot (i j : ι) : Slot (B.pair i j) B.obj :=
  (Slot.single B.left i).tens (Slot.single B.right j)

/-- Applying on one position pair. -/
def actPair (i j : ι) : B.End →+* B.obj.End :=
  (B.pairSlot i j).end.comp (B.eval i j)

lemma actPair_apply (i j : ι) (f : B.End) :
    B.actPair i j f = (B.pairSlot i j).end (f i j) := rfl

/-- Applying on all matched pairs. -/
def act (π : Perm ι) : B.End →* B.obj.End :=
  (B.join π).conj.toMulEquiv.toMonoidHom.comp <|
    (tensorEnd _).comp (RingHom.pi (fun i => B.eval i (π i))).toMonoidHom

lemma act_apply (π : Perm ι) (f : B.End) :
    B.act π f = (B.join π).conj (Hom.tensor (fun i => f i (π i))) := rfl

variable {S : Type} [Finite S] (X : S → C.Obj) (π : S → Perm ι)

/-- Applying on one pair per sector, with common left position. -/
def actOne (i : ι) : B.End →+* (C.pi X ⊗ₒ B.obj).End :=
  (mux X B.obj).comp (RingHom.pi fun s => B.actPair i (π s i))

lemma actOne_apply (i : ι) (f : B.End) :
    B.actOne X π i f = mux X B.obj (fun s => B.actPair i (π s i) f) := rfl

/-- Applying on all matched pairs per sector. -/
def actAll : B.End →* (C.pi X ⊗ₒ B.obj).End :=
  (mux X B.obj).toMonoidHom.comp (MonoidHom.pi fun s => B.act (π s))

lemma actAll_apply (f : B.End) :
    B.actAll X π f = mux X B.obj (fun s => B.act (π s) f) := rfl

end Bank

variable {B B' : Bank C ι}

/-- Total slot for an enlargement. -/
def Enlarge.total (e : Enlarge B B') : Slot B.obj B'.obj :=
  (Slot.tensor e.left).tens (Slot.tensor e.right)

end OAI.NumberTheory.BSD.MRP
