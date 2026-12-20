module

public import OAI.NumberTheory.BSD.C10.Twins.Carrier
public import OAI.NumberTheory.BSD.Cat.Nary
public import OAI.NumberTheory.BSD.Cat.Interchange
public import OAI.NumberTheory.BSD.C11.Word
public import OAI.NumberTheory.BSD.C08.Slot.Defs

/-! Reindex, product and insertion operators of a carrier. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Carrier
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {L M : Stage} [L.Tensor] [M.Tensor] (P : Carrier L M)

def powBraid (I J : Idx) (e : I ≃ J) : P.pow I ≅ₒ P.pow J :=
  tensorEquiv e (fun _ => P.piece)

def braid (I J : Idx) (e : I ≃ J) {E T : L.Obj} (f : E ≅ₒ T) :
    P.cube I E ≅ₒ P.cube J T :=
  (P.powBraid I J e).tens (P.F.mapIso f)

def powBlock (I J : Idx) : P.pow I ⊗ₒ P.pow J ≅ₒ P.pow (I.sum J) :=
  (tensorSum (fun _ : I ⊕ J => P.piece)).symm

def block (I J : Idx) (E T : L.Obj) :
    P.cube I E ⊗ₒ P.cube J T ≅ₒ P.cube (I.sum J) (E ⊗ₒ T) :=
  (interchange (P.pow I) (P.F.obj E) (P.pow J) (P.F.obj T)).trans
    ((P.powBlock I J).tens (P.F.tensIso E T).symm)

def powWeave (I : Idx) (s : C11.Shape I) :
    tensor (fun _ : s.idx => P.pow I) ≅ₒ P.pow (.of s.axis) :=
  (tensorProd (fun _ : s.idx × I => P.piece)).symm.trans
    (P.powBraid (.of (s.idx × I)) (.of s.axis) s.coord.symm)

def weave (I : Idx) (s : C11.Shape I) (E : L.Obj) :
    tensor (fun _ : s.idx => P.cube I E) ≅ₒ
    P.cube (.of s.axis) (tensor (fun _ : s.idx => E)) :=
  (tensorTens (fun _ : s.idx => P.pow I) (fun _ => P.F.obj E)).trans
    ((P.powWeave I s).tens (P.F.tensorIso (fun _ : s.idx => E)).symm)

abbrev vacancies (I J : Idx) (e : I ↪ J) : Idx := by
  classical
  exact .of {j : J // j ∉ Set.range e}

def fill (I J : Idx) (e : I ↪ J) : (I ⊕ vacancies I J e) ≃ J := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))

def powSlot (I J : Idx) (e : I ↪ J) : Slot (P.pow I) (P.pow J) :=
  Slot.of <| (P.powBlock I (vacancies I J e)).trans
    (P.powBraid (I.sum (vacancies I J e)) J (fill I J e))

def slot (I J : Idx) (e : I ↪ J) {E T : L.Obj} (p : Slot E T) :
    Slot (P.cube I E) (P.cube J T) :=
  (P.powSlot I J e).tens ((P.F.root E).slot (P.F.root T) p)

end OAI.NumberTheory.BSD.C10.Carrier
