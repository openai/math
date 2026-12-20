module

public import OAI.NumberTheory.BSD.C14.DCut
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs

/-!
# Dual boxes

Use the notation `U ⊗ᵈ V` in the dual orientation. Like the primal
`⊗ₛ`, the notation also serves as cylinder notation (e.g. `U ⊗ᵈ ⊤`;
sometimes the object is needed explicitly).

For non-flat tensor categories, note the asymmetry:
`U ⊗ᵈ V` **is** always the intersection of the two dual cylinders;
`U.cross V` need **not** be their join. The latter is defined as the dual
of the primal `⊗ₛ`, which itself need not be the intersection.
-/

@[expose] public section
noncomputable section

open OrderDual

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.DCut

variable {C : Stage} [C.Tensor] {X Y : C.Obj}

def tens (U : X.DCut) (V : Y.DCut) : (X ⊗ₒ Y).DCut :=
  toDual ((ofDual U).cross (ofDual V))

infixr:72 " ⊗ᵈ " => ShaFiniteness.Stage.Obj.DCut.tens

def cross (U : X.DCut) (V : Y.DCut) : (X ⊗ₒ Y).DCut :=
  toDual (ofDual U ⊗ₛ ofDual V)

@[simp] theorem ofDual_tens (U : X.DCut) (V : Y.DCut) :
    ofDual (U ⊗ᵈ V) = (ofDual U).cross (ofDual V) := rfl

@[simp] theorem ofDual_cross (U : X.DCut) (V : Y.DCut) :
    ofDual (U.cross V) = ofDual U ⊗ₛ ofDual V := rfl

section

variable {ι : Type*} [Finite ι] {X : ι → C.Obj}

def tensor (U : ∀ i, (X i).DCut) : (Obj.tensor X).DCut :=
  toDual (Cut.crossMany fun i => ofDual (U i))

@[simp] theorem ofDual_tensor (U : ∀ i, (X i).DCut) :
    ofDual (tensor U) = Cut.crossMany (fun i => ofDual (U i)) := rfl

def crossMany (U : ∀ i, (X i).DCut) : (Obj.tensor X).DCut :=
  toDual (Cut.tensor fun i => ofDual (U i))

@[simp] theorem ofDual_crossMany (U : ∀ i, (X i).DCut) :
    ofDual (crossMany U) = Cut.tensor (fun i => ofDual (U i)) := rfl

end

variable {n : ℕ} {X : Fin n → C.Obj}

def pack (U : ∀ i, (X i).DCut) : (Obj.pack X).DCut :=
  toDual (Cut.packCross fun i => ofDual (U i))

@[simp] theorem ofDual_pack (U : ∀ i, (X i).DCut) :
    ofDual (pack U) = Cut.packCross (fun i => ofDual (U i)) := rfl

def packCross (U : ∀ i, (X i).DCut) : (Obj.pack X).DCut :=
  toDual (Cut.pack fun i => ofDual (U i))

@[simp] theorem ofDual_packCross (U : ∀ i, (X i).DCut) :
    ofDual (packCross U) = Cut.pack (fun i => ofDual (U i)) := rfl

def fold (U : ∀ i, (X i).DCut) : (Obj.fold X).DCut :=
  toDual (Cut.foldCross fun i => ofDual (U i))

@[simp] theorem ofDual_fold (U : ∀ i, (X i).DCut) :
    ofDual (fold U) = Cut.foldCross (fun i => ofDual (U i)) := rfl

def foldCross (U : ∀ i, (X i).DCut) : (Obj.fold X).DCut :=
  toDual (Cut.fold fun i => ofDual (U i))

@[simp] theorem ofDual_foldCross (U : ∀ i, (X i).DCut) :
    ofDual (foldCross U) = Cut.fold (fun i => ofDual (U i)) := rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.DCut
