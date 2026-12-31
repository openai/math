module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat.MatCoord
public import OAI.NumberTheory.Langlands.BiproRat

/-!
# Array functor to a rational-linear category

`Mat.array X : AF Mat C` with value at `Mat.one` definitionally `X`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat

open scoped Ac

variable {C : Ac}

def bipArray (X : C) (a : Mat) : C := bipro fun _ : Idx a => X

variable [QLinear C]

def bipArr (X : C) : AF Mat C where
  obj := bipArray X
  map f := bipro.scalar X (get f)
  map_aid a := bipro.scalar_one (ι := Idx a) X
  map_seq f g := bipro.scalar_mul X (get g) (get f)
  map_add f g := bipro.scalar_add X (get f) (get g)

-- Pin the value at one.
def pin (X : C) (a : Mat) : Σ Y : C, IsoA (bipArr X a) Y :=
  match a with
  | .u => ⟨X, bipro.singleton (fun _ : Idx one => X) default⟩
  | _ => ⟨_, .refl _⟩

def array (X : C) : AF Mat C where
  obj a := (pin X a).1
  map {a b} f := (pin X a).2.inv ≫ₐ (bipArr X).map f ≫ₐ (pin X b).2.hom
  map_aid _ := by simp
  map_seq _ _ := by simp
  map_add _ _ := by simp [Mor.add_seq, Mor.seq_add]

@[simp] theorem array_one (X : C) : array X one = X := rfl

