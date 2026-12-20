module

public import OAI.NumberTheory.BSD.C03.Form.Basic
public import OAI.NumberTheory.BSD.C03.Tensor

/-!
# Tensor product of forms

Definitions. See also `OAI.NumberTheory.BSD.C03.Form.TensorMaps`.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Form

variable {A : AC} [A.Tensor] {X Y : A.G.Obj}

@[expose] public section

def tens (L : A.Form X) (M : A.Form Y) : A.Form (X ⊗ₒ Y) :=
  (L.bundle ⊗ᵦ M.bundle).form

def pack {n : ℕ} {X : Fin n → A.G.Obj} (L : ∀ i, A.Form (X i)) : A.Form (Obj.pack X) :=
  (Bundle.pack fun i => (L i).bundle).form

def tensor {ι : Type*} [Finite ι] {X : ι → A.G.Obj} (L : ∀ i, A.Form (X i)) :
    A.Form (Obj.tensor X) :=
  (Bundle.tensor fun i => (L i).bundle).form

end
end OAI.NumberTheory.BSD.AC.Form
