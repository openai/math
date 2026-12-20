module

public import OAI.NumberTheory.BSD.C11.C.GrLim.Defs
public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# Tensor compatibility needed by interpolation

Pointwise product of cuts on columns, i.e. tensor followed by diagonal projection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

section
variable {D : Stage} [D.Tensor] {ι J : Type} [Finite ι] [Finite J] {Y : ι → D.Obj}

/-- Apply maps into columns factor-by-factor, tensoring outputs columnwise. -/
def pointTensor {X : ι → D.Obj} (f : ∀ i, X i ⟶ₒ D.copies J (Y i)) :
    tensor X ⟶ₒ D.copies J (tensor Y) :=
  Hom.pi fun j => Hom.tensor fun i => eval _ j ∘ₒ f i

def pointCut (a : ∀ i, (D.copies J (Y i)).Cut) :
    (D.copies J (tensor Y)).Cut :=
  (pointTensor fun i => (a i).incl).range

end

variable {C : ℕ → Stage} {D : Stage} [∀ n, (C n).Tensor] [D.Tensor]
variable {X : ∀ n, (C n).Obj} {W : D.Obj}

structure GrLim.Tensor (G : GrLim X W) (ι : Type) [Finite ι]
    (H : GrLim (fun n => tensor fun _ : ι => X n) (tensor fun _ : ι => W)) : Prop where
  pointCut_le {J : Type} [Finite J] (a : ι → ∀ n, ((C n).copies J (X n)).Cut) :
    pointCut (Y := fun _ => W) (fun i => G.cut (a i)) ≤
      H.cut (fun n => pointCut (fun i => a i n))

end OAI.NumberTheory.BSD.C11
