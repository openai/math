module

public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Defs
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal

/-!
# Monoidality for transport squares
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square

variable {ι : Type*} {κ : Type*} {C : ι → Stage} {D : κ → Stage} {C' D' : Stage}
variable {ρ : κ → ι} {L : ∀ j, AddFun (C (ρ j)) (D j)} {R : AddFun C' D'}
  {T : Transport C C'} {B : Transport D D'} (σ : Square ρ L R T B)
variable [∀ i, (C i).Tensor] [∀ j, (D j).Tensor] [C'.Tensor] [D'.Tensor]
  [∀ j, (L j).Monoidal] [R.Monoidal] [T.Monoidal] [B.Monoidal]

/-- Compatibility of links is preserved under tensor products (including units). -/
structure IsMonoidal : Prop where
  unit : σ.Compat (fun j => (L j).unitLink) R.unitLink T.unitLink B.unitLink
  tens {X X' : ∀ i, (C i).Obj} {x x' : C'.Obj} {Y Y' : ∀ j, (D j).Obj} {y y' : D'.Obj}
    {l : ∀ j, (L j).Link (X (ρ j)) (Y j)} {r : R.Link x y} {t : T.Link X x} {b : B.Link Y y}
    {l' : ∀ j, (L j).Link (X' (ρ j)) (Y' j)} {r' : R.Link x' y'} {t' : T.Link X' x'} {b' : B.Link Y' y'} :
    σ.Compat l r t b → σ.Compat l' r' t' b' →
      σ.Compat (fun j => (l j).tens (l' j)) (r.tens r') (t.tens t') (b.tens b')

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
