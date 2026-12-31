module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.PigmentPull
public import OAI.NumberTheory.Langlands.Shape.ShapeColumnKernel

/-!
# Restriction along boxes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open CategoryTheory.Langlands

open scoped Ac


variable {α V : Type}
  {C : Ac.{0}} [Abel C] [Tensor C] [TensorExact C]

theorem pigment_pull (s : Shape) (e : s.pos ≃ α)
    {X Y : α → C} (f : ∀ k, Mor (X k) (Y k)) (hf : ∀ k, (f k).Monic)
    (γ : ∀ k, Pigment V (Y k)) (k : α) :
    pigment s e (fun i => (γ i).pull (f i)) k =
      (pigment s e γ k).pull (s.map (fun i => f (e i))) :=
  funext (fun l => Shape.column_pull (fun i => f (e i)) (e.symm k)
    (fun i _ => hf (e i)) (γ _ l))

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
