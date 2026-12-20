module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Card
public import OAI.NumberTheory.HeckeWeil.T.Basic.Score

/-!
# Pi products
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout


namespace OAI.NumberTheory.HeckeWeil.T.Gen

@[instance_reducible] def pi {K : Type} [Field K] {ι : Type} [Fintype ι]
    {R : ι → Type} (g : ∀ i, Gen K (R i)) : Gen K (∀ i, R i) where
  X := ∀ i, (g i).X
  view := View.pi (fun i => (g i).view)
  sep := fun _ _ h => funext fun i => (g i).sep (fun p => h p i)
  s := fun x => ∑ i, (g i).s (x i)
  hs := View.Score.pi (fun i => (g i).hs)
  T := Matrix.of fun r x => ∏ i, (g i).T (r i) (x i)

end OAI.NumberTheory.HeckeWeil.T.Gen

namespace OAI.NumberTheory.BSD.RADCOM

variable {τ : Type} {ι : Type} [Fintype ι]

abbrev Layout.join (L : ι → Layout τ) : Layout τ :=
  ⟨Σ i, (L i).idx, fun p => (L p.1).tag p.2⟩

namespace Stamp.Decor

/-- Tensor product in joined layout. -/
@[instance_reducible] def pi (D : Decor τ) {K : Type} [Field K] {L : ι → Layout τ}
    (g : ∀ i, Card K D (L i)) : Card K D (Layout.join L) :=
  (Gen.pi g).rows (fun x i j => x ⟨i,j⟩)

end Stamp.Decor
end OAI.NumberTheory.BSD.RADCOM
