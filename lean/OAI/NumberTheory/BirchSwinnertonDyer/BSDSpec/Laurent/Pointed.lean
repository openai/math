module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Site
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.Order.Filter.Ultrafilter.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent

open CategoryTheory Limits Filter Topology

structure Ultrapower (C : Type) [SmallCategory C]
    [HasZeroMorphisms C] [HasFiniteLimits C] (δ : C → ℝ)
    (u : Ultrafilter ℕ) (S : TestSite) where
  seq : S.T ≃ (ℕ → C)
  join {X Y} : (∀ n, seq X n ⟶ seq Y n) → (X ⟶ Y)
  onto (X Y) : Function.Surjective (join (X := X) (Y := Y))
  join_eq {X Y} (a b : ∀ n, seq X n ⟶ seq Y n) :
    join a = join b ↔ ∀ᶠ n in u, a n = b n
  id (X) : join (fun _ => 𝟙 _) = 𝟙 X
  comp {X Y Z} (a : ∀ n, seq X n ⟶ seq Y n) (b : ∀ n, seq Y n ⟶ seq Z n) :
    join (fun n => a n ≫ b n) = join a ≫ join b
  silent {X Y} (a : ∀ n, seq X n ⟶ seq Y n) :
    S.silent (join a) ↔ ∀ᶠ n in u, a n = 0
  loss {X Y} (a : ∀ n, seq X n ⟶ seq Y n) :
    Tendsto (fun n =>
      ENNReal.ofReal (δ (seq Y n) - δ (seq X n) + δ (kernel (a n)))) u
      (𝓝 (S.loss (join a)))

def PointedSites : Prop :=
  ∀ (C : Type) [SmallCategory C] [HasZeroObject C]
    [HasZeroMorphisms C] [HasFiniteLimits C]
    (δ : C → ℝ), (∀ X, 0 ≤ δ X) → (∀ X Y (_ : X ≅ Y), δ X = δ Y) →
    (∀ X Y, δ (X ⨯ Y) = δ X + δ Y) →
    (∀ X Y (f : X ⟶ Y), 0 ≤ δ Y - δ X + δ (kernel f)) →
    ∀ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop →
      ∃ S, Nonempty (Ultrapower C δ u S)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent
