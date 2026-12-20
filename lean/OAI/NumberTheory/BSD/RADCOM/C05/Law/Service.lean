module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Photo
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Seed
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Good
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Defs
public import OAI.NumberTheory.BSD.RADCOM.KB

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Law
open Energy Filter Topology

universe uI uL

class TwoLaws : Prop where
  get (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop)
      {R : ℕ → ℕ} (hr : ∀ i, 2 ≤ R i)
      (O : ∀ i, Orchard.{uI,uL} (launchDims (R i)))
      (good : ∀ i, (O i).Good)
      (calls : ∀ i, (O i).Calls)
      {C : Sheet} [C.Length] [C.Complete] [C.Ab] [C.Linear KB]
      {K γ : ℝ} {n : ℕ → ℕ} {τ : ℕ → ℝ}
      (hK : 1 ≤ K) (hg : 0 < γ)
      (large : Tendsto n l atTop) (small : Tendsto τ l (𝓝 0))
      (seed : ∀ i, (O i).Seeded C K γ (n i) (τ i)) :
    ∃ (β : ℝ) (M : ℕ → ℝ), 0 < β ∧ (∀ j, 1 ≤ M j) ∧
      ∀ d, 2 ≤ d → ∃ (P : Album O d) (H : Labels d P.E), P.Success l β M H

end OAI.NumberTheory.BSD.RADCOM.C05.Law
