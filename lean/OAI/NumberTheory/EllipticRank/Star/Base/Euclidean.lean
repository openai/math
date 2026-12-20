module

public import OAI.NumberTheory.EllipticRank.Star.Base.Bursa
import OAI.NumberTheory.HeckeWeil.Flats.Proof

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Modular

/-- Modular prices with Euclidean distance. From OAI.NumberTheory.HeckeWeil Flats (TensorPrice),
via the clipped ticket bridge. -/
theorem euclidean (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ p : MPrice E, ∀ x y, p.d x y = dist x y := by
  let := OAI.NumberTheory.HeckeWeil.Flats.api
  obtain ⟨p,h⟩ := OAI.NumberTheory.HeckeWeil.Flats.API.exists_price (Module.finrank ℝ E)
  let f := (stdOrthonormalBasis ℝ E).repr
  refine ⟨BursaMod.mprice (p.pull f), ?_⟩
  intro x y
  rw [BursaMod.dist, p.d_pull, h, f.isometry.dist_eq]

end OAI.NumberTheory.EllipticRank.Star
