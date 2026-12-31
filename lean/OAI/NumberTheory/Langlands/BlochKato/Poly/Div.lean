module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Schur.Column
public import OAI.NumberTheory.Langlands.BlochKato.Poly.Common

/-!
# P9: the Schur divisibility

A corollary of `art:common`: the explicit independence and divisibility
for the multiplicity attached to a matrix factor (lines 175–211).
Thus we get this too despite using a variant of the argument in the paper.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open Schur
open scoped TensorProduct Topology

variable {B : Type} [Field B] {Δ : Type} [DivisionRing Δ] [Algebra B Δ] {t : ℕ}

/-- The split column has open kernel if φ has open kernel. -/
public theorem Schur.splitColumn_open
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (φ : G →* Mat t Δ) (hφ : ∀ᶠ g in 𝓝 1, φ g = 1)
    [Algebra B ℂ] {n : ℕ} (e : (ℂ ⊗[B] Mat t Δ) ≃ₐ[ℂ] Mat n ℂ) :
    (splitColumn φ e).OpenKer := by
  rw [FRep.openKer_iff_eventually]
  filter_upwards [hφ] with g hg
  rw [← map_one (splitColumn φ e).ρ]
  change Matrix.mulVecBilin ℂ ℂ (e (1 ⊗ₜ[B] φ g)) = Matrix.mulVecBilin ℂ ℂ (e (1 ⊗ₜ[B] φ 1))
  rw [hg, map_one]

variable [PeriodRings] [LocalWDData] {E F H : Type}
  [Field E] [NumberField E] [Field F] [NumberField F] [Group H]
  [TopologicalSpace H] [DiscreteTopology H]
  {Y : Family E F H}
  [Algebra.IsCentral B Δ] [FiniteDimensional B Δ] [NeZero t]

/-- For each matrix factor, the order is uniformly a multiple of the Schur index d.
We don't need to assume a factor; any homomorphism (with open kernel) to such a
matrix ring works. Take any embedding B → ℂ, any splitting (existence and relation
dim Δ = d²: see `splitting`), any lift of the restricted embedding E → ℂ to a View.
Apply with finite H, canonical periods and WD as for `art:common`. -/
public theorem Family.Common.schur (hy : Y.Common) (i : E →+* B)
    (φ : H × AbsGal F →* Mat t Δ) (hφ : ∀ᶠ g in 𝓝 1, φ g = 1) :
    ∃ m : ℕ, ∀ [Algebra B ℂ]
      (e : (ℂ ⊗[B] Mat t Δ) ≃ₐ[ℂ] Mat (t * index B Δ) ℂ)
      (x : View E), x.foot = (algebraMap B ℂ).comp i →
      Y.order x (splitColumn φ e) = ((index B Δ * m : ℕ) : ℤ) := by
  obtain ⟨s, hs⟩ := hy.existence
  obtain ⟨m, hm⟩ := mult_split φ (s.map i)
  refine ⟨m, ?_⟩
  intro _ e x hx
  rw [← hy.multiplicity s hs x _ (splitColumn_open φ hφ e), hx,
    ← (s.map_map ..).mult, Model.map_algebraMap, hm e]

end OAI.NumberTheory.Langlands.BlochKato.Poly
