module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Balance
public import Mathlib.Data.Matrix.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open NumberField
open Filter Topology Arch


/-- Directed weights with mean error in outgoing sums. -/
structure Bip (I J Y Z : Type) [Fintype Y] [Fintype Z] (δ : ℝ) where
  μ : I × Y → ℝ
  f : I × Y → J × Z → ℝ
  μ_pos : ∀ y, 0 < μ y
  μ_sum : ∀ i, ∑ y, μ (i, y) = 1
  f_nonneg : ∀ y z, 0 ≤ f y z
  f_le : ∀ y z, f y z ≤ δ
  outgoing : ∀ i j, ∑ y, μ (i,y) * |∑ z, f (i,y) (j,z) - 1| ≤ δ


/-- Source data for both readings: column for the Frobenius table,
a left inverse, and archimedean response weights. -/
structure Source (p : Plan) (n : ℕ) (Y : Type) where
  col : Fin p.N × Y → Fin p.r → p.W (p.M n)
  pick : Fin p.N × Y → Fin p.r → p.W (p.M n)
  pick_dot : ∀ y, pick y ⬝ᵥ col y = 1
  wt : Fin p.N × Y → Fin p.u → Arch p.E
  wt_le : ∀ y i, ‖wt y i‖ ≤ p.B n

variable {p : Plan} {n : ℕ} {Y Z : Type}

local notation "𝕎" => p.W (p.M n)
local notation "𝕌" => p.W (p.b n)

/-- Data witnessing augmented column spread, for interleaved prefix
encoding. D is the coordinate map multiplied by π^(trim) (where
eventually trim = loss is constant). -/
structure Spread (col : Fin p.N × Y → Fin p.r → 𝕎) where
  aug : Fin p.N × Y → Fin p.u → 𝕌
  D : ((Fin p.r → 𝕌) × (Fin p.u → 𝕌)) →ₗ[𝕌] (Fin p.N → 𝕌)
  D_surj : ∀ i : Fin p.N, ∃ x, D x = Pi.single i (p.t (p.b n) ^ p.trim n)
  k : Fin p.N × Y → Fin p.N → 𝕌
  D_aug : ∀ y, D (p.red (p.b_le_M n) ∘ col y, aug y) = (p.t (p.b n) ^ p.trim n) • k y
  parity : ∀ y j, p.t (p.b n) ∣ k y j - (if j = y.1 then 1 else 0)

variable [Fintype Y] [Fintype Z]

/-- Near data. Small table values along edges, and a shear converting
response weights back to the augmented column via integral monomials. -/
structure Near (s : Source p n Y) (g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)) where
  spread : Spread s.col
  row : Fin p.r × Z → Fin p.r → 𝕎
  parity : ∀ z j, p.t (p.M n) ∣ row z j - (if j = z.1 then 1 else 0)
  near : ∀ y z, 0 < g.f y z →
    ∃ t, ‖embed t * (p.main n).arch / (p.lowGen n).arch‖ ≤ 1 ∧
      row z ⬝ᵥ s.col y = p.wd _ t
  A : Z → Matrix (Fin p.u) (Fin p.u) (Arch p.E)
  bound : ∀ z i j, ‖A z i j‖ ≤ p.sh n
  change : Z → (Fin p.u → 𝕌) →ₗ[𝕌] (Fin p.u → 𝕌)
  shear : ∀ y z, 0 < g.f y (0, z) →
    ∃ v : Fin p.u → 𝓞 p.E, change z (p.wd _ ∘ v) = spread.aug y ∧
      ∀ i, ‖((A z i) ⬝ᵥ (s.wt y) - embed (v i)) * (p.main n).arch‖ ≤ 1

/-- Far data. Sink directional velocities and integral periods spanning them
(after normalization). A phase is usable at z if its periods are given by a
single row on incident edges; each velocity at z must lie in the span from
usable phases. -/
structure Far (s : Source p n Y) (g : Bip (Fin p.N) (Fin 2) Y Z (p.farErr n)) where
  Phase : Type
  [fintype : Fintype Phase]
  per : Phase → Fin p.N × Y → 𝓞 p.E
  per_le : ∀ y, ∑ a, ‖embed (per a y) / p.unit n‖ ≤ 1
  ω : Fin p.u → Z → Fin p.N × Y → Arch p.E
  span : ∀ i z, ω i z ∈ Submodule.span ℝ
    ((fun a y => embed (per a y) / p.unit n) ''
      {a | ∃ row, ∀ y, 0 < g.f y (0, z) →
        row ⬝ᵥ s.col y = p.wd _ (per a y)})
  ω_le : ∀ i z y, ‖ω i z y‖ ≤ p.vel n
  kick : ∀ i, 0 < p.e n i → ∀ y,
    ‖(∑ z, g.f y (0, z) • ω i z y) -
      s.wt y i * (p.main n).arch / (p.rowGen n i).arch‖ ≤ p.B n

attribute [instance] Far.fintype

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
