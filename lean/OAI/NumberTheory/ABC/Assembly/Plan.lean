module

public import OAI.NumberTheory.ABC.Seed
public import OAI.NumberTheory.ABC.ScaleBounds
public import OAI.NumberTheory.ABC.Polar.Moments

/-!
# Route planning for assembly

All these choices can be made in terms of the seed alone, before choosing
the probes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Assembly

variable {σ : Scale}

/-- A polarization matrix and log scales for masks. -/
structure Plan (seed : Seed σ) where
  A : Fin σ.n → seed.Axis → ℤ
  signs : ∀ j x, |A j x| = 1
  moments : Polar.Moments A
  /-- Starting box scale, input masks. -/
  start : ℝ
  /-- Hub scale, output masks. -/
  hub : ℝ
  /-- Large box scale for each label. -/
  far : Fin σ.N → ℝ
  start_eq : start = 100 * σ.S ^ 196
  hub_grid : ∃ t : ℕ, hub = (1 + 1 / (8 * (seed.s : ℝ))) ^ t * start
  hub_lo : σ.S ^ 214 ≤ hub
  hub_hi : hub ≤ 2 * σ.S ^ 214
  far_grid (i) : ∃ t : ℕ, far i = (1 + 1 / (8 * (seed.s : ℝ))) ^ t * hub
  far_lo (i) : 10 * (seed.H i / seed.k) ≤ far i
  far_hi (i) : far i ≤ 20 * (seed.H i / seed.k)

/-- Signed encoding of the integer inputs. -/
def Plan.y {seed : Seed σ} (r : Plan seed) (i : Fin σ.N) (j : Fin σ.n) : ℤ :=
  ∑ x, r.A j x * seed.z i x

/-- Compatible multiplicity parameters, with subexponential growth
in `T`. (The square is just a convenient polynomial.) -/
structure Fits (σ : Scale) (T q : ℕ) : Prop where
  two_le_q : 2 ≤ q
  q_le : q ≤ T ^ 2
  lo : σ.gamma * σ.n * q ≤ T
  hi : (T : ℝ) ≤ 2 * σ.gamma * σ.n * q

end OAI.NumberTheory.ABC.Assembly
