module

public import OAI.NumberTheory.Langlands.Price.MassDef
public import OAI.NumberTheory.Langlands.Price.CompareDefs

/-!
# Delayed prices

Interface for weakening a price to a real boundary. A delayed price
only has numerical data (mass, charge, sine tests), no cuts. But these
data are approximated by genuine prices with a uniform estimate:
their masses dominate ours; small mass drop controls all numerical drops.

We do *not* require our masses to dominate the base masses. The
auxiliary base price is just for phase boundedness in ultraproducts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

@[ext] structure DelayData (C : TriCat.{0}) where
  base : Price C
  K : ℝ
  mass : C → ℝ
  Z : C → ℂ
  r : ℝ → C → ℝ

namespace DelayData
variable {C : TriCat.{0}} (D : DelayData C)

/-- Comparison with an approximant. -/
structure Fits (P : Price C) : Prop where
  disp : D.base.Disp P D.K
  mass (X : C) : D.mass X ≤ P.mass X
  charge (X : C) : ‖P.Z X - D.Z X‖ ≤ D.K * Real.sqrt (P.mass X * (P.mass X - D.mass X))
  test (p : ℝ) (X : C) :
    |P.r p X - D.r p X| ≤ D.K * Real.sqrt (P.mass X * (P.mass X - D.mass X))

/-- The fitting approximants can be chosen to satisfy a condition. -/
def Approx (good : Price C → Prop) : Prop :=
  ∀ (S : Set C), S.Finite → ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ P : Price C, good P ∧ D.Fits P ∧ ∀ X ∈ S, P.mass X ≤ D.mass X + ε

end DelayData

/-- A price available in the limit. -/
@[ext] structure DelayedPrice (C : TriCat.{0}) extends DelayData C where
  K_nonneg : 0 ≤ K
  approx : toDelayData.Approx (fun _ => True)

variable {C : TriCat.{0}}

namespace Price
variable (P : Price C)

def delayData : DelayData C where
  base := P
  K := 0
  mass := P.mass
  Z := P.Z
  r := P.r

theorem fits_delayData : P.delayData.Fits P :=
  ⟨⟨by simp [delayData], by simp [delayData]⟩, fun _ => le_rfl,
    by simp [delayData], by simp [delayData]⟩

/-- Ordinary prices give delayed prices with zero allowance. -/
def delay : DelayedPrice C where
  toDelayData := P.delayData
  K_nonneg := le_rfl
  approx _ _ _ hε :=
    ⟨P, trivial, P.fits_delayData, fun _ _ => le_add_of_nonneg_right hε.le⟩

theorem fits_delay : P.delay.Fits P := P.fits_delayData

theorem approx_delay : P.delay.Approx (· = P) :=
  fun _ _ _ hε => ⟨P, rfl, P.fits_delay, fun _ _ => le_add_of_nonneg_right hε.le⟩

@[simp] theorem base_delay : P.delay.base = P := rfl
@[simp] theorem K_delay : P.delay.K = 0 := rfl
@[simp] theorem mass_delay : P.delay.mass = P.mass := rfl
@[simp] theorem Z_delay : P.delay.Z = P.Z := rfl
@[simp] theorem r_delay : P.delay.r = P.r := rfl

end Price

end OAI.NumberTheory.Langlands
