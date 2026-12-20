module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Defs
public import OAI.NumberTheory.BSD.RADCOM.Rank.FMeet

/-!
# Two-axis directness test

The horizontal analogue of the directness test. Fixed widths.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single

variable {Λ L : Type*}

structure AxisPack (a c d : ℝ) (s : Finset Λ) (y z : Λ → ℝ) : Prop where
  d_nonneg : 0 ≤ d
  d_lt : d < a
  y_nonneg : ∀ g ∈ s, 0 ≤ y g
  z_nonneg : ∀ g ∈ s, 0 ≤ z g
  small : ∀ g ∈ s, y g + z g ≤ harm (a-d) c
  total : ∑ g ∈ s, y g ≤ (a-d) + c

variable [Lattice L]

def axisTest (Y Z : Λ → ℝ → L) (g : Λ) (d : ℝ)
    (s : Finset Λ) (y z : Λ → ℝ) : L :=
  fmeet (Y g d) s (fun i => Y i (y i) ⊔ Z i (z i))

def AxisDirect (lo hi : L) (r : L → ℝ) (a c : ℝ) (Y Z : Λ → ℝ → L) : Prop :=
  ∀ ⦃d : ℝ⦄ ⦃s : Finset Λ⦄ ⦃y z : Λ → ℝ⦄, AxisPack a c d s y z →
    ∀ ⦃g : Λ⦄, g ∉ s →
      r hi - r (axisTest Y Z g d s y z) =
        (r hi - r lo) * (d / a + ∑ i ∈ s, y i / a * (z i / c))

end OAI.NumberTheory.BSD.RADCOM.Cones.Single
