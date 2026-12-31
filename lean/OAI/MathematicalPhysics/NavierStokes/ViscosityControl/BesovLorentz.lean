module

public import OAI.Analysis.Fourier.LittlewoodPaley.BesovLorentz
public import OAI.Analysis.Fourier.RealSobolev.Isometry
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Cost

/-!
# Reading the Besov–Lorentz bounds on a physical velocity

For H² and more regular fields, the homogeneous band sizes have a strong
square bound. The pointwise test consequently gives exactly the same
strict bounds as the weighted rearrangement used for the launch estimates.
-/

namespace OAI.MathematicalPhysics.NavierStokes.ViscosityControl

@[expose] public section

open Analysis.Fourier Analysis.Fourier.RealSobolev Analysis.Fourier.WeightedSobolev
open Analysis.VectorCalculus Analysis.SequenceSpaces.Lorentz
open scoped ENNReal

/-- Use a frequency partition in three-dimensional viscosity estimates. -/
def Dyadic.ofPartition (χ : DyadicPartition 3) : Dyadic :=
  ⟨χ.symbol, χ.smooth, χ.annular, χ.partition⟩

variable (χ : DyadicPartition 3) {k : ℕ}

theorem block_ofPartition (j : ℤ) (f : R3 → R3) :
    χ.block j f = (Dyadic.ofPartition χ).block j f := rfl

theorem isLUB_band (hk : 2 ≤ k) (f : Sobolev k R3) (j : ℤ) :
    IsLUB (Set.range (fun x => (2 ^ (-j) : ℝ) * ‖χ.block j f x‖))
      ((Dyadic.ofPartition χ).band f j) := by
  have test (x : R3) (b : ℝ) : (2 ^ (-j) : ℝ) * ‖χ.block j f x‖ ≤ b ↔
      ‖(Dyadic.ofPartition χ).block j f x‖ ≤ (2 ^ j : ℝ) * b := by
    rw [block_ofPartition, zpow_neg, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ j)]
  constructor
  · rintro _ ⟨x, rfl⟩
    exact (test x _).mpr ((Dyadic.ofPartition χ).block_le_band hk j f x)
  · intro b hb
    exact (Dyadic.ofPartition χ).band_le _ j fun x =>
      (test x b).mp (hb (Set.mem_range_self x))

theorem besovBound_iff (hk : 2 ≤ k) (f : Sobolev k R3) {h : ℝ≥0∞} (hh : 2 ≤ h) (β : ℝ) :
    χ.HasBesovLorentzBound h (physicalIsometry k 3 f).1 β ↔
      (Dyadic.ofPartition χ).besovLorentzQuasinorm h f < β := by
  rw [χ.hasBesovLorentzBound_congr (physicalIsometry_ae f), χ.hasBesovLorentzBound_iff]
  exact hasStrictBound_iff hh (isLUB_band χ hk f) ((Dyadic.ofPartition χ).strong hk f)

end

end OAI.MathematicalPhysics.NavierStokes.ViscosityControl
