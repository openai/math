module

public import OAI.NumberTheory.Langlands.Arch.Crude
public import OAI.NumberTheory.Langlands.Arch.Shell
public import OAI.NumberTheory.Langlands.Blocks.ParInd
public import OAI.NumberTheory.Langlands.HilbRepOps

/-!
# Sharp Whittaker decay (interface)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Arch

open MGL

/-- Sharp decay theorem for induction from shifted shell-regular unitary blocks.
Any shifts of absolute value at most `b` are allowed. -/
class SharpWh : Prop where
  parInd {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      [MeasurableSpace K] [BorelSpace K]
      {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
      (π : ∀ i, HilbRep (MGL (s.size i) K)) (hu : ∀ i, (π i).Unitary)
      (hr : ∀ i, ShellRegular (localHaar (s.size i) K) (π i))
      (χ : ∀ i, MGL (s.size i) K →ₜ* ℂˣ)
      (z : ι → ℝ) {b : ℝ} (hb : 0 ≤ b) (hz : ∀ i, |z i| ≤ b)
      (hχ : ∀ i g, ‖(χ i g : ℂ)‖ = detNorm g ^ z i) :
    WhDecay b (s.parInd fun i => (π i).twist (χ i))

end OAI.NumberTheory.Langlands.Arch
