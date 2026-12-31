module

public import OAI.NumberTheory.Langlands.ArchGLDefs
public import OAI.NumberTheory.Langlands.HilbRep.Vector
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.LieTheory.Langlands.Lie
import OAI.NumberTheory.Langlands.ArchGL.Presentation
import OAI.NumberTheory.Langlands.ArchGL.Block
import OAI.NumberTheory.Langlands.ArchGL.BlockL2
import OAI.NumberTheory.Langlands.Arch.Avg

public section

namespace OAI.NumberTheory.Langlands.ArchGL

open MGL _root_.MeasureTheory
open scoped InnerProductSpace

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ} {π : HilbRep (MGL n K)}

/-- Smooth coefficients are in L²⁺ on a determinant shell. -/
theorem integrable_coeff (ht : π.ArchTempered) (hu : π.Unitary) (v w : π.Smooth)
    {p : ℝ} (hp : 2 < p) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun g => ‖⟪π.ρ g v.val, w.val⟫_ℂ‖ ^ p)
      {g | ‖(det g : K)‖ ∈ Set.Ioc r 1} (localHaar n K) := by
  let := haveBlockL2
  refine Arch.coeff_integrable_of_avg (fun c hc => ?_) hu v w hp hr
  obtain ⟨x, hx⟩ := presentation ht
  refine Arch.AvgCoeff.iso hx (Arch.avgCoeff_parInd x.parts x.blocks
    (fun i => block_unitary _ (x.degree i) (x.unitary i)) (fun i => ?_) hc)
  obtain ⟨L,hL⟩ := BlockL2.shell (x.b i) (x.degree i) (x.unitary i)
  exact ⟨L,fun v a ha => hL a ha v⟩

end OAI.NumberTheory.Langlands.ArchGL
