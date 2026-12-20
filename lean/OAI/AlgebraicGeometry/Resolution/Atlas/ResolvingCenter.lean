module

public import OAI.AlgebraicGeometry.Resolution.Atlas.Basic
import OAI.AlgebraicGeometry.Resolution.Atlas.CenterDescent
import OAI.AlgebraicGeometry.Resolution.Atlas.CoxEnvelope
import OAI.AlgebraicGeometry.Resolution.Atlas.HomogeneousCenter
import OAI.AlgebraicGeometry.Resolution.Atlas.PolarIdeals
import OAI.AlgebraicGeometry.Resolution.Graded.AffineResolution


open OAI.RingTheory.CommonField

universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

open Graded

/-- A finite birational atlas has compatible centers resolving each marked affine chart.
The proof applies graded resolution to the total-coordinate algebra. -/
public theorem exists_resolving_center
    {k K ι : Type u} [Field k] [PerfectField k] [Fact (ringChar k).Prime]
    [Field K] [Algebra k K] [Finite ι] [Nonempty ι]
    (A : ι → Subalgebra k K) (a : ι → Submodule k K)
    (hA : IsBirational A) (ha : IsMarking A a) (hs : ∀ i, SmoothOff (A i) (a i)) :
    ∃ I, IsMarking A I ∧ ∀ i, Resolves (A i) (a i) (I i) := by
  let := Fintype.ofFinite ι
  obtain ⟨J, _, M, δ, hM⟩ := exists_coxSystem hA ha hs
  obtain ⟨L, _, _, ⟨β⟩⟩ := RationalExtension.exists_extension k K J
  obtain ⟨B, b, hB⟩ := exists_coxEnvelope hA ha hs hM β
  have := hB.finiteType
  have := hB.fractionRing
  obtain ⟨H, hH, hH0, hres⟩ :=
    Graded.affine_resolution k B (β.homogeneousPart B) b hB.grading hB.isHomogeneous hB.ne_zero hB.smooth
  obtain ⟨I, hI⟩ := exists_coxCenter ha hM hB hH hH0
  exact ⟨I, hI.mark, hI.resolves hA ha hM hB hH hH0 hres⟩

end OAI.AlgebraicGeometry.Resolution.Atlas
