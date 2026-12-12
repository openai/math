module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Grading
import OAI.NumberTheory.Transcendence.Groups.Hodge.Encoding
import OAI.NumberTheory.Transcendence.Groups.Hodge.Growth

/-!
# The first Hodge cocharacter and its filtration

Bridge from `Groups.Hodge.Growth` to DiagonalGrading. Cf. also
`GeometricPeriods.Rope.Yard`, `OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction`.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Function OAI.NumberTheory.Transcendence.PeriodBounds
open MarkedSystems.FormalFlags FlagInterpolation

variable {i : Type} [Fintype i] [DecidableEq i] {m : ℕ}

lemma exists_hue_mu (M : MHS i) :
    ∃ (g : GL i ℂ) (p : i → ℤ), DiagonalGrading (M.mu twoU) g p ∧ M.F = framed g.val p := by
  have h := M.sys_hasMHS.isMHS.exhausts
  obtain ⟨p,g,hg⟩ := h.exists_basis
  refine ⟨g,p,hg twoU,?_⟩
  rw [← M.sys_hasMHS.F_eq]
  ext t v
  rw [h.f_eq_weightFiltration (fun z => (hg z).symm),
    ← weightedBasisFil_eq_weightFiltration, weightedBasisFil_mem_iff,
    mem_framed_iff]

lemma quiescent_mu (M : MHS i) :
    quiescent (M.mu twoU) = M.F := by
  obtain ⟨_,_,h,e⟩ := exists_hue_mu M
  rw [h.read,e]

lemma casts_mu {M : MHS i} (h : Fits m M.F) :
    Casts (M.mu twoU) m := by
  obtain ⟨_,_,hg,e⟩ := exists_hue_mu M
  rw [e] at h
  exact ⟨_,_,hg,(shows_framed ..).fits_iff.mp h⟩

end OAI.AlgebraicGeometry.ZilberPink.Availability
