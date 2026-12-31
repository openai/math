module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Unary sections give observations
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

theorem focusing_one_le_thin (k : KernelSource R G) (w : ℝ) :
    k.focusing w 1 ≤ Profile.thin G := by
  rintro _ ⟨U, hU, c, hc, h⟩
  exact ⟨U, hU, c, hc, fun f hf => h f (Profile.thin_one.mpr ⟨hf.support, hf.le⟩)⟩

variable [T2Space G] [SecondCountableTopology G]
  [PenaltyAPI] [KernelAPI] [R.Ambient]

/-- Observation via saturation, with the unary section cut. -/
theorem Good.obs_sections {k : KernelSource R G} {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    (hk : k.Good s m) {w : ℝ} (hw : 0 < w) {l : Filter (Profile G)} (hl : l ≤ k.focusing w 1)
    {A : R.Bundle} {S : A.Cut} (hs : s.Core A S) (hr : A.Rational S) :
    k.Obs l w (A.sat S)
      (((k.T w).tensor A).sat
        ((tBraid _ _).hom.push (k.sections s w A S))) := by
  apply (hk.penalty hw hl).sat hs.neutral hr
  · let T := k.T w
    have h := (A.tensor T).d_push (T.tensor A)
      ((A.tensor T).satMono_of_isIso (T.tensor A) (tBraid _ _).hom_isIso)
      (k.sections s w A S)
    rw [Bundle.map_tBraid_hom] at h
    exact h.trans (hk.sectionLaws.clear_sections hw.le hs)
  · intro ε he
    have hp := hk.source.mult_pos
    have ht := hl.trans (k.focusing_one_le_thin _)
    filter_upwards [(hk.sectionLaws.isSection hw.le hs _ (div_pos he hp)).filter_mono ht]
      with f hf
    have hj := hf 1
    have ef : f.right 1 = f := Profile.ext fun _ => by simp
    rw [KernelSource.test, hs.act_one, ef, mul_comm k.mult, mul_assoc,
      mul_div_cancel₀ _ hp.ne'] at hj
    rw [← Sb.braid_push_boxPlus]
    exact (Mor.gap_push ..).trans hj

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
