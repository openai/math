module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Emission
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Potential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.SpecScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Price
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.NSeries.NSeries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Taper

/-!
# The determinant prescription computes the pivot potential
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSDSpec Laurent Filter Opposite
open scoped Topology ENNReal

namespace BSD.P4.Spec

open Ports

open Depth P3 Vol Fold

/-- Realization speed, as in `Relative.gauge`. -/
abbrev paceOne : Speed := ⟨1, zero_lt_one⟩

abbrev lanePivot (C : Context) (Q : Paired.Pair (EntCat (Ban ℂ C.R.sat)) ℤ) :=
  (realize Q paceOne).blocks.p

variable (C : Context) (Q : Paired.Pair (EntCat (Ban ℂ C.R.sat)) ℤ)
variable (h : Fold.Strict Ban.rank Q)
include h

theorem term_eq (i : ℤ) (n : ℕ) :
    (promote (dock C) Q).term i n = (lanePivot C Q i).series n :=
  emits_eq C (Q.blocks.p i) paceOne paceOne n _ ((h.acts paceOne .p i).emits.coeff n)

private theorem term_hasSum (i : ℤ) (z : ℂ) :
    HasSum (fun n => (z ^ n) • (promote (dock C) Q).term i n)
      ((Entire.eval z).map (lanePivot C Q i)) := by
  simp_rw [term_eq C Q h]
  exact (lanePivot C Q i).isEntire.hasSum_eval z

theorem operator_eq (i : ℤ) (z : ℂ) :
    (promote (dock C) Q).operator i z = (Entire.eval z).map (lanePivot C Q i) :=
  (term_hasSum C Q h i z).tsum_eq

theorem det_eq (i : ℤ) :
    (promote (dock C) Q).det i = Jensen.ld (lanePivot C Q i) := by
  funext z
  rw [Pair.det, operator_eq C Q h]
  rfl

theorem absSum_eq :
    (promote (dock C) Q).absSum = Jensen.absSum (lanePivot C Q) := by
  funext z
  simp only [Pair.absSum, Jensen.absSum, det_eq C Q h]

theorem regular_iff (z : ℂ) :
    (promote (dock C) Q).regular z ↔ Jensen.Regular (lanePivot C Q) z := by
  rw [Pair.regular, absSum_eq C Q h, Jensen.regular_iff]

theorem potential_eq :
    (promote (dock C) Q).potential = Jensen.pot (lanePivot C Q) := by
  funext z
  simp only [Pair.potential, Jensen.pot, det_eq C Q h]

theorem valid : (promote (dock C) Q).Valid := by
  have hs := h.sector paceOne
  have w := (h.rapidBounds paceOne).summary
  exact {
    emits i n g := by
      rw [term_eq C Q h]
      refine (emits_iff C (Q.blocks.p i) paceOne paceOne n g).trans ?_
      exact ⟨fun e => e.unique ((h.acts paceOne .p i).emits.coeff n),
        fun e => by subst g; exact (h.acts paceOne .p i).emits.coeff n⟩
    eval i z := by rw [operator_eq C Q h]; exact term_hasSum C Q h i z
    priceable i z := by
      rw [operator_eq C Q h]
      exact (priceable_iff C.R.q.up).mpr ((hs.nuc i).pivot_eval z)
    subharmonic i := by
      rw [det_eq C Q h, subharmonic_iff]
      exact w.subharmonic i
    copolar := by
      obtain ⟨_, hu, ha, he⟩ := w.converges
      exact ⟨_, subharmonic_iff.mpr hu,
        ha,
        fun z hz => (regular_iff C Q h z).mpr (he z hz)⟩
    majorant := by
      rw [absSum_eq C Q h, normalized_iff]
      exact w.majorant
    tapered := by
      rw [absSum_eq C Q h]
      exact h.tapered _
    normalized := by
      rw [potential_eq C Q h, normalized_iff]
      exact w.normalized
    precise z := by
      rw [potential_eq C Q h, near_iff, regular_iff C Q h]
      exact w.precise
  }

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
