module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Story
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
import OAI.Analysis.AsymptoticField.Thicken

/-!
# Working regions in the straight labels

Material marker thresholds, with comparisons on valuation except
for the central order test itself.

Use levels `r < s < 9`; yard r fits compactly inside yard s.
Yard membership is clopen. Thus although there are cost-margins
in passing between two levels, one may safely differentiate fields
supported in a single level, or shift arguments by
`Real.exp (-p.B 281)`, without leaving that level at all.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback

open Material Analysis.AsymptoticField Set

variable [Scale] [Farm]

/-- Marker threshold with a fringe strictly less than 1. -/
def yard (r : ℝ) : Set AsymptoticVector3 :=
  {x | Farm.garden.mark x ≤ fixed r ∨ ‖Farm.garden.mark x - fixed r‖ < 1}

theorem band_yard (r : ℝ) : Farm.garden.band (fixed r) ⊆ yard r :=
  fun _ h => Or.inl (le_of_lt h)

open Farm

lemma ReferenceMotion.band_one : garden.band 1 ⊆ yard 1 := by simpa using band_yard 1

lemma ReferenceMotion.band_six : garden.band 6 ⊆ yard 6 := by
  simpa only [show fixed (6 : ℝ) = 6 from fixed_natCast 6] using band_yard 6

variable {r s : ℝ}

omit [Farm] in
private lemma before_fixed {u : 𝓡} (hu : Fringe 1 u (fixed r)) (h : r < s) : u < fixed s :=
  hu.upper (fixed_lt.mpr h) (by rw [← fixed_sub, norm_fixed (sub_pos.mpr h).ne'])

theorem yard_lt (h : r < s) : yard r ⊆ Farm.garden.band (fixed s) :=
  fun _ hx => before_fixed hx h

theorem yard_band (h : r < 9) : yard r ⊆ Farm.garden.band 9 := by
  have e : fixed (9 : ℝ) = 9 := fixed_natCast 9
  rw [← e]
  exact yard_lt h

theorem yard_mono (h : r ≤ s) : yard r ⊆ yard s := by
  rcases h.eq_or_lt with rfl | h
  · exact Subset.rfl
  · exact (yard_lt h).trans (band_yard s)

lemma yard8_band : yard 8 ⊆ Farm.garden.band 9 := yard_band (by norm_num)

lemma yard_diff {a b c : ℝ} {x : AsymptoticVector3}
    (hac : a < c) (hcb : c ≤ b) (hit : ‖Farm.garden.mark x - fixed c‖ < 1) :
    x ∈ yard b \ yard a :=
  ⟨yard_mono hcb (.inr hit), fun h =>
    lt_irrefl _ (before_fixed ((Fringe.ball' hit).trans h) hac)⟩

open scoped FastCol

/-- Consequences of the material laws for marker-level regions. -/
class YardLaws [p : Params] : Prop where
  bands : GardenLaw fieldCost Farm.garden
  jet (x : AsymptoticVector3) : JetBound {v | ‖v‖ ≤ Real.exp (-p.B 281)} Farm.garden.mark x 1
  stable {r : ℝ} {x y : AsymptoticVector3} :
    x ∈ yard r → ‖y - x‖ ≤ Real.exp (-p.B 281) → y ∈ yard r
  region (r : ℝ) : OpenRep (yard r)
  isClopen (r : ℝ) : IsClopen (yard r)
  margin {r s : ℝ} : r < s → r < 9 → ∃ K, KSet K ∧ yard r ⊆ K ∧ K ⊆ yard s

namespace YardLaws

variable [p : Params] [YardLaws] {x y d : AsymptoticVector3}

lemma add (hx : x ∈ yard r) (h : ‖d‖ ≤ Real.exp (-p.B 281)) : x + d ∈ yard r :=
  stable hx (by rwa [add_sub_cancel_left])

lemma mem_iff (h : ‖y - x‖ ≤ Real.exp (-p.B 281)) : x ∈ yard r ↔ y ∈ yard r :=
  ⟨fun hx => stable hx h, fun hy => stable hy ((norm_sub_rev ..).trans_le h)⟩

lemma size (hr : r < 9) (hx : x ∈ yard r) : ‖x‖ ≤ fieldCost :=
  bands.bounded _ (yard_band hr hx)

lemma size8 (hx : x ∈ yard 8) : ‖x‖ ≤ fieldCost := size (by norm_num) hx

lemma nonempty (hr : 1 ≤ r) : (yard r).Nonempty :=
  bands.puncture.mono (ReferenceMotion.band_one.trans (yard_mono hr))

end YardLaws
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
