module

public import OAI.NumberTheory.Langlands.RectangularProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

/-! Rectangular profiles on tape boxes. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open TimeGroup

namespace Box

open MeasureTheory.Langlands

variable {G : Type*} {L : ℝ} (B : Box L) {s : Set G}

/-- Open-band strip (function representative used for separation). -/
def interiorBar (s : Set G) : TimeGroup G → ℝ :=
  {z | z.1.toAdd ∈ B.band.interior ∧ z.2 ∈ s}.indicator (fun _ ↦ B.age)

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]

/-- Strip on a box and a label set. -/
def bar (hs : MeasurableSet s) : Profile G :=
  Profile.bar B.band.lo B.band.hi hs B.age

/-- Whole-box profile. -/
def profile : Profile G :=
  B.bar .univ

variable [Group G] [BorelSpace G] [IsTopologicalGroup G]

lemma mass_bar (hs : MeasurableSet s) :
    (B.bar hs).mass = B.mass * (haarProb G).real s := by
  rw [bar, Profile.mass_bar, max_eq_left (sub_nonneg.mpr B.band.lt.le),
    max_eq_left B.pos.le, mul_comm _ B.age, ← mul_assoc]
  rfl

lemma mass_profile : (B.profile (G := G)).mass = B.mass := by
  simp [profile, mass_bar]

end Box
end OAI.NumberTheory.Langlands.ArithmeticIntersections
