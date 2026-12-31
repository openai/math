module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ripple.Waft
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Row

/-!
# Mask incidence month
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open LatticeModifications Sweep

open MeasureTheory Peak

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
 {μ : Measure G} [IsFiniteMeasureOnCompacts μ]

/-- Positive-mass convention. -/
abbrev Plump (Ω : Jordan μ) : Prop := 0 < μ.real Ω

/-- Positive and inside the allowed region. -/
def Thick (V : Set G) (Ω : Jordan μ) : Prop :=
  Plump Ω ∧ (Ω : Set G) ⊆ V

omit [IsFiniteMeasureOnCompacts μ] in
lemma Thick.drop {V : Set G} {Ω : Jordan μ} (h : Thick V Ω)
    {p : Finpartition Ω} {k} (m : k ∈ drops p) : Thick V k := by
  obtain ⟨s,pos⟩ := mem_drops.mp m
  exact ⟨pos,Set.Subset.trans (show (k : Set G) ⊆ Ω from p.le s) h.2⟩

variable (V : Set G)

/-- A fitted polynomial on every thick mask. -/
def Pattern (d : ℕ) (r : Jordan μ → Ripple) : Prop :=
  ∀ Ω, Thick V Ω → ∃ p, (r Ω).Fits p ∧ p.totalDegree ≤ d

/-- Consistent under subdivisions of masks, on a wet slope. -/
def Consistent (r : Jordan μ → Ripple) : Prop :=
  ∀ Ω (h : Thick V Ω) (p : Finpartition Ω), ∃ c, Ripple.Pools r Ω c (row h.1 p)

/-- Seek accuracy ε in reading z on a mask. Subdivide it. On each
contributing piece some static width slope suffices, giving accuracy
for all small enough apertures. -/
def Kindled (r : Jordan μ → Ripple) (z : ℂ) : Prop :=
  ∀ Ω, Thick V Ω → ∀ ε, 0 < ε → ∃ p : Finpartition Ω, ∀ k ∈ drops p,
    ∃ c, (r k).Wet c (fun u => dist u z ≤ ε)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
