module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst

/-!
# Recipes for single waves

Rather than remembering the full construction and symmetry of the
palette everywhere, the launch calculation can use this simpler
parametrization:
* a linear phase in the wall coordinates `u, Y`, with normalized
  longitudinal and angular frequencies;
* a polarization vector.

See also `Catalyst.Theory` (averaging over recipes).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

variable [Zoom]

/-- Longitudinal frequency, angular frequency, polarization.
All normalized to cost at least 0. -/
abbrev Recipe := (K × (Fin 3 → K)) × (Fin 3 → K)

namespace Recipe

variable (R : Recipe)

abbrev b : K := R.1.1
abbrev d : Fin 3 → K := R.1.2
abbrev v : Fin 3 → K := R.2

/-- Phase in terms of wall time u and wall-angle coordinate Y. -/
def phase (r : ℝ) (u : K) (Y : Fin 3 → K) : K :=
  mon (-r) * R.b * u + mon (-(r * (51/100))) * (R.d ⬝ᵥ Y)

/-- Antipodal conjugation of recipe data. -/
def turn : Recipe := ((R.b, -R.d), R.v)

end Recipe

/-- The allowed recipes. -/
def Boll : Set Recipe :=
  {R | ExactPrice 0 R.b ∧ Price 0 R.d ∧ Price 0 R.v}

namespace Recipe

theorem turn_turn (R : Recipe) : R.turn.turn = R := by simp [turn, b, d, v]

theorem phase_turn (R : Recipe) (r : ℝ) (u : K) (Y : Fin 3 → K) :
    R.turn.phase r u Y = R.phase r u (-Y) := by simp [turn, phase, b, d]

theorem turn_mem {R : Recipe} (h : R ∈ Boll) : R.turn ∈ Boll :=
  ⟨h.1,h.2.1.neg,h.2.2⟩

theorem price {R : Recipe} (h : R ∈ Boll) : Price 0 R :=
  ⟨⟨h.1.1,h.2.1⟩,h.2.2⟩

theorem disc_subset {R : Recipe} (h : R ∈ Boll) : disc 0 R ⊆ Boll := by
  intro S hs
  obtain ⟨q,hq,e⟩ := hs
  rw [← add_sub_cancel R S]
  exact ⟨h.1.add ⟨q,hq,e.1.1⟩, h.2.1.add (e.1.2.mono hq.le), h.2.2.add (e.2.mono hq.le)⟩

end Recipe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst
