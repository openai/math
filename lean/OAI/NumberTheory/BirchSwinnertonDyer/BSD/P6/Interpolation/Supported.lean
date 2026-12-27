module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Relative


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open Common
open scoped Topology ComplexOrder


variable (E : EC ℚ)

/-- Calibration for any geometrically isogenous pair. -/
theorem calibrate_any (T₀ T₁ : EC ℚ) (h : T₀.GeomIsogenous T₁.toGS)
    (h₀ : T₀.rank = 0) (h₁ : T₁.rank = 1) : Goal T₀ ∧ Goal T₁ :=
  calibrate _ _ ⟨h,h₀,h₁,T₁.peer⟩

/-- Via one twist. -/
theorem bsd_one : Goal E := by
  obtain ⟨T,he,ht,_⟩ := E.peer_except (Star.E 1)
  exact one_twist _ _ he ht

/-- Via two twists. -/
theorem bsd_two : Goal E := by
  obtain ⟨T₀,T₁,he,_,t⟩ := (via_twists_ranks E).2
  exact (two_twists _ _ _ he t).1

/-- Variant with any geometrically isogenous pair of ranks
zero and one in place of the fixed pair. -/
theorem bsd_via_any_pair (F G : EC ℚ) (p : Coupled F G) : Goal E := by
  obtain ⟨T,he,ht,_⟩ := E.peer_except F
  exact one_twist_of_pair _ _ _ _ p he ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
