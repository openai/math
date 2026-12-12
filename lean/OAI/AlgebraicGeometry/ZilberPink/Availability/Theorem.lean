module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridFamily
public import OAI.AlgebraicGeometry.ZilberPink.Availability.AvailabilityImplication
public import OAI.AlgebraicGeometry.ZilberPink.Availability.CertifiedArcs
import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.GridMeasurements
import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.Construction

/-!
Availability, with grid and transport.
-/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Grid Transport Nonstandard

theorem live [Tangent.Current] (tr : GridSynchronization) : Live := by
  obtain ⟨c,a,g⟩ := Grid.gridworks
  unfold GridSynchronization at tr
  unfold Live
  eventually M =>
  intro _ _
  have a' : 1 ≤ (c : ★ℝ) := by exact_mod_cast a
  have low : (c : ★ℝ)+1 ≤ 8*((c+3 : ℕ) : ★ℝ) := by push_cast; linarith
  refine ⟨c+3,OrientationData.margin,_,?_,(by linarith : (1:★ℝ) ≤ c+1).trans low, ?_⟩
  · exact (Limited.ofNat _).mul (Limited.natCast _)
  intro S s d
  have gg := ‡g
  obtain ⟨R,L,b⟩ := ‡tr s (low.trans d) gg
  obtain ⟨p⟩ := ‡patchbay S s
  exact ⟨_, ‡live_rig _ d (‡GridFamily.moored R p L a) (‡GridFamily.resonant R p L b)⟩

theorem arithmeticAvailability [Tangent.Current] [HodgeMetric.Rules] (nearOrbit : HodgeMetric.DeligneBound)
    (tr : GridSynchronization) : ArcCertification ∧ GenerationImpliesAvailability :=
  ⟨certifyArcs nearOrbit,availableOfGeneration (certifyArcs nearOrbit) (live tr)⟩

end OAI.AlgebraicGeometry.ZilberPink.Availability
