module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Statement
import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Archimedean
import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.DeckAction
import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Poles
import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Convergence

/-!
# Elementary step theorem
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Grid VolumeComparison
open Adapter PeriodCalibration
open Filter Real Equiv
open scoped _root_.Topology Matrix.Norms.L2Operator Alphabet UpperHalfPlane

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
    {G : Type} [Group G] {F : MarkedSystems.Torsor P.A G}
theorem walk : Walk := by
  obtain ⟨c,r,lo⟩ := (race.and (eventually_gt_atTop 0)).exists
  refine ⟨100*c,by omega,?_⟩
  intro E _ P h G _ _ F L ρ
  let := Fintype.ofFinite G
  obtain ⟨o⟩ := shoe F
  refine ⟨o.pair c ρ,?_⟩
  constructor
  · exact fun hx hy => o.pair_deck h c ρ hx hy
  · intro x
    funext l i d
    exact o.toe_self _ (Nat.le_mul_of_pos_left d lo) x
  · exact fun hx hy _ _ _ => o.toe_hol _ _ _ hx hy
  · exact fun hx => EndpointData.pole h o lo ρ hx
  · intro σ s U p δ β m x y
    obtain ⟨a,b⟩ := r h o ρ m x y
    exact ⟨fun _ _ _ hi => a _ _ _ (le_trans (by exact_mod_cast show c ≤ 100*c by omega) hi),b⟩
  · intro ι v tax p q f g wf wg mf mg
    exact o.arithmetic h lo ρ tax wf wg mf mg

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
