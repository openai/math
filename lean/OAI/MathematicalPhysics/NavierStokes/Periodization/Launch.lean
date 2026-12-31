module

public import OAI.MathematicalPhysics.NavierStokes.Periodization.PhysicalCriterion
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Construction
import OAI.MathematicalPhysics.NavierStokes.Periodization.Cascade
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.Game
import OAI.MathematicalPhysics.NavierStokes.StableCascade.LocalizationLaunch

/-! # Choosing one launch for every sufficiently separated period lattice -/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set
open scoped FastVector

open StableCascade PhysicalRecovery Board

theorem launches [Construction] : PeriodicLaunches := by
  obtain ⟨M, whole⟩ := game
  obtain ⟨N, periodic⟩ := periodic_game
  obtain ⟨p, hp, C, c, f, wins⟩ := Construction.builds fun k => max (M k) (N k)
  have budget (i) (hi : i ≤ max (M p.k) (N p.k)) :=
    (pow_le_pow_right₀ p.one_le_P hi).trans hp
  obtain ⟨σ, -, hσ, play⟩ := whole p (budget _ (le_max_left ..)) p.ε p.ε_pos.le
  obtain ⟨τ, -, hτ, field⟩ := periodic p (budget _ (le_max_right ..)) p.ε p.ε_pos.le
  obtain ⟨s, hs, launch⟩ := wins.seed c
  have test life v w (reg : DriftRegular p.ν p.k σ life v w) (h : s.Accepts p.k (v 0)) :
      ∃ e, Steps p life v e := by
    obtain ⟨_, inv⟩ := play _ _ _ reg (hs.start _ h)
    have run := wins.run c inv le_rfl ((launch _).2 v h)
    exact ⟨epochs p _, rfl, fun q => (run q).transfer⟩
  intro ν hν n
  let r := ν / p.ν
  have hr : 0 < r := div_pos hν p.ν_pos
  have units : p.ν * r = ν := mul_div_cancel₀ _ p.ν_pos.ne'
  have datum := Launch.compact_in_launch hs (hσ p.ε_pos) test hr n
  rw [units] at datum
  obtain ⟨a, sol, smooth, compact, moments, accept, stable, balls⟩ := datum
  let b := r⁻¹ • (a : R3 → R3)
  obtain ⟨R, pos, large, off⟩ := support_radius compact p.R
  have zero : ∀ x, R < ‖x‖ → b x = 0 := fun x h => by simp [b, off x h]
  refine ⟨a, ⟨sol, smooth, compact, moments, stable, balls⟩, _, p.ν_pos, r, hr, units.symm,
    p.k, 4 * R, by positivity, τ, hτ p.ε_pos, ?_⟩
  intro Γ sep life v w reg init per
  let L : Cover p := ⟨Γ, sep.mono (by linarith)⟩
  have start := lift_start L (periodize_germ pos zero sep) (hs.start _ accept)
  obtain ⟨_, inv⟩ := field L _ _ _ reg per (init.symm ▸ start)
  apply lifespan_le wins c reg le_rfl inv
  apply launch_of_germs wins _ ((launch _).2 (fun _ => b) accept)
  intro x hx
  rw [init]
  unfold d at hx
  exact center_germ pos zero sep (by linarith)

end OAI.MathematicalPhysics.NavierStokes.Periodization
