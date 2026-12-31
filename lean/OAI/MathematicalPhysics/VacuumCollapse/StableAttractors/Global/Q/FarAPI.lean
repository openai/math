module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Exterior.FarExterior
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Past.FarAF -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.FarStable

-- internal

/-!
# Reference exterior and far evolution (interface)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

public section
noncomputable section

open Set

/-- From the normalized double null vacuum collar, construct the
reference exterior and ensure gate stability ([V] Q4–5, Q7). -/
theorem exists_exterior {r : ℝ} (r_pos : 0 < r) (r_lt : r < 1)
    {h : X 4 → Mat 4} (dn : Opt.DNOn 50000 h (Opt.band r))
    (normal : ∀ x ∈ base (Opt.band r), uncY x = 0 → Opt.Normal h x) :
    ∃ e : Exterior, e.Ready ∧ e.width ≤ r ∧ EqOn e.h h (base (Opt.band e.width)) := /-impl-/ by
  obtain ⟨s, V, w, T, M, g, hg, hw, he⟩ := Past.metric_world r_pos r_lt dn normal
  let e := Past.exterior w T M g
  have sub : tube e.shape ⊆ tube s := tube_mono hg.covers
  have model : e.Model V := {
    width_pos := hg.width_pos
    width_lt := hg.width_lt
    start_gt := hg.start_gt
    dn := fun _ hx => hg.dn _ (hg.covers hx)
    mass_pos := half_pos hg.mass_pos
    tail := fun hd hx => hg.tail hd hx
    coords := Past.coords M
    af := hg.af
    sol := ⟨fun _ hx => hg.sol.smooth _ (sub hx), fun _ hx => hg.sol.perfect _ (sub hx)⟩
    match_metric := fun _ hx => hg.metrics _ (sub hx)
    rad := hg.radial
    normalized := fun _ hx h0 =>
      have a := hg.gauge (sub hx) h0
      ⟨funext a.b_eq, by funext i j; simp [DN.horiz, Mat.one, a.E_eq]⟩
    bounds := hg.bounds
  }
  exact ⟨e, model.ready, hw, he⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
