module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Beacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonComparison

/-!
# Beacon signals with the strict edge

Transfer of anchor clearance across weak comparisons around a periodic
geometry (or at many centers). Xc5, clearance component.

Assumes the edge has already been transferred; in particular we are not
building the edge, or transferring its finite-past property here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter World Bichar Ultra
open scoped Topology Matrix.Norms.Elementwise

/-- Signals from the beacon not restricted to period seams. -/
def Served (g : Met) (x : V 3) (q : V 4) : Prop :=
  ∃ t, (Lor.ofSlice g).Chron (shell rim stop) (tx t x) q

/-- Comparison at a time center about a strict sheet with anchor signals.
Metric comparisons on the chamber but weak comparison only needed near
the model sheet. -/
structure ClearanceWindow (g : Hy Met) (c : Hy Corr) (h : Hy Sheet)
    (τ : Hy ℝ) (g₀ : Met) (h₀ : Sheet) (U : Set (V 4)) (x : V 3) : Prop
    extends Sheet.Window g c τ g₀ h₀ U where
  metric : TendstoLocallyUniformlyOn (fun i => shift (@τ i) (@g i)) g₀ uf (shell rim stop)
  tracks : Sheet.Tracks 1 (h.corrected c) τ h₀
  setup : Setup g₀ rim stop
  inShell : h₀.InShell rim stop
  periodic : ∃ P₀, h₀.Periodic g₀ P₀
  strict : h₀.Strict g₀ 1 0
  clearance : Clearance g₀ h₀.gap x

class ClearanceAPI : Prop where
  /-- Reduces the post-band requirement for clearance at a periodic
  geometry to pointwise reachability. -/
  of_edge {P : ℝ} {g : Met} {h : Sheet} {x : V 3}
      (setup : Setup g rim stop)
      (edge : h.Edge g rim stop)
      (periodic : h.Periodic g P)
      (vertical : Vertical g x)
      (prod : ∀ q ∈ shell rim stop, 0 < h.gap q → Served g x q) :
      Clearance g h.gap x

  /-- Center-shifted signals. -/
  move {g : Met} {h : Sheet} {x : V 3} (hc : Clearance g h.gap x) (τ : ℝ) :
      Clearance (shift τ g) (h.shift τ).gap x

  /-- Transfer (given the edge). -/
  tracks {g : Hy Met} (c : Hy Corr) {h : Hy Sheet} {P : Hy ℝ} {x : V 3}
      (setup : Ev (Setup g rim stop))
      (edge : Ev (h.Edge g rim stop))
      (periodic : Ev (h.Periodic g P))
      (compare : ∀ τ : Hy ℝ, ∃ g₀ h₀ U, ClearanceWindow g c h τ g₀ h₀ U x) :
      Ev (Clearance g h.gap x)

namespace Clearance

export ClearanceAPI (of_edge move tracks)

variable {g : Met} {gap : V 4 → ℝ} {x : V 3} {q : V 4}

theorem served (hc : Clearance g gap x) (hq : q ∈ shell rim stop) (hpos : 0 < gap q) :
    Served g x q := by
  obtain ⟨_, -, h⟩ := hc.bands _ hpos
  exact ⟨_, (h q hq).2 le_rfl⟩

end Clearance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
