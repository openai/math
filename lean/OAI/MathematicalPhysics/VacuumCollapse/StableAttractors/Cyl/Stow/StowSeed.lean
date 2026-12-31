module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.SeedData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyNoTop

/-!
# Local theorem from a Stow seed

Interface at the handoff from Course. The analytic hypotheses in
`SeedData` are combined with the geometric ones here; no field or parameter
uniformity is needed. The conclusion from such a seed (`Seed.stable_inner`)
is in `Sixth.Stow.Result`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow

set_option autoImplicit false

open Set

def Candidate.model (p : Candidate) (h : Horizon) : Model where
  L := p.L
  c := p.c
  scl := p.scl
  g := p.metric
  H := h

/-- Fixed levels and approximate rate as in `LocalResult`, with J much
bigger than M. -/
structure Size (M J : ℕ) (κ : ℝ) : Prop where
  Mbig : 1000 ≤ M
  Jbig : 1000 * M ≤ J
  kappa : κ ∈ Ioo (0 : ℝ) 0.001
  rate : |1/2 + 1/κ - 0.8 * J| < 2

/-- Bundle analytic seed with hypotheses from Course. Includes that
D (through which reduced equation holds on exterior) contains a layer
past the horizon, and a periodic annular passage height outside W. -/
structure Seed (p : Candidate) (h : Horizon) (q : Orbit) (M J : ℕ) (κ δ : ℝ)
    (W D : Set (X 4)) : Prop where
  pass : p.Pass M J W D
  good : Good 0 p.metric
  geo : LocalGeo (p.model h) q M κ δ
  horizon : Periodic h p.L
  through : ∃ a > 0, ∀ x ∈ tube 1, -a ≤ gap h x → x ∈ D
  passage : ∃ f : X 4 → ℝ, Periodic f p.L ∧
    ∀ x ∈ tube 1, x ∉ interior W → Wave.ClockAt (p.metric .inner x) f x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow
