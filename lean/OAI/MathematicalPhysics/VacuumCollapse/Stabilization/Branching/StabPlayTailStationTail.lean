module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Koba
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

/-!
# Tail optics: Hamiltonian estimates

The smooth station upgrade of the tail-ray chart estimates, and the
Hamiltonian error bound also with variation. See [V] H5.

Here it is essential that the wedge results can be used through any fixed
range of sector directions, by choosing an appropriate wedge (the smooth
region avoids the red ray itself).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Ultra SmoothBranching.Bichar Branching.Wedge SmoothBranching.Wedge Branching.Stab SmoothBranching.Stab Filter
open scoped Topology

namespace Stab.Take

variable {θ : Turf} (τ : Take θ) (u : Song θ)

/-- Frame with tangent from the slots. -/
def varFrame (σ : ℝ) : ℝ → Frame.Slot θ.a :=
  τ.frame + σ • fun t => (u.slots t).frame

/-- Hamiltonian in comoving coordinates, with varying fields, using actual
frame velocity. -/
def tkHam (σ t : ℝ) : Phase → ℝ :=
  Frame.comovingHam (τ.I + σ • τ.dI u.u) τ.rates t
    (τ.varFrame u σ t) (deriv (τ.varFrame u σ) t)

end Stab.Take

class Wedge.StationTailAPI [Stage] [Tracks] : Prop where
  base_ham {e : Cal.Env} {laser : Bool} {s : Show e.θ} (r : Rendered e laser s)
      {l₀ : Phase} (hp : 0 < l₀.2 0) (ha : sp l₀.1 ≠ 0)
      {t : Hy ℝ} {l : Hy Phase} (ht : Near atBot t) (hl : Near (𝓝 l₀) l) :
    AllJetAt .base (Real.exp (0.44 * e.θ.α * s.rates.κ * t))
      (Function.uncurry (Frame.movingH s.site.i s.rates s.frame)) (t,l)
  tail {e : Cal.Env} {laser : Bool} {s : Show e.θ} (r : Rendered e laser s)
      {l₀ : Phase} (hp : 0 < l₀.2 0) (ha : sp l₀.1 ≠ 0)
      {t : Hy ℝ} {l : Hy Phase} (ht : Near atBot t) (hl : Near (𝓝 l₀) l) :
    Koba.TailJet s.site.i s.rates s.frame (s.rates.gain e.θ.a) t l
  ham {e : Cal.Env} {laser : Bool} {s : Show e.θ} (r : Rendered e laser s)
      {B : Budget} {A : Hy (ℝ → ℝ)} {lo : ℝ}
      {u : Hy (Song e.θ)} (hu : WInput B s.toTake lo u A) (hr : Ev (u.rates = 0))
      {l₀ : Phase} (hp : 0 < l₀.2 0) (ha : sp l₀.1 ≠ 0)
      {t : Hy ℝ} {l : Hy Phase} (ht : Near atBot t) (hl : Near (𝓝 l₀) l) :
    TJetAt B (A t) (Real.exp (0.44 * e.θ.α * s.rates.κ * t))
      (fun σ => Function.uncurry (s.tkHam u σ)) (t, l)

namespace Stab.Stage.Rendered

export Wedge.StationTailAPI (base_ham tail ham)
end Stab.Stage.Rendered

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
