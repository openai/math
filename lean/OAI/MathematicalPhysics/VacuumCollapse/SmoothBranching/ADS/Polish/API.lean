module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerPort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GlossAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectDataScale

/-!
# From an upper guide to a persistent optical box

Given a roof on a folded corner, its compact footprint is suitable
for `Sweep.Gloss.polish`. After that perturbation of the spacetime, we
can find the optical function, cap the box and read out a new deadline
continuously, retaining the lift of smooth regularity required to
glue to the perturbed singular core.

Here we only need cleanliness of the core and a perturbed Wall having
already been obtained. It is up to callers to show the data are indeed
compatible and close enough to apply Gloss, and to extract stability of
boundary readings from the Wall and deadline.

See ADl2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Polish

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open Ultra

/-- Preparation for a Gloss invocation. -/
structure Ready (j : ℕ) (f : Shoe) (c : Star.Core) (R : Roof) : Prop where
  drained : Sweep.Drained .unit R.W.h (R.K c.sec)
  pane : ∃ U, R.K c.sec ⊆ U ∧ U ⊆ R.U ∧ R.W.Pane j U
  bottom (z : V 3) : tx 0 z ∈ R.K c.sec ↔ z ∈ Roof.shell c.sec
  edge (θ : sph 2) : tx 0 θ.val ∈ R.K c.sec
  base : Continuous f.base
  gap (θ : sph 2) : f.base θ < R.deadline θ

class API : Prop where
  prep {j q : ℕ} (hj : 30 ≤ j) (hq : j ≤ q)
    {f : Shoe} (hf : f.Valid)
    {c : Star.Core} (hc : Star.Clean q c)
    {R : Roof} {d : Data} (hR : R.Valid j f c.sec d) :
    Ready j f c R

  upper {r k j q : ℕ} (hr : 30 ≤ r) (hk : r + 3 ≤ k) (hj : r + 5 ≤ j) (hq : j ≤ q)
    {f : Shoe} (hf : f.Valid)
    {c : Star.Core} (hc : Star.Clean q c)
    {R : Roof} {d : Data} (hR : R.Valid j f c.sec d)
    {c' : Hy Star.Core} (hc' : Ev (Star.Clean q c'))
    (ht : Star.Core.Tends q uf @c' c)
    {ℓ : ℝ} {W' : Hy (Wall (flat 4))} {D : Set (V 4)}
    (hp : Sweep.Polished k R.W (R.K c.sec) (c'.fold.scale ℓ) W' D) :
    ∃ (A : Hy Build.Upper) (e : Hy (sph 2 → ℝ)),
      Ev (Build.IsUpper r c' ℓ f.base A e ∧ A.W = W' ∧ A.U = D ∧
        Cd (sph 2) line r e ∧ ∀ θ, f.base θ < e θ) ∧
      ∀ θ, TendsMCAt (sph 2) line r uf @e R.deadline θ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Polish
