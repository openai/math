module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Roster
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Data
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual

open scoped Names

open_stabilization_methods

/-!
# Comparison on interior patches

Exact agreement of a trial with stages of its construction:
on the shrinking chamber (before canonicalization), on the cap (before
continuing to the chamber), and on the wedge (before filling to the cap).
In particular this transports the wedge equation onto our actual theater.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Set

/-- Comparison with a band based on the same scene. -/
structure Same {θ : Turf} (τ : Take θ) (b : Band θ) (s : Set (V 4)) : Prop where
  slots : τ.slots = b.slots
  tape : τ.tape = b.tape
  u : EqOn τ.u.uncurry b.u.uncurry s
  jet (k : ℕ) (hk : k < θ.sound) :
    EqOn (iteratedFDeriv ℝ k τ.u.uncurry) (iteratedFDeriv ℝ k b.u.uncurry) s
  j2 : EqOn τ.u.j2.uncurry b.u.j2.uncurry s
  env : τ.scene.env τ.u = τ.scene.env b.u
  denv (v : Ground (Ten ℝ)) : τ.scene.denv τ.u v = τ.scene.denv b.u v
  lc : EqOn (τ.scene.lc τ.u).uncurry (τ.scene.lc b.u).uncurry s

variable [Keys] [Port.Control.Base] [Album.Base] [Piano] [Requested] [Optics.Booth]
  [Aperture.Data] [Fill.Rim] [Next.West] [Fill.Data] {e : Cal.Env}

structure Compare (p : Hy (Cue e)) (N : Theater e) : Prop where
  west : Ev (Same N.τ ((Next.West.arc e).fn p) N.R.chamber)
  fill : Ev (Same N.τ ((Fill.arc e).fn p) (closure N.cap))
  aperture : Ev (Same N.τ ((Aperture.band e).fn p) (closure N.wedge))

class CompareAPI : Prop where
  compare {e : Cal.Env} {p : Hy (Cue e)} {z : Hy ℂ} {pin : Prop}
    (h : Active p z pin) : Compare p (hall p z pin)

namespace Active

export CompareAPI (compare)
end Active

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual
