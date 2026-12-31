module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Capsule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.DrumsAPI

/-!
# Capsule conditions

Reflecting proof (ADS chapter G). Conditions on the pre-wave field for
each dial, on a patch adequate for Yang-Mills calculations. We will
eventually need more, namely the gauge choice that produces this capsule
(in particular, we have to perturb it). But these conditions already
suffice for working on one wave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

variable [Capsule]

def kit (ξ : Dial) : Drums.Kit := ⟨drum, ink ξ, conn ξ⟩

structure Calm (ξ : Dial) : Prop where
  sound {x} (hx : x ∈ yard) : (kit ξ).SoundAt x
  wall {x} (hx : x ∈ yard) (he : z x = 0) : (kit ξ).WallAt (stress ξ) x
  gauge {x} (hx : x ∈ yard) : (kit ξ).gauge x = 0
  wave {x} (hx : x ∈ yard) : (kit ξ).wave x = 0
  tone {x} (hx : x ∈ yard) : (kit ξ).tone x = 0
  inverse {x} (hx : x ∈ yard) : Price 0 ((kit ξ).u x)
  fabric (σ θ) : yard.EqOn (kit ξ).g (wrap σ (stone ξ θ))

class OK : Prop where
  lam_price : Price 100 (lam - 1)
  yaw_price : Price 100 yaw
  calm {ξ} (hξ : Vol ξ) : Calm ξ
  conn_slow : Satin conn
  ink_slow : Satin ink
  u_slow : Satin (fun ξ => (kit ξ).u)
  poly_slow {n : ℕ} {f : Drums.Scalar} : Drums.Poly n f → Satin (fun ξ => f (kit ξ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule
