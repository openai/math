module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.ScopeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Tent.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Play.Ray.Jordan

/-!
# Adjoints on the played chamber

See Hj5. The adjoint obstruction test here assumes we have already
been able to fill the adjoint over the punctured domain in the form
of a gauge. The proof will include justifying integration by parts
in spite of possible singular behavior as we approach the missing ray.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Adj

set_option autoImplicit false

@[expose] public section
noncomputable section

open Distr Wedge Play.Ray EAlg
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

class IBPAPI [Tracks] [Stage] [Cusp.Engine] [Gear.Climate] [Cal.SiteCore] : Prop where
  annihilate {e n} {b : Scope e n} (ok : b.OK) (roof : Tent.Roof b) (listen : b.Listen)
    {z : ℂ} (nz : z ≠ 0)
    {v : Cx (V n)} (eigen : ∀ w a, b.A a ⬝ᵥ v w = a ⬝ᵥ v (w * z))
    {X : Sq (Cx (V 4 → V 4))}
    (rear : ∀ w, Tent.Rear b (b.hSend (v w)) (X w))
    (echo : ∀ w, ∀ x ∈ b.punctured,
      (fun y => X (w * z) (y + tx b.P 0)) =ᵈ[x] Real.exp (2 * b.P) • X w)
    {M : Mold} (vocal : Vocal b.s b.τ M)
    {u : Cx (V n)} (lift : JordanLift b.τ M z (Cx.map b.mode u)) :
    u.re ⬝ᵥ v.re = u.im ⬝ᵥ v.im

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Adj
