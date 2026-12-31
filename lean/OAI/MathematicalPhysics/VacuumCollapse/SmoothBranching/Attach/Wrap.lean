module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Bend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Cuts.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.HostAdapter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTrims
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Supplement

/-!
# Two uses of wrapping in A

* After cuts on the attached geometry, we can wrap through the
  fold. We get `WrappedStation`, a quiet cap with specified marking
  through zero aperture on fold data.
* We can go from a wrapped configuration to deck. This prepares
  the A attachment; it can also be used **again** after perturbation,
  for a witness using those particular caps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false

@[expose] public section
noncomputable section

class WrappedStation [Target] [ECore] [Portal] [Cuts.Form] : Prop where
  ready : ∃ α, Wrapped (Target.r + 20000) Portal.d.m Portal.d.R
    (fun θ => ECore.Γ.r (0, θ)) Cuts.Form.futureData Cuts.Form.futureX α

lemma Wrapped.of_le {j k m R f d x α} (w : Wrapped k m R f d x α) (hj : j ≤ k) :
    Wrapped j m R f d x α := { w with
  smooth := w.smooth.of_le (by exact_mod_cast hj)
  cap := by
    obtain ⟨c, K, h, hf, ha⟩ := w.cap
    exact ⟨c, K, h, hf.of_le (by exact_mod_cast hj), ha⟩ }

open Host

class WrapAPI : Prop where
  wrap {k m R f d x α} (w : Wrapped (k + 20000) m R f d x α)
      {ε : ℝ} (he : 0 < ε) :
    ∃ a c K h,
      let v := wrapKite m R d x α a c K h
      let G := bow a h
      a < ε ∧ v.Ok (k + 13000) ∧ G.Ok v (k + 13000) ∧
        ∃ Δ T l b, Adapter.Report v G k Δ T l ε b ∧
          b.B.Opt f ∧ ∀ z, b.B.A z < b.B.hi → -ε < α (x z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach
