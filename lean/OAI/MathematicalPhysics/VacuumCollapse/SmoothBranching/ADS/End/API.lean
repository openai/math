module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Incoming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Runaway.InnerEndSingular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Kit

/-!
# From lower and upper inputs to visible collapse

Interface combining the gluing step with ADm (identification of the
predictable region; extensions; path and geodesic endpoints; singularity,
observers and visibility; echo clocks in the reflecting problem).
Interior records and wall records use the conclusions and are separate.

Compare `Build.API.build`. We also keep track of the horizon deadline and an
embedding through the deadline, useful to transport the wall stress.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.End

set_option autoImplicit false

public section

open ADS.Star Build Set
open scoped ContDiff

class API [CoreKit] : Prop where
  collapse {R k : ℕ} (hk : 30 ≤ k) (hR : k ≤ R)
      {c : Core} (hc : good R c)
      {f : Firmware} {scr : Script} {w : Obs.Dials}
      (obs : Obs.Kit f scr w c.T c.x c.decay c.gi c.ge c.h)
      {ℓ : ℝ} {L : Universe} {μ : V 3 → L.M} {b d : sph 2 → ℝ} {A : Upper}
      (lower : IsLower c ℓ L μ b)
      (upper : IsUpper k c ℓ b A d)
      (mark : ∀ θ : sph 2, L.mark (μ θ.val) = A.W.mark (tx 0 θ.val)) :
    ∃ (X : Universe) (r : Runaway X),
      X.MG ∧ X.data = L.data ∧ r.IsCollapse k ∧ r.WithWatch f scr w ∧
      (∀ window, Incoming L μ window → r.Back window) ∧
      r.d = d ∧
      ∃ U e, A.W.Good ((k : ℕ∞ω) + 1) U ∧ U ⊆ A.U ∧ {x ∈ A.K | A.u x ≤ 0} ⊆ U ∧
        A.W.Emb X.W ((k : ℕ∞ω) + 1) U r.D e

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.End
