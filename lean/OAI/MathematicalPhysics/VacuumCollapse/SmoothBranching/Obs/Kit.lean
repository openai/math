module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Control
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Headline

/-!
# Observable guarantees on chamber metrics

Part of the interface shared by the asymptotically flat and reflecting examples.
Includes
* on I, the Jacobi conclusions and the two synchronized clocks,
  in spacetimes with that chamber and the exit alternative;
* on E, the frequency-gain estimates for light rays that stay in
  the chamber on the predictable side, together with angular statistics
  in generator labels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false
@[expose] public section

open Filter Graph

structure Kit (f : Firmware) (scr : Script) (w : Dials)
    (T : ℝ) (x : V 3) (d : ℝ) (gi ge : Emitter.MatField) (G : Horizon) : Prop where
  firmware : f.Valid
  allows : f.Allows scr
  valid : w.Valid f
  stride : w.T = T
  decay : d = f.d
  aj : AJInputs f scr ⟨World.disk, T, x, d⟩ w.i gi
  windows : w.Windows gi ge
  cert : ∃ X : Expansion, X.Valid w scr ge G

lemma Kit.calm {f scr w T x d gi ge G} (kit : Kit f scr w T x d gi ge G) : EGain.Calm ge T := by
  rw [← kit.stride]
  obtain ⟨_, h⟩ := kit.cert
  exact ⟨_, _, h.ready.tame⟩

open EngineConfig Control Chambers EmitterStart Closed

class Kits [EngineConfig] [Control] [Chambers] [EmitterStart] [Closed.Passage] : Prop where
  have_kit : ∀ᶠ n in atTop, Kit fw script dials period x d (gi n) (ge n) (Closed.Passage.h n)

open World

/-- Observable conclusions applied on the asymptotically flat side.
This gives the emitters to take in `World.Workspace.WinsA`. -/
class Wins [Chambers] [Closed.Passage] [Worlds] [Skies] [Strips] [EmitterStart]
    [EngineConfig] [Control] : Prop where
  success : ∀ᶠ n in atTop,
    let w := Worlds.w n
    let G := Closed.Passage.h n
    let s := Strips.s n
    let F := Skies.sky n
    let B := w.preA G s
    let M := B ∩ w.P
    ∃ (a : Bool → ℝ) (γ : Bool → ℝ → Tangent w.N),
      (∀ i, w.Chip EmitterStart.profile M true i (a i) (γ i)) ∧
      TrackerPair w EmitterStart.profile M γ ∧
      Conclusion fw EngineConfig.script dials w.g M w.h B (w.cylinder G s)
        (F.listen B) (a false) γ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
