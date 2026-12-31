module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Pulse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Price

/-!
# The reference pulse

Finite-precision reading of the launch estimates (ADb1–ADb3).
In addition to `FlotillaBase` we ask our probe builder for an angular
energy lower bound (`PowerAPI`). Every flagship candidate will pass
the pulse tests; in the end we use this at the successful reference shot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch

set_option autoImplicit false

noncomputable section

open Ultra Filter Years Canvas Align
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

public class PowerAPI [Request] [Design] [Scene] [Dial] [Arenas] [Flotilla] : Prop where
  angle {p : Hy Dial.V} : Ev (‖p‖ ≤ 1) → Ev (∃ θ : V 3, rad θ = 1 ∧
    r0 ≤ launchDensity (flagshipZ p) arena.fill r0 θ)

public class PulseAPI [Request] [Design] [Scene] [Dial] [Flotilla] : Prop where
  pulse : Ev (∀ p : Dial.V, ‖p‖ ≤ 1 → ∀ j ≤ Request.k, Pulse j m r0 (flagshipZ p))

open scoped Price

private theorem eps_pos (k : ℕ) : 0 < Pulse.eps k := by
  unfold Pulse.eps
  positivity

variable [Request] [Design] [Scene] [Sparse]

private theorem budget (k : ℕ) {x : Hy ℝ} (h : x ≲[b0] m) :
    Ev (x ≤ m ^ (1 - Pulse.eps k)) := by
  price [h, eps_pos k]

private theorem small (k : ℕ) {x : Hy ℝ} (h : x ≲[Budget.base] M ^ (0.4 : ℝ)) :
    Ev (x ≤ Pulse.eps k) := by
  price [h, eps_pos k]

variable [Dial] [Arenas] [Flotilla] [ArenaAPI] [FlotillaBase] [PowerAPI]

private theorem mark (k : ℕ) {p : Hy Dial.V} (hp : Ev (‖p‖ ≤ 1)) :
    Ev (Pulse k m r0 (flagshipZ p)) := by
  have inner : Ev (m ^ Pulse.eps k ≤ r0) := by price [eps_pos k]
  have outer : Ev (r0 ≤ Pulse.eps k) := by price [eps_pos k]
  have sub : Ev (sparkSlab ⊆ short) := by
    refine .of_forall fun h => ⟨?_, h.2⟩
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h.1, r0_pos]
  have a := ArenaAPI.alignment .cap
  have z := FlotillaBase.spark hp
  have close : Ev (∀ q ∈ sparkSlab,
      jnorm k (arena.fill - emptyMetric) q ≤ Pulse.eps k) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h =>
      small k (a.fill_close ((sub.and h).mono fun s => s.1 s.2) k).bound
  have away : Ev (∀ q ∈ sparkSlab, r0/8 ≤ |u q| →
      jnorm k (flagshipZ p - arena.fill) q ≤ m ^ (1 - Pulse.eps k)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => ev_imp.mpr fun v =>
      budget k ((z.cost h).away v k).bound
  have front : Ev (∀ q ∈ sparkSlab, |u q| ≤ r0/4 →
      jnorm k ((flagshipZ p - arena.fill) ∘ chart q) 0 ≤ m ^ (1 - Pulse.eps k)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => ev_imp.mpr fun v =>
      budget k ((z.cost h).front v k).bound
  filter_upwards [inner, outer, sub, z.valid, a.fill_basic, close, away, front, PowerAPI.angle hp]
    with i h₁ h₂ s v c sm aw fr sig
  exact ⟨arena.fill, m_pos, h₁, h₂, v, fun q h => c q (s h), sm, aw, fr, sig⟩

public theorem pulseAPI : PulseAPI where
  pulse := ev_forall.mpr fun p => ev_imp.mpr fun hp => by
    suffices ∀ n : ℕ, Ev (∀ j ≤ n, Pulse j m r0 (flagshipZ p)) from this Request.k
    intro n
    induction n with
    | zero =>
      filter_upwards [mark 0 hp] with i h j le
      simpa only [Nat.eq_zero_of_le_zero le]
    | succ n ih =>
      filter_upwards [ih, mark (n+1) hp] with i h v j le
      rcases le.eq_or_lt with e|lt
      · exact e ▸ v
      · exact h j (Nat.le_of_lt_succ lt)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Launch.pulseAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch
