module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon.Song

/-!
# Lyric

Our way out from the tangent station: continuous motion followed
through the chamber (for the crease also with jump rules for the marks).
See Ae, Ak3, Id2–3.

Very close to departure we use rank: the pin detunes at positive
rate. Globally we have continuity through the high order for walks.
That is enough for moving slowly along the Lyric, epoch by epoch,
during the attachment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false
@[expose] public section
noncomputable section

open Setup Cyl Bichar Filter
open scoped Topology

/-- Behavior at and along the near end of the path.

* The readout on the centered device has a positive derivative.
  Its state also has a derivative.
* From near-positive times we obtain the detuned device bridge
  through to a split upper orbit.
* For the crease, we have a trial ray at the mark with favorable
  offset rate.
-/
structure Onset [Setup] [Lyric] (e : Phase) (d : Pin.Device) : Prop where
  tangent : Cal.Tangency z p g e
  centered : d.Centered (ge g) P (Pin.cage z.K) e
  rate : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun t => d.read (ge (Lyric.g t)) P / t) (𝓝[>] 0) (𝓝 c)
  state : ∃ v, Tendsto (fun t => t⁻¹ • (d.state (ge (Lyric.g t)) P - e)) (𝓝[>] 0) (𝓝 v)
  near : ∀ᶠ t in 𝓝[>] 0, Cal.Stage z p (Lyric.g t) ∧
    0 < d.read (ge (Lyric.g t)) P ∧ ∃ e', d.Bridge (ge (Lyric.g t)) P z.K e'
  start : Lyric.y 0 = e.1
  voice : z.crease = true → Beacon.VoiceNear P (fun u => ge (Lyric.g u)) Lyric.y e

/-- Anchored motion across the stations. Motion itself is continuous,
even when guidance in the crease case jumps by sounding a signal to
the new mark. -/
class LyricOK [Setup] [Lyric] : Prop where
  floor (u) : Cal.Floor z p (Lyric.g u)
  handle {u} : 0 < u → Cal.Handle z p (Lyric.curve u)
  zero : Lyric.g 0 = g
  left {u} : u ≤ 0 → Lyric.curve u = Lyric.curve 0
  right {u} : 1 ≤ u → Lyric.curve u = anchor
  cont (u) : TendsCOn θ.M (𝓝 u) Lyric.g (Lyric.g u) X
  secant : TendsCOn z.U (𝓝[>] 0) (fun t => t⁻¹ • (Lyric.g t - g)) Lyric.slope X
  voice : z.crease = true → ∀ u > 0, Geometry.VoiceAt P (ge (Lyric.g u)) Lyric.y u
  onset : ∃ e d, Onset e d

/-- Input to rolling. No tangency required. -/
class LyricBasic [Setup] [Lyric] : Prop where
  floor (u) : Cal.Floor z p (Lyric.g u)
  zero : Lyric.g 0 = g
  right {u} : 1 ≤ u → Lyric.curve u = anchor
  cont (u) : TendsCOn θ.M (𝓝 u) Lyric.g (Lyric.g u) X
  secant : TendsCOn z.U (𝓝[>] 0) (fun t => t⁻¹ • (Lyric.g t - g)) Lyric.slope X

theorem LyricOK.basic [Setup] [Lyric] [LyricOK] : LyricBasic :=
  ⟨LyricOK.floor, LyricOK.zero, LyricOK.right, LyricOK.cont, LyricOK.secant⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.LyricOK.basic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach
