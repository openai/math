module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Wedge.Wedge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Leg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.API

/-!
# Local dispersive chart near Scri

Interface for the local part of the construction of the reference chart in
the proof of past stability; compare CLK L4a, invoked via W6a in Iq1.1.

Given a `Leg` with the exact Wedge structure identified on the static tail,
we produce coordinates near each face point (including the vertex). They
have the conormal metric estimates for the dispersive argument. We make
them agree with the Wedge Cartesian coordinates identically sufficiently
far out in this tail.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Scri

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Topology Ultra
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-- The given Wedge-to-Leg map identifies face points on the static tail and
pulls back the metric and scale on neighborhoods. -/
structure WedgeGerm (l : NP.Leg) (e : V 4 → V 4) (p : V 4) : Prop where
  cd : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ e x
  face : e p ∈ l.face
  metric : ∀ᶠ x in 𝓝 p, Coord.pullback e l.g x = l.R ^ 2 • Wedge.h l.m x
  scale : ∀ᶠ x in 𝓝 p, l.Ω (e x) = l.R * Far.y x
  det : (jacmat e p).det ≠ 0

/-- Identification of the static tail at the face.

`e` maps Wedge coordinates into the Leg, `f` in the reverse direction.
Only one-sided germ identity is needed. -/
structure Tail (l : NP.Leg) (e f : V 4 → V 4) : Prop where
  wedge : ∃ b, ∀ p, b < Wedge.D p → p 0 = 0 → WedgeGerm l e p
  leg (b : ℝ) : ∃ c, ∀ p ∈ l.face, c < rad (sp p) →
    b < Wedge.D (f p) ∧ f p 0 = 0 ∧
    ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x ∧ e (f x) = x

def shift (q : V 4 → V 4) (T : ℝ) (p : V 4) : V 4 :=
  tx (T + q p 0) (sp (q p))

/-- A chart near the face on the physical side, agreeing with the Wedge's
Cartesian coordinates in the tail. The chart is only asserted to be locally
diffeomorphic here. The decay is measured approaching a face point; fixed
time translations into the final half-space coordinates are allowed. -/
structure Local (l : NP.Leg) (f q : V 4 → V 4) : Prop where
  exterior : ∃ b, ∀ p, b < rad (sp p) → q p = Wedge.cart l.m 0 (f p)
  time {p : V 4} : p ∈ l.face →
    Tendsto (fun x => q x 0) (𝓝[l.K ∩ {x | 0 < l.Ω x}] p) atTop
  coordinates {p : V 4} : p ∈ l.face →
    ∀ᶠ x in 𝓝[l.K ∩ {x | 0 < l.Ω x}] p,
      ContDiffAt ℝ 242 q x ∧ (jacmat q x).det ≠ 0 ∧
      (Cone.ofSlice (l.g x)).temporal (jacmat q x 0)
  decay {p : V 4} (T : ℝ) (g : V 4 → Mat 4 4) (x : Hy (V 4)) :
    p ∈ l.face → Near (𝓝 p) x → Ev (x ∈ l.K ∧ 0 < l.Ω x) →
    Ev (Coord.pullback (shift q T) g =ᶠ[𝓝 x] l.physical) →
    Ev (ContDiffAt ℝ 65 g (shift q T x)) →
    Ev (rad (sp (shift q T x)) < LR.t (shift q T x)) →
    LR.J 65 (LR.t (shift q T x))⁻¹ (LR.dev g) (shift q T x)

class API : Prop where
  exists_local {l : NP.Leg} {e f : V 4 → V 4} :
    l.Good 250 → Tail l e f → ∃ q, Local l f q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Scri
