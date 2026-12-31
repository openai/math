module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Road.Ready
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteRecord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.RouteBeaconFull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Loc.RouteBeaconClear

/-!
# Edge-ready geometry

Stations for WKB: along the path, with both sibling settings, fully
prepared for invoking the solvers. Moreover, *mixed* stations on
small edges, enabling the connectivity argument of Braid.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open Ultra Set Filter
open scoped Topology unitInterval FastInstances FastInstances.Normed

/-- Data for unary choices on each segment `n`, with coordinates `(t,K)`
of path parameter and carrier. At `f.dot b n t K` just sibling `b` is
active (A = false, B = true). Only used within `Lantern.Window`. -/
structure Front where
  schedule : Schedule
  rate : ℕ → I → ℝ
  dot : Bool → ℕ → I → ℝ → Settle

namespace Front

/-- Vertex supplied with backing data. -/
structure Vertex (w : Theater) (b : Bool) (s : Hy Settle) : Prop where
  full : w.Full
  solo : Ev (w.site.Solo b)
  settle : Ev (w.settle = s)

/-- Test circles for a mixed station. -/
structure Linked (w : Theater) (p : Hy ℕ) (α β : Hy ℝ) : Prop where
  full : w.Full
  ticks : Ev (w.site.ticks = p)
  circle (d : Hy (Bool → ℝ)) (γ : Hy ℝ) :
    Ev (d false ^ 4 + d true ^ 4 = 1) → Ev (γ ∈ uIcc α β) →
      w.ClearCircle w.anchor.toll d γ

/-- Inherit the vertex; also able to inherit it with interpolated damping. -/
structure Side (w v : Theater) (b : Bool) (p : Hy ℕ) (α β : Hy ℝ) : Prop where
  inherits : w.Inherits v b
  slide (t : Hy I) :
    ∃ u : Theater, Linked u p α β ∧ u.Inherits v b ∧
      Ev (u.site.T = (1 - (t : ℝ)) • v.site.T + (t : ℝ) • w.site.T)

/-- Duties at the knees, and on small edges of each segment. -/
structure Ready (a : Road) (f : Front) : Prop where
  joined (n K) : f.dot false n 1 K = f.dot false (n+1) 0 K
  knee (n : Hy ℕ) (K : Hy ℝ) :
    Lantern.Window n K →
    ∃ w : Theater,
      Vertex w false (f.dot false n 1 K) ∧
      Ev (w.site.ticks = f.schedule.ticks n) ∧
      Ev (w.anchor.exact = a.raw n 1) ∧
      ∀ d : Hy (Bool → ℝ), Ev (d false = 1 ∧ d true = 0) →
        w.ClearJump w.anchor.toll d (f.rate n 1) (f.rate (n+1) 0)
  edge (n : Hy ℕ) (t : Hy I) (K : Hy ℝ) :
    Lantern.Window n K →
    ∃ U : Hy (Set (I × ℝ)), Ev (U ∈ 𝓝 (t,K)) ∧
    ∀ (s : Hy I) (K' : Hy ℝ), Ev ((s,K') ∈ U) →
      ∃ u v w : Theater,
        Vertex u false (f.dot false n s K') ∧
        Vertex v true (f.dot true n t K) ∧
        Linked w (f.schedule.ticks n) (f.rate n s) (f.rate n t) ∧
        Side w u false (f.schedule.ticks n) (f.rate n s) (f.rate n t) ∧
        Side w v true (f.schedule.ticks n) (f.rate n s) (f.rate n t)

end Front

/-- After rescheduling one can prepare edge-ready stations. -/
class FrontierAPI : Prop where
  front : ∀ᶠ k in atTop, ∀ a : Road, a.Ready k →
    ∃ f : Front, (∀ n, a.pitch n ∣ f.schedule.ticks n) ∧ f.Ready a

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
