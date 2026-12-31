module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStatPlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonComparison
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs

/-!
# Continuing the horizon

Interface at the end of statistical realization. A vacuum cylinder with
its draw, and horizon tracking to the effective one, give a full door,
**with the actual horizon**. Thus this also certifies the actual quiet cap
through its outgoing null band, right through the corner at Scri.

Cf. Rg3. The limit taken here is *after* fixing the effective solution;
thus e.g. there's no shrinking-collar issue.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat

set_option autoImplicit false
set_option genSizeOf false

noncomputable section

open Geometry Cyl Bichar Ultra Attach Filter
open scoped Topology Matrix.Norms.Elementwise

/-- Input configuration. One additional requirement: sufficiently good scale,
as specified separately below. -/
structure Corner where
  k : ℕ
  low : 3 ≤ k

  -- Effective
  g₀ : Fabric
  b : Glow
  zone : Set (V 4)
  P : Plan
  ready : P.Ready 60 zone (met g₀) b
  U : Set (V 4)
  collar : P.Collar U
  H₀ : Sheet
  valid₀ : H₀.Valid (ge g₀)
  shell₀ : H₀.InShell 0.136 0.183
  plate (x : V 3) : rad x = 1 → H₀.r (P.pat 0).T x = rad (ofDisk (P.a • x))

  -- Actual cylinder
  g : Hy Fabric
  good : Ev (Good g)
  cd : Ev (∀ x ∈ X, ContDiffAt ℝ 40 (met g) x)
  vac : Ev (∀ x ∈ X, x ∈ zone → Coord.ricci (met g) x = 0)
  lite : Lite uf (fun _ => met g) (met g₀) X

  -- Horizon tracking
  H : Hy Sheet
  valid : Ev (H.Valid (ge g))
  shell : Ev (H.InShell 0.136 0.183)
  reg : Ev (H.Reg (k + 1))
  region : Set (V 4)
  inside : H₀.InRegion region
  c : Hy Corr
  weak : Weak uf (fun _ => ge g) (@c) (ge g₀) region
  tracks : Sheet.Tracks 1 (H.corrected c) 0 H₀

  -- Actual slabs
  d : Hy Draw
  M : Hy ℝ
  s : Hy Kernel.Scale
  bigM : Near atTop M
  bigK : Near atTop s.K
  draw : Ev (d.Valid (max (k + 1) 60) P U (met g) M s)

def Corner.Spec (order : ℕ) : Prop :=
  ∀ C : Corner, Ev (C.s.Good order) →
    Ev (∃ f : Front, @FrontValid f C.k (met C.g) ∧
      @Front.r f = (@Front.P f).sectionAt C.H.radGraph)

class CornerAPI : Prop where
  main : ∃ order : ℕ, Corner.Spec order

/-- Required scale separation order (absolute). -/
def CornerAPI.order : ℕ := Classical.epsilon Corner.Spec

theorem Corner.front [CornerAPI] (C : Corner) (h : Ev (C.s.Good CornerAPI.order)) :
    Ev (∃ f : Front, @FrontValid f C.k (met C.g) ∧
      @Front.r f = (@Front.P f).sectionAt C.H.radGraph) :=
  Classical.epsilon_spec CornerAPI.main C h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat
