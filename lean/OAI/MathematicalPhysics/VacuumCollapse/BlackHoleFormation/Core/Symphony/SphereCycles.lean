module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cycles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.End
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereListen

/-!
# Double cycles for the stochastic chamber

Here is the effective-family target used in place of `Sphere.CyclesAPI`.
We need a CSS loop with a schedule for averaging interior pole rates;
this is the same condition `Cadence.Stave` as in SmoothBranching. We no longer
need to go through a transition of edge geometries (creased edge, split,
or pin tangency). Instead the whole path in a periodic approximation
has strict edge (the CSS limit need not).

Importantly, the CSS solutions admit approximations by periodic ones
with a controlled angular return on that edge. These **faster** cycles are
the units of angular dynamics. For construction of actual vacuum stations,
we will combine the two cycle lengths. High-accuracy statistical
realization of the periodic family can already increase period;
the CSS loop schedule comes in even later. The geometry will work with
an integer number of turns throughout.

This file gives the API target. Compare `SmoothBranching.Sphere.Cycles`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Symphony

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter SmoothBranching.Ultra SmoothBranching.Sphere SmoothBranching.Cyl SmoothBranching.Geometry SmoothBranching.Render SmoothBranching.World SmoothBranching.Bichar
open SmoothBranching.Stat (Album)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
open scoped SmoothBranching.Render.ModuleShortcut

/-- A periodic gas approximation with a good angular return map. -/
structure Accent (Q : Stat.Target) (χ : Challenge) (c : Cycles) (k J : ℕ) (ε : ℝ)
    (μ : Album) : Prop where
  compact : μ.K = range (Function.uncurry c.setting)
  anchor : μ.a₀ = c.start
  angle : μ.α = cut 0.206
  good : μ.Good k
  fixed : μ.σ c.start = c.seed c.start
  close (r u) : cdGauge k (μ.g (c.setting r u) - c.g r u) ε
  strict (r u) : StrictEdge (ge (μ.g (c.setting r u))) rim stop J
  bounds (u t x) : (edge (ge (μ.g (c.setting 0 u))) rim stop).r t x ∈ Ioo 0.14 0.18
  loud : ∃ z : Tune, χ.chases z.L z.j ∧ z.Valid (Cyl.shift μ.p) ∧
    ∃ d ∈ Ioo (0 : ℝ) (1/2), ∃ hS ∈ Ioo (-1 : ℝ) (-1/2), ∀ u,
      let g := ge (μ.g (c.setting 0 u))
      Hit Q z.β (z.χ * Cyl.shift μ.p) d hS g (edge g rim stop) 0 (-Cyl.shift μ.p)

structure Performs (Q : Stat.Target) (χ : Challenge) (c : Cycles) (k J a S : ℕ) : Prop where
  large : 24 ≤ J
  budget : J + 5 ≤ k
  hall : c.hall.Valid
  continuous : Continuous (Function.uncurry c.setting)
  compact : IsCompact (range (Function.uncurry c.setting))
  even (r u) : c.setting r (-u) = c.setting r u
  periodic (r) : Function.Periodic (c.setting r) 1
  const (u) : c.setting (-4) u = c.start
  smooth (r u) : SeedAt 1 k c.seed (c.setting r u)
  sound (r u) : ∃ κ, Tuneful k κ (c.seed (c.setting r u))
  flash (r u) : Signal.HasFlash (ge (c.g r u)) 0.137 0.183
  room (r u) : Signal.HasRoom (ge (c.g r u))
  anchor : AnchorModel k J (c.seed c.start)
  stave : Cadence.Stave J a S (c.g 0) (c.sheet 0) c.band
  openings (u) : c.hall.Openings (c.g 0 u) (c.sheet 0 u)
  rates (u) : Tuneful k (c.band.κ u) (c.seed (c.setting 0 u))
  accent : ∀ ε > (0 : ℝ), ∃ μ, Accent Q χ c k J ε μ

class CyclesAPI : Prop where
  exists_cycles (Q : Stat.Target) (χ : Challenge) (k J : ℕ) (h : 24 ≤ J) (h' : J + 5 ≤ k) :
    ∀ᶠ a in atTop, ∀ᶠ S in atTop, ∃ c, Performs Q χ c k J a S

/-- Edge setup on a periodic station of a cycle. -/
lemma edgeSetup {J : ℕ} {x : Fabric} {p : ℕ} (hx : Base x) (hp : 0 < Cyl.shift p) (he : Echo p x)
    (hc : ContDiffOn ℝ (J+5 : ℕ) x X) (hj : 24 ≤ J) :
    EdgeSetup (ge x) (Cyl.shift p) rim stop J := by
  have hs : ContDiffOn ℝ 2 x X :=
    hc.of_le (by exact_mod_cast le_trans (by decide) (Nat.le_add_left 5 J))
  exact ⟨hp, funext (he.back .e), by norm_num [rim],
    hx.setup_e hs (by constructor <;> norm_num [rim]) (by constructor <;> norm_num [stop]),
    hj, fun z _ => contDiffAt_back (WithTop.coe_le_coe.mpr le_top)
      (hc.contDiffAt (isOpen_X.mem_nhds (place_ne .e z)))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Symphony
