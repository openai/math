module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIRetain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Bend.APIBend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Arena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI

/-!
# Compact evolution from the AD seed

Contract for ADd1. Given a reference box on the asymptotically flat side,
and actual data and exterior, produce the compact core field. ADd2-3 then
use its properties for the actual exit and comparison.

Along with the AF input (`Trial`) we ask for its specific model-core
presentation, including convention for matching to an exterior
(`Playground`). These are standard, independent of the small parameters.
The geometry of trimming the box (e.g., making a top strictly spacelike,
or cutting past a marker) is logically separate from this evolution:
we evolve on a given model domain and as well achieve fixed through-room.

Actual compact evolution produces just an approximate solution of the
conformal equations (`Blend`)! We also guarantee exact vacuum conditionally
on retained regions (`Retain`); this includes what will actually be used.
For agreement with the exterior just near the scri rim, we ensure the match
to the necessary exit depths `R` by splicing to a compact comparison only
much farther out; in particular there's no need for the exterior to have
uniform compactified bounds all the way out.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Ultra Direct
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- Reference compatibilities for evolution in the box.

Beyond an inner radius we ask for a chart `b.esc` into the exterior,
still horizontal near that radius, going to the reciprocal chart at scri.
Only a neighborhood of that part of the bottom is involved. The latter
(rim) condition combines with `Bend.Ok`, which ties `esc` to the sleeve.

Here `P` is the model; compact fields are as in the AF box.
-/
structure Playground (T : Trial) (P : Model) (b : Bend) : Prop where
  sub : P.K ⊆ T.b.K
  rig : P.f = Rig.unsplit (CEFE.makeVac T.b.c)
  radius : P.R = 10 * T.b.R
  anchor : b.anchor = 1.425 * T.b.R
  index : b.index b.anchor = b.anchor

  outer (x : V 3) : tx 0 x ∈ P.K → 1.34 * T.b.R ≤ rad x → 0 < T.b.c.Ω (tx 0 x) →
    ∀ᶠ p in 𝓝 (tx 0 x),
      ContDiffAt ℝ ∞ b.esc p ∧
      (jacmat b.esc p).det ≠ 0 ∧
      12000 < rad (sp (b.esc p)) ∧
      T.b.c.physical p = Coord.pullback b.esc Align.seedStatic p
  horizontal (x : V 3) : tx 0 x ∈ P.K → rad x ∈ Icc (1.34 * T.b.R) (1.46 * T.b.R) →
    (∀ᶠ y in 𝓝 x, b.esc (tx 0 y) = tx 0 y) ∧
      0 < pd 0 b.esc (tx 0 x) 0

  rim : ∃ y : V 4 → V 4, ∀ x : V 3, x ≠ 0 →
    (∀ᶠ q in 𝓝 (P.sl.rim x),
      P.sl.Regular ∞ q ∧
      y (P.sl.map q) = q ∧
      P.sl.factor q * T.b.c.Ω (P.sl.map q) = zed q ∧
      P.sl.factor q ^ 2 • Coord.pullback P.sl.map T.b.c.g q = Align.schwEnd q) ∧
    (∀ᶠ p in 𝓝 (P.sl.map (P.sl.rim x)),
      ContDiffAt ℝ ∞ y p ∧ P.sl.map (y p) = p)

variable [Request] [Design] [Scene] [Align.Arenas]

/-- Output of compact evolution, including matches to the actual exterior
and seed. The depth `z` may be chosen as part of the evolution. -/
structure Evolved (T : Trial) (s : Hy Sample) (P : Model) (b : Bend)
    (k : ℕ∞ω) (ρ : ℝ) (z : Depth) (f : Hy Rig) : Prop where
  depth : Eq (α := Hy ℝ) z.h h
  goodR : GoodR z.R
  blend : Blend P k ρ z f
  firm : Firm P k ρ f
  extended : Extended P k ρ f
  retain : Retain P ρ z f m
  agree : Ev (b.Agree P.sl ρ z.R f (Align.arena.corePhy (.seed T.mode.pol)))
  data : Ev (∀ x, tx 0 x ∈ P.Room ρ → rad x ≤ b.anchor + 0.01 * T.b.R →
    f.Ω (tx 0 x) = 1 ∧ Coord.sliceData f.phys 0 x = s.d x)

/-- Compact CEFE evolution. Only the fold case uses a finite order,
with input regularity bill `10*k+1100`. -/
class EvolveAPI : Prop where
  evolve {T : Trial} {s : Hy Sample} {P : Model} {b : Bend}
      (k : ℕ) (high : 100 ≤ k)
      (valid : T.Valid (10*k + 1100))
      (ac : T.AC (10*k + 1100) s (Align.arena.ext (.seed T.mode.pol)))
      (model : P.Valid (T.mode.order k))
      (bend : b.Ok P)
      (play : Playground T P b) :
    ∃ ρ z, ∃ f : Hy Rig, Evolved T s P b (T.mode.order k) ρ z f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
