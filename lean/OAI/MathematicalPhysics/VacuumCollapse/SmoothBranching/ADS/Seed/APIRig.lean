module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIPattern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Tilt

/-!
# Rigging the rectangle

Contracts for lifting a radiating rectangle (ADS seed). We use retarded
coordinates as in `Align.End`, and a short retarded interval of scale
U for the outgoing pulses.

* `Sails`: exact rectangle up to a stated retarded time. The
  retarded coordinate is optical (with straight generators).
* `Wake`: exactness, parity and scri normalization for
  the pattern's rectangle.
* `Drum`: a family of rectangles with the information we use at the
  lifting stage. Smooth dependence is needed only on the late part.
  A small parameter eps is in particular used to generate very short
  news pulses; it is not tied to e.g. the hard wave scale.
* `Cloth`: facts about these rectangles lifted to the slab.
* `RigAPI`: passage to that lift.
* `Shroud`: among the results of the filling procedure, a pattern
  (still varying with eps).

This information is for producing the seed, including filling its cap.
Much more detailed rectangle behavior is used later for the optical
preparation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix CEFE Ultra
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- Mass and spin knobs, for tuning in the filling argument. -/
abbrev Tap := {p : V 4 // ‖p‖ ≤ 1}

scoped instance : CompactSpace Tap := by
  have h : IsCompact {p : V 4 | ‖p‖ ≤ 1} := by
    simpa [Metric.closedBall] using isCompact_closedBall (0 : V 4) 1
  exact isCompact_iff_compactSpace.mp h

scoped instance : Nonempty Tap := ⟨⟨0, by simp⟩⟩

/-- Metric in reciprocal coordinates, through scri. -/
structure Sails (u : ℝ) (g : V 4 → Mat 4 4) : Prop where
  cd {z} : z ∈ harbor u → ContDiffAt ℝ ∞ g z
  lorentz {z} : z ∈ harbor u → Lorentz (g z)
  weyl {z} : z ∈ harbor u → Align.v z = 0 → Coord.weyl g z = 0
  ricci {z} : z ∈ harbor u → Align.v z ≠ 0 → Coord.ricci (Align.endPhys g) z = 0
  radial {z} : z ∈ harbor u →
    ∃ a > 0, g z *ᵥ tx 0 (dir (sp z)) = tx a 0
  before {z} : z ∈ harbor u → z 0 < 0 → g z = Align.schwEnd z

/-- Rectangle for the pattern. -/
structure Wake (U : ℝ) (g : V 4 → Mat 4 4) : Prop extends Sails (10 * U) g where
  scri {z} : z ∈ harbor (10 * U) → Align.v z = 0 → g z = Align.schwEnd z
  after {z} : z ∈ harbor (10 * U) → Align.v z = 0 → 4.8 * U < z 0 →
    Align.EndNormalized g z
  parity {z} : z ∈ harbor (10 * U) → pull (g (turn z)) parityQ = g z

/-- Inputs at fixed U, infinitesimal eps. -/
structure Drum (U : ℝ) (eps : Hy ℝ) (g : Hy (Tap → V 4 → Mat 4 4)) : Prop where
  pos : Ev (0 < eps)
  tiny : eps ≺ 1
  wake : Ev (∀ p, Wake U (g p))
  runs : Ev (Runs g {z ∈ harbor (10 * U) | 6 * U < z 0})
  models {z : Hy (V 4)} (p : Hy Tap) : Ev (z ∈ harbor (10 * U)) →
    ∃ a ∈ Icc (0 : ℝ) 1, ‖g p z - vaidyaEnd a z‖ ≺ 1
  tail {z : Hy (V 4)} (p : Hy Tap) : Ev (z ∈ harbor (10 * U) ∧ 5 * U < z 0) →
    AllJetAt .base (eps ^ (2.2 : ℝ))
      (g p - vaidyaEnd 0 - eps ^ (2.1 : ℝ) • tailEnd p.val) z

/-- Lifted solution with its identification to the cap input. -/
structure Hung (S : Set (V 4)) (c : Cartan.Cap) : Prop where
  solves : ∀ᶠ x in 𝓝ˢ S, TrueAt 0 (makeVac c) x
  made : ∀ᶠ x in 𝓝ˢ S, Made (makeVac c) c x
  parity : twist (makeVac c) =ᶠ[𝓝ˢ S] makeVac c

/-- Facts for lifted rectangles, for filling. -/
structure Cloth (D : Deck) (U : ℝ) (eps : Hy ℝ) (g : Hy (Tap → V 4 → Mat 4 4))
    : Prop where
  deck : D.Good
  span : D.Span U
  pos : Ev (0 < eps)
  tiny : eps ≺ 1
  flat : Hung slab D.minkCap
  rect : Ev (∀ p, Hung (D.sector (9.99 * U)) (D.rectCap (g p)))
  spacelike : Ev (∀ p, ∀ x ∈ D.sector (9.99 * U),
    D.Spacelike (U / 100) x (D.rectRaw (g p) x).metric)
  runs : Ev (Runs (fun p => D.rectRaw (g p)) (D.sector (9.99 * U) ∩ D.late (6.1 * U)))
  close {x : Hy (V 4)} (p : Hy Tap) : Ev (x ∈ D.sector (9.99 * U) ∩ D.late (5.2 * U)) →
    AllJetAt .base (eps ^ (2.1 : ℝ)) (D.rectRaw (g p) - D.mink) x
  tail {x : Hy (V 4)} (p : Hy Tap) : Ev (x ∈ D.sector (9.99 * U) ∩ D.late (5.2 * U) ∧ x 0 = 0) →
    AllJetAt .base (eps ^ (2.2 : ℝ))
      (D.fromEnd (g p) - D.flat - eps ^ (2.1 : ℝ) • D.fromNative (tailVar p.val)) x

/-- Output information for the filled-in pattern, still with infinitesimal eps. -/
structure Shroud (D : Deck) (b : Hy Pattern) : Prop where
  basic : Ev (Pattern.Basic D b)
  late {x : Hy (V 4)} : Ev (x ∈ D.late (5.5 * b.U)) →
    AllJetAt .base (b.eps ^ (2.08 : ℝ)) (b.W - D.mink) x

class RigAPI : Prop where
  mink {D : Deck} : D.Good → Hung slab D.minkCap
  rig {D : Deck} {U eps g} : D.Good → D.Span U → Drum U eps g → Cloth D U eps g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
