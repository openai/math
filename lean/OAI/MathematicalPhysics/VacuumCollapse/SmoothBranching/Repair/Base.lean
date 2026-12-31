module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Front
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceLambda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabDefs

/-!
# Repair across an ancient null horizon

This file holds shared definitions and low-cost interfaces for Repair. All
spacetime fields are represented by total functions; a claimed vacuum metric
on a neighborhood need not be vacuum (or even continuous) farther out.
`Setup` describes auxiliary unrepaired data, in a single annular cylinder
with the fold at t = 0 and definitions through a margin t < o.
`Setup.Result` describes the final glued metric, through a slightly smaller
margin.

Throughout Repair, vacuum allows a cosmological constant,
recorded in each setup as `lam`.

The auxiliaries use a periodic spatial extension to the whole torus, but the
physical zone of interest is

    t < o,   rim ≤ |x| ≤ max(H(t,θ), G(t,θ)).

Here H is the actual horizon radius, G a gate radius; `Setup.depth` is radial
depth (positive outside this "protected region"). In particular the new
metric will be *identical* with the original through a source patch secured
by the gate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff NNReal Matrix.Norms.Elementwise
open World PDE PDE.Ein

structure Setup where
  k : ℕ
  o : ℝ
  lo : ℝ
  L : ℝ≥0
  lam : ℝ
  g : V 4 → Mat 4 4
  S : V 4 → Settings
  H : RadGraph
  G : RadGraph

namespace Setup

variable (s : Setup)

/-- Internal Sobolev level, indexing displacement (velocity has one less). -/
def m := s.k + 20

def topTime := s.o / 2

def b (t : ℝ) (x : V 3) : ℝ := max (s.H.r (t, x)) (s.G.r (t, x))

def depth (p : V 4) : ℝ := Repair.depth (s.b (p 0)) (sp p)

lemma depth_eq (p : V 4) : s.depth p = min (s.H.gap p) (s.G.gap p) := by
  exact sub_sup (s.H.r (RadGraph.base p)) (s.G.r (RadGraph.base p)) (rad (sp p))

end Setup

/-- A radial barrier: no causal vector strictly points in.
For the horizon this comes from a null equation. For the gate
it will be strict (except at zero vector), by spacelikeness. -/
structure Barrier (o lo : ℝ) (L : ℝ≥0) (g : V 4 → Mat 4 4) (B : RadGraph) : Prop where
  front {t : ℝ} : t < o → Front lo L (fun x => B.r (t, x))
  reg : B.Reg 2 (Iio o)
  out : B.Outflow g (Iio o)

/-- High-regularity extensions across the torus (not requiring
vacuum or evolution equations on the whole torus). -/
structure Backdrop (k : ℕ) (o : ℝ) (g : V 4 → Mat 4 4) (S : V 4 → Settings) : Prop where
  periodic_g {t : ℝ} : t < o → IsPeriodic (slice g t)
  periodic_S {t : ℝ} : t < o → IsPeriodic (slice S t)
  temporal {p : V 4} : p 0 < o → Sliced (g p)
  cd {p : V 4} : p 0 < o → ContDiffAt ℝ ↑(k + 20 + 20 : ℕ) g p
  smooth {p : V 4} : p 0 < o → ContDiffAt ℝ ∞ S p

namespace Setup

variable (s : Setup)

abbrev Barrier := Repair.Barrier s.o s.lo s.L s.g

/-- Our basic configuration: two barriers, wave equation through their max.
No condition on the gauge. The barriers are interchangeable here. -/
structure Basic : Prop extends Backdrop s.k s.o s.g s.S where
  k_bound : 100 ≤ s.k
  o_pos : 0 < s.o
  H : s.Barrier s.H
  G : s.Barrier s.G
  wave {p : V 4} : p 0 < s.o → rim ≤ rad (sp p) → s.depth p ≤ 0 →
    ∀ᶠ q in 𝓝 p, FΛ s.lam s.S s.g q = 0

/-- Protective property of the unrepaired auxiliary for the horizon
and gate. Note that we *don't* ask for C = 0 through a margin. -/
structure Protected : Prop extends s.Basic where
  gauge {p : V 4} : p 0 < s.o → rim ≤ rad (sp p) → s.depth p < 0 →
    ∀ᶠ q in 𝓝 p, Ein.C s.S s.g q = 0

/-- Effect of the repair. -/
structure Result (g' : V 4 → Mat 4 4) : Prop where
  eq {p : V 4} : p 0 < s.topTime → s.depth p ≤ 0 → g' p = s.g p
  vacuum {p : V 4} : p 0 < s.topTime → rim ≤ rad (sp p) → s.depth p ≤ 0 →
    ∀ᶠ q in 𝓝 p, Sliced (g' q) ∧ ContDiffAt ℝ s.k g' q ∧
      FΛ s.lam s.S g' q = 0 ∧ Ein.C s.S g' q = 0

end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair
