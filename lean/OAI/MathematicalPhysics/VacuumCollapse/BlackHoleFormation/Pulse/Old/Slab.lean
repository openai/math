module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Row
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Defs

/-!
# The two compact old slabs and their incoming cut

We retain two coordinate systems to the end. The first, on the quiet
side, is the threaded chart from the incoming-news theorem, cut off
at an incoming hypersurface. The second evolves from folded data
to the very same cut; the horizon is one of its boundaries.

The metrics on these slabs measure lengths in old units. The
two bottom sets are marked with the same labels (no relative
scale). They need not agree metrically everywhere: the future
slab uses a *fold* through the central chamber before joining
the quiet slab further out. See `Joins`.

We introduce the relative length factor ε in a third chart: the
AP (incoming affine polar) coordinates in a *neighborhood* of
the cut, measuring lengths in pulse units. One old unit equals ε
pulse units and $M$ actual (chamber) units, with $M$ the mass scale
of the row of old solutions. There is a chart map into each slab;
these chart maps agree on the bottom in the common marking.

This file describes the geometry without the field variables of
the characteristic problem.

Germ conditions use margins in every direction except through past
null infinity (there are also smooth extensions there, but some
equations are needed only on the physical side).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star

/-!
## The AP cut

Here $v$ is advanced time, $1/w$ the affine radius and $n$ the
unit direction. Encode as a point of $\mathbb R^4$ by giving the
spatial component radius $2-w$. Use only $w<2$.
-/

def ap (v w : ℝ) (n : V 3) : V 4 := tx v ((2 - w) • n)
def W (p : V 4) : ℝ := 2 - rad (sp p)
def N (p : V 4) : V 3 := dir (sp p)
def inward (p : V 4) : V 4 := tx 0 (-N p)

structure Cut where
  v : ℝ
  /-- where the bottom crosses the cut -/
  seam : V 3 → ℝ
  /-- where the horizon crosses the cut -/
  edge : V 3 → ℝ

namespace Cut
variable (c : Cut)

def cut : Set (V 4) :=
  {p | p 0 = c.v ∧ W p < 2 ∧ W p ∈ Icc 0 (c.edge (N p))}
def lo : Set (V 4) := {p ∈ c.cut | W p ≤ c.seam (N p)}
def hi : Set (V 4) := {p ∈ c.cut | c.seam (N p) ≤ W p}

structure Regular (k : ℕ∞ω) : Prop where
  bounds {n} : rad n = 1 → 0 < c.seam n ∧ c.seam n < c.edge n ∧ c.edge n < 2
  seam_cd {n} : rad n = 1 → ContDiffAt ℝ k c.seam n
  edge_cd {n} : rad n = 1 → ContDiffAt ℝ k c.edge n

end Cut

/-- A portion in one slab, with an incoming face given by
a local marking `f = 0`. For both portions, the face is calibrated by
the AP coordinates. -/
structure Part where
  K : Set (V 4)
  f : V 4 → ℝ
  /-- map from AP collar -/
  χ : V 4 → V 4

/-- Regularity near the zero set, and open negative side. -/
def Label (k : ℕ∞ω) (K : Set (V 4)) (f : V 4 → ℝ) : Prop :=
  ∀ ⦃p⦄, p ∈ K → f p ≤ 0 ∧
    (f p < 0 → ∀ᶠ q in 𝓝 p, f q < 0) ∧
    (f p = 0 → ContDiffAt ℝ k f p)

structure Part.Ok (k : ℕ∞ω) (b : Part) (v : ℝ) (s : Set (V 4)) : Prop where
  compact : IsCompact b.K
  label : Label k b.K b.f
  cut : BijOn b.χ s {q ∈ b.K | b.f q = 0}
  calibration {p} : p ∈ s → ∀ᶠ q in 𝓝 p, b.f (b.χ q) = q 0 - v
  chart {p} : p ∈ s → ContDiffAt ℝ k b.χ p ∧ (jacmat b.χ p).det ≠ 0

/-- Old slabs. -/
structure Slab extends Cut where
  past : Part
  late : Part
  /-- optical label of the horizon on late -/
  h : V 4 → ℝ

namespace Slab

/-- Quiet portion. `F ≥ 0` cuts it off at the bottom, on the same
side as the vertex. Uses no margin through that bottom as a set;
metrics will be available through margins. -/
structure Early (k : ℕ∞ω) (b : Slab) (r : NP.Rig) : Prop
    extends Part.Ok k b.past b.v b.lo where
  vertex : 0 ∈ b.past.K ∧ b.past.f 0 < 0
  local_iff {z} : z ∈ b.past.K →
    ∀ᶠ y in 𝓝 z, y ∈ b.past.K ↔ y ∈ r.K ∧ 0 ≤ r.F y ∧ b.past.f y ≤ 0
  disk {x} : rad x ≤ 0.2 → r.σ x ∈ b.past.K ∧ b.past.f (r.σ x) < 0
  bottom_cut {p} : p ∈ b.lo →
    (r.F (b.past.χ p) = 0 ↔ W p = b.seam (N p))
  scri_cut {p} : p ∈ b.lo →
    ∀ᶠ q in 𝓝 p, (b.past.χ q ∈ NP.cone ↔ 0 ≤ W q) ∧
      (b.past.χ q ∈ NP.scri ↔ W q = 0)

/-- Future portion. Bottom time is zero. -/
structure Later (k : ℕ∞ω) (b : Slab) : Prop
    extends Part.Ok k b.late b.v b.hi where
  local_iff {p} : p ∈ b.late.K →
    ∀ᶠ q in 𝓝 p, q ∈ b.late.K ↔ 0 ≤ q 0 ∧ b.h q ≤ 0 ∧ b.late.f q ≤ 0
  label_h : Label k b.late.K b.h
  bottom_cut {p} : p ∈ b.hi →
    (b.late.χ p 0 = 0 ↔ W p = b.seam (N p))
  horizon_cut {p} : p ∈ b.hi →
    (b.h (b.late.χ p) = 0 ↔ W p = b.edge (N p))
  inc_edge {p} : p ∈ b.hi → b.h (b.late.χ p) = 0 →
    0 < fderiv ℝ (b.h ∘ b.late.χ) p (inward p)

structure Shape (k : ℕ∞ω) (b : Slab) (r : NP.Rig) (sec : V 3 → ℝ) : Prop where
  cut : b.toCut.Regular k
  past : b.Early k r
  late : b.Later k
  bottom (x) : tx 0 x ∈ b.late.K ↔ r.σ x ∈ b.past.K ∧ sec x ≤ rad x
  mark {x} : tx 0 x ∈ b.late.K → (b.h (tx 0 x) = 0 ↔ sec x = rad x)
  /-- Agreement in the germ of the common bottom near the cut. -/
  seam {p} : p ∈ b.lo → p ∈ b.hi → ∀ᶠ q in 𝓝 p,
    (r.F (b.past.χ q) = 0 ↔ b.late.χ q 0 = 0) ∧
    (b.late.χ q 0 = 0 → r.σ (sp (b.late.χ q)) = b.past.χ q)

end Slab

/-! ## Metrics -/

structure Fields where
  /-- Quiet side, unphysical (on rig). -/
  g : V 4 → Mat 4 4
  Ω : V 4 → ℝ
  /-- Future side, physical. -/
  G : V 4 → Mat 4 4
  /-- Pulled back AP metric. Physical in pulse units on dividing by W². -/
  a : V 4 → Mat 4 4
  /-- Rescaling to AP metric on quiet side (`a = (εR)^2 χ^*g`, `W=R (Ω∘χ)`). -/
  R : V 4 → ℝ

def Fields.launch (g : Fields) (r : NP.Rig) : Data :=
  (Lor.ofSlice (fun p => (g.Ω p)⁻¹ ^ 2 • g.g p)).data r.σ

/-- Conditions on the physical metric in the future portion. -/
structure FutureVac (k : ℕ∞ω) (b : Slab) (G : V 4 → Mat 4 4) : Prop where
  vacuum {p} : p ∈ b.late.K →
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k G q ∧ Sliced (G q) ∧ Coord.ricci G q = 0
  optical {p} : p ∈ b.late.K → b.h p = 0 →
    ∀ᶠ q in 𝓝 p, Bichar.Optical G b.h q

structure Match (k : ℕ∞ω) (ε : ℝ) (b : Slab) (g : Fields) : Prop where
  future : FutureVac k b g.G
  early {p} : p ∈ b.lo → ∀ᶠ q in 𝓝 p,
    ContDiffAt ℝ k g.R q ∧ 0 < g.R q ∧
      (0 ≤ W q →
        g.R q * g.Ω (b.past.χ q) = W q ∧
        g.a q = (ε * g.R q)^2 • Coord.pullback b.past.χ g.g q)
  later {p} : p ∈ b.hi → ∀ᶠ q in 𝓝 p,
    g.a q = (ε * W q)^2 • Coord.pullback b.late.χ g.G q
  early_time {p} : p ∈ b.lo → 0 < fderiv ℝ b.past.χ p (inward p) 0
  later_time {p} : p ∈ b.hi → 0 < fderiv ℝ b.late.χ p (inward p) 0
  scri {p} : p ∈ b.lo → W p = 0 → ∀ᶠ q in 𝓝 p,
    ContDiffAt ℝ ∞ b.past.χ q ∧ ContDiffAt ℝ ∞ g.R q ∧ ContDiffAt ℝ ∞ g.a q
  null {p} : p ∈ b.cut → ∀ᶠ q in 𝓝 p,
    0 ≤ W q → ∀ X, bil (g.a q) (inward q) X = -X 0

/-- Cauchy data on the two surfaces. The launch of
the core is taken from the past slab. The future slab evolves
fold data (after repairs) on its inner part. On its outer part
it simply continues from the past slab. -/
structure Joins (b : Slab) (g : Fields) (r : NP.Rig) (c : Core) (mass : ℝ) : Prop where
  launch {x} : rad x ≤ 0.14 →
    g.launch r =ᶠ[𝓝 x] c.d.scale mass⁻¹
  fold {x} : tx 0 x ∈ b.late.K → rad x < 0.14 →
    Coord.sliceData g.G 0 =ᶠ[𝓝 x] c.fold.scale mass⁻¹
  outer {x} : tx 0 x ∈ b.late.K → 0.13 < rad x →
    Coord.sliceData g.G 0 =ᶠ[𝓝 x] g.launch r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
