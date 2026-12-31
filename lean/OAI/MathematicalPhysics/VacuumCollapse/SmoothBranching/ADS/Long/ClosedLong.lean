module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ClosedDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API

/-!
# A long-box criterion

A further version of the input condition, allowing a general radial bend.
In fact we need not mention a particular bend at all if using the
**whole wedge**, with the given conformal fields, jointly with the
quiet or window box.

Main result: `Long.Theory`. The re-cutting in this criterion preserves
the solution, not just box existence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Long

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Cartan Static Quiet Filter Set Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Inverse metric on covectors/differentials. -/
def cot (g : Mat 4 4) (v w : V 4) : ℝ :=
  bil g⁻¹ v w

def dt : V 4 := Pi.single 0 1

def df (f : V 4 → ℝ) (p : V 4) : V 4 :=
  fun i => pd i f p

def ρ (p : V 4) : ℝ := rad (sp p)

/-- Algebraic double-null wedge condition. Use where `-r` labels outgoing cones,
`v = -dr` and `t = a(r) - y` with y the advanced null coordinate, `a' = -k < 0`.
(r isotropic label; only far out need this coincide with ρ.) -/
def NullPair (g : Mat 4 4) : Prop :=
  bil g dt dt = 0 ∧ ∃ v : V 4, cot g v v = 0 ∧
    ∃ k : ℝ, 0 < k ∧
      let w := dt - k • v
      cot g w w = 0 ∧ cot g v w < 0

/-- Extended region. K starts at the horizontal bottom, graph of H.
Use `v` for a quiet vertex, or `w` for the top of a window. -/
structure Region where
  K : Set (V 4)
  H : V 3 → ℝ
  L : V 3 → ℝ
  R : ℝ
  c : Cap
  v : V 4
  w : V 4 → ℝ

def reverse (d : Data) : Data := fun x => (d.h x, -d.k x)

namespace Region

variable (b : Region)

/-- Horizontal bottom gap coordinate and its inverse chart. -/
def s (p : V 4) : ℝ := b.L (sp p) * (p 0 - b.H (sp p))
def atHeight (p : V 4) : V 4 :=
  tx (p 0 / b.L (sp p) + b.H (sp p)) (sp p)

/-- Static Y-chart on the far part, used to specify the fields. -/
def far (p : V 4) : V 4 :=
  tx (F 1 (sp p) - b.s p) (sp p)

def farΩ (p : V 4) : ℝ :=
  edgeWeight b.R (Far.y (b.far p)) * Far.y (b.far p)

def farMetric (p : V 4) : Mat 4 4 :=
  edgeWeight b.R (Far.y (b.far p)) ^ 2 • Coord.pullback b.far (h 1) p

def cut : Set (V 4) :=
  {p ∈ b.K | b.R ≤ ρ p → b.far p 0 ≤ B 1 b.R (sp p)}

structure Whole (d : Data) : Prop where
  compact_part : IsCompact {p ∈ b.K | ρ p ≤ 10 * b.R}
  regular {p} : p ∈ b.K → ∀ᶠ q in 𝓝 p,
    Lorentz (b.c.g q) ∧ ContDiffAt ℝ ∞ b.c.g q ∧
    ContDiffAt ℝ ∞ b.c.Ω q ∧ ContDiffAt ℝ ∞ b.c.d q
  time {p} : p ∈ b.K → 0 ≤ p 0 → Sliced (b.c.g p)
  wedge {p} : p ∈ b.K → p 0 < 0 → NullPair (b.c.g p)

  cd_H : ContDiff ℝ ∞ b.H
  H_nonpos (x) : b.H x ≤ 0
  cd_L : ContDiff ℝ ∞ b.L
  L_pos (x) : 0 < b.L x
  horizontal (x) : tx (b.H x) x ∈ b.K
  normal {p} : b.s p = 0 →
    cot (b.c.g p) (df b.s p) (df b.s p) < 0 ∧ cot (b.c.g p) dt (df b.s p) < 0

  radius : 20000 < b.R
  inner {x} : rad x ≤ b.R →
    ∀ᶠ y in 𝓝 x, b.c.Ω (tx (b.H y) y) = 1 ∧
      Coord.sliceData (Coord.pullback b.atHeight b.c.physical) 0 y = d y
  far_shape {p} : b.R ≤ ρ p →
    (p ∈ b.K ↔ 0 ≤ b.far p 0 ∧ b.far p 0 ≤ F 1 (sp p))
  far_wedge {p} : p ∈ b.K → b.R ≤ ρ p → p 0 < 0
  far_model {p} : p ∈ b.K → b.R ≤ ρ p →
    b.c.g =ᶠ[𝓝 p] b.farMetric ∧ b.c.Ω =ᶠ[𝓝 p] b.farΩ

def Solves (p : V 4) : Prop :=
  Coord.ricci b.c.physical p = 0 ∧ b.c.d p = b.c.Ω p • defect 0 b.c.physical p

/-- Cone instead of top (either time orientation). -/
structure Cone (d : Data) : Prop extends b.Whole d where
  shape {p} : p ∈ b.K → p ≠ b.v →
    ∀ᶠ q in 𝓝 p, q ∈ b.K ↔ 0 ≤ b.s q ∧ 0 ≤ b.c.Ω q
  scri {p} : p ∈ b.K → p ≠ b.v → b.c.Ω p = 0 → Outflow b.c b.c.Ω p
  vertex : b.v ∈ b.K
  vertex_box : 0 < b.v 0
  Ω_zero : b.c.Ω b.v = 0
  crit : fderiv ℝ b.c.Ω b.v = 0
  hess : ∃ a : ℝ, a < 0 ∧ Coord.hessian b.c.g b.c.Ω b.v = a • b.c.g b.v
  cone_iff : ∀ᶠ q in 𝓝 b.v,
    q ∈ b.K ↔ 0 ≤ b.c.Ω q ∧ 0 ≤ Coord.gradUp b.c.g b.c.Ω q 0
  equations {p} : p ∈ interior b.K → 0 < b.c.Ω p → b.Solves p

/-- Window with spacelike top. -/
structure Top (d : Data) : Prop extends b.Whole d where
  shape {p} : p ∈ b.K →
    ∀ᶠ q in 𝓝 p, q ∈ b.K ↔ 0 ≤ b.s q ∧ 0 ≤ b.c.Ω q ∧ 0 ≤ b.w q
  scri {p} : p ∈ b.K → b.c.Ω p = 0 → Outflow b.c b.c.Ω p
  smooth {p} : p ∈ b.K → ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ b.w q
  top {p} : p ∈ b.K → b.w p = 0 →
    0 < p 0 ∧ 0 < Coord.gradUp b.c.g b.w p 0 ∧
      bil (b.c.g p) (Coord.gradUp b.c.g b.w p) (Coord.gradUp b.c.g b.w p) < 0
  equations {p} : p ∈ b.K → ∀ᶠ q in 𝓝 p,
    q ∈ closure {z | b.c.Ω z ≠ 0} ∧ (b.c.Ω q ≠ 0 → b.Solves q)

/-- Chart for re-cutting. Spatial labels are unchanged. -/
structure Packing (f : V 4 ≃ V 4) : Prop where
  cd : ContDiff ℝ ∞ f
  cdi : ContDiff ℝ ∞ f.symm
  spatial (p) : sp (f p) = sp p
  keeps {p} : p ∈ b.K → 0 ≤ p 0 → p ∈ b.cut

/-- Canonical box in such coordinates. For the cone case we only require
closed equations, to be upgraded off the compactum by `ClosedPastTheory`. -/
def box (f : V 4 ≃ V 4) : Box where
  K := f '' b.cut
  R := b.R
  c := b.c.pull f.symm 1
  v := f b.v
  w := b.w ∘ f.symm
  a := 0

end Region

/-- Long-box cutting criterion. Cf. Zc3.3 on moving the bend. -/
class Theory : Prop where
  cone {b : Region} {d} : b.Cone (reverse d) →
    ∃ f, b.Packing f ∧ (b.box f).ClosedPast d
  top {b : Region} {d} : b.Top d →
    ∃ f, b.Packing f ∧ (b.box f).Future d

/-- In particular, applicability of the theorem on AF limits. A past
cone already gives an eligible experiment; this includes the top tests
from all window regions, computed on the actual boxes in the criterion. -/
theorem Theory.tests (h : Theory) (hc : ClosedPastTheory)
    {s : AFSeed} (hs : s.Static)
    {b : Region} (hb : b.Cone (reverse s.d)) (rb : s.R ≤ b.R) :
    s.experiment ∈ Eligible ∧
    (∃ f, b.Packing f ∧ (b.box f).ClosedPast s.d ∧
      (b.box f).wave .past ∈ s.experiment.waves) ∧
    (∀ a : Region, a.Top s.d → s.R ≤ a.R →
      ∃ f, a.Packing f ∧ (a.box f).Future s.d ∧
        (a.box f).wave .future ∈ s.experiment.waves) := by
  obtain ⟨f, g, c⟩ := h.cone hb
  obtain ⟨_, e, w⟩ := Box.ClosedPast.eligible hc c hs rb
  refine ⟨e, ⟨f, g, c, w⟩, ?_⟩
  intro a ha ra
  obtain ⟨f, g, c⟩ := h.top ha
  exact ⟨f, g, c, Or.inr ⟨_, ⟨c, ra⟩, rfl⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Long
