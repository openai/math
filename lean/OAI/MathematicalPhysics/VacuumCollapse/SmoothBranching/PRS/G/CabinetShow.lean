module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CapWing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev

/-!
# Relating the open diamond chart and the completion

Cf. PRS VI.A.1–2. In the full physical chart on ℝ⁴,
time increases towards the future. In wing charts on a half-space, time
increases outward.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped ContDiff Topology

/-- Convert from outward to full physical coordinates. -/
def orient (b : Bool) (p : V 4) : V 4 := tx (sign b * p 0) (sp p)

/-- Identification of a wing's physical part with the half-space, including
the map on the seam. `g` is the physical metric expressed in half-space
coordinates; in the two-wing setting, `g` should be the pullback under
`orient` from the full physical chart. -/
structure CapWing.Shows (w : CapWing) (R : ℝ) (g : V 4 → Mat 4 4)
    (psi : V 4 → V 4) : Prop where
  bijOn : BijOn psi {p | 0 ≤ p 0} (w.bulk R)
  base (x) : psi (tx 0 x) = CapWing.base R x
  smooth (p : V 4) : 0 ≤ p 0 → ∀ᶠ q in 𝓝 p,
    ContDiffAt ℝ ∞ psi q ∧ (jacmat psi q).det ≠ 0
  pull (p : V 4) : 0 ≤ p 0 → p ≠ 0 →
    g =ᶠ[𝓝 p] Coord.pullback psi w.c.physical
  cone (p : V 4) : 0 ≤ p 0 → p ≠ 0 →
    (Cone.ofSlice (w.c.physical (psi p))).pull (jacmat psi p) = Cone.ofSlice (g p)

/-- Joint smooth dependence *through*: `TendsCAt` locally in the total space. -/
def Through {X : Type} [TopologicalSpace X] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X → E → F) (x : X) (p : E) : Prop :=
  ∀ᶠ z in 𝓝 (x,p), TendsCAt ∞ (𝓝 z.1) f (f z.1) z.2

lemma Through.tends {X : Type} [TopologicalSpace X] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E → F} {x : X} {p : E} (h : Through f x p) :
    TendsCAt ∞ (𝓝 x) f (f x) p :=
  (show ∀ᶠ _z in 𝓝 (x,p), _ from h).self_of_nhds

open scoped Matrix.Norms.Elementwise

/-- Continuity of the conformal completion. Used together with a
smoothly varying identification `psi` as in `Shows`. Thus, although
the closed caps can move, they are each the closure of their bulk,
which has that parametrization; they have closed graph (in fact compact
modulo the fixed static wedge); and one has ordinary smooth convergence
*through* the boundary, via extended fields on neighborhoods. -/
structure CapWing.Sweep {X : Type} [TopologicalSpace X]
    (w : X → CapWing) (R : ℝ) : Prop where
  closure (x) : closure ((w x).bulk R) = (w x).area R
  compact : IsCompact {z : X × V 4 | z.2 ∈ (w z.1).K}
  vertex : Continuous (fun x => (w x).v)
  vacuum (x p) : p ∈ (w x).area R → p ≠ 0 →
    ∀ᶠ z in 𝓝 (x,p), (w z.1).c.Vacuum ∞ z.2
  metric (x p) : p ∈ (w x).area R → p ≠ 0 →
    Through (fun z => (w z).c.g) x p
  scale (x p) : p ∈ (w x).area R →
    Through (fun z => (w z).c.Ω) x p
  inverse (x p) : p ∈ (w x).area R → p ≠ 0 →
    Through (fun z q => ((w z).c.g q)⁻¹) x p
  divided (x p) : p ∈ (w x).area R → p ≠ 0 →
    Through (fun z => (w z).c.d) x p

/-- For a regular diamond. Also at its center one has the metric
identification as in `Shows`; inextendible causal curves (now taken
in the full physical chart) have endpoints through the identification.
Here `g` is the physical metric in the full chart. -/
structure CapWing.Arrives (w : CapWing) (R : ℝ) (b : Bool) (g : V 4 → Mat 4 4)
    (psi : V 4 → V 4) : Prop where
  vacuum : ∀ᶠ p in 𝓝 0, w.c.Vacuum ∞ p
  pull : Coord.pullback (orient b) g =ᶠ[𝓝 0] Coord.pullback psi w.c.physical
  endpt (l : ℝ → V 4) : (Lor.ofSlice g).Line univ l →
    let L := if b then (atTop : Filter ℝ) else atBot
    (∀ᶠ t in L, 0 < orient b (l t) 0) ∧
    ∃ q ∈ w.face R, Tendsto (psi ∘ orient b ∘ l) L (𝓝 q)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
