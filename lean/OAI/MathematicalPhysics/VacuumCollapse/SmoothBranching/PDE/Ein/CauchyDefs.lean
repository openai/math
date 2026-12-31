module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceLambda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSecondDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabDefs

/-!
# Cauchy data and gauge completion

For a pair `(G, H)` of fields representing metric and coordinate velocity
on a slice, extract
* first fundamental form `dataH G`;
* second fundamental form `dataK G H`, future-normal convention
  `k = ⟨∇n, ·⟩`;
* gauge error `dataC S G H`.

Conversely with freedom to choose the first row, `assemble` recovers the
metric by blocks and `velocity` the velocity. See Lb3.1; Al2.1. We use
the cross components as coordinates for the lapse-shift choice.

Functions need only describe germs near points of interest.
The inverse identities hold pointwise (and require no regularity).
`vanish_of_constrainedAtΛ` produces the gauge Cauchy data needed
for propagation; cf. Lb3.1. Constraints include cosmological term when `Λ ≠ 0`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein

set_option autoImplicit false

open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-- Assemble from first row and spatial block; symmetric if the block is. -/
def assemble (r : V 4) (h : Mat 3 3) : Mat 4 4 :=
  Matrix.of <| Fin.cons r fun i => Fin.cons (r i.succ) (h i)

/-- The velocity-free terms in the second form formula.
We symmetrize to enforce symmetry even for arbitrary inputs. -/
def kBase (g : Mat 4 4) (ps : Fin 3 → Mat 4 4) : Mat 3 3 :=
  let dg : Fin 4 → Mat 4 4 := Fin.cons 0 ps
  Matrix.of fun i j =>
    ∑ a, sliceNormal g a *
      (((dg a i.succ j.succ + dg a j.succ i.succ) / 2 -
         ps i a j.succ - ps j a i.succ) / 2)

/-- Second form from the first jet. -/
def kJet (g : Mat 4 4) (ps : Fin 3 → Mat 4 4) (v : Mat 4 4) : Mat 3 3 :=
  kBase g ps + (sliceNormal g 0 / 2) • sliceMetric v

/-- Pure normal-symbol correction to the velocity. -/
def normalCorr (w : V 4) : Mat 4 4 :=
  Matrix.of fun i j => (if i = 0 then w j else 0) + (if j = 0 then w i else 0)

/-- Inverting `(kJet, gauge)` in the velocity variable. -/
def velocityJet (s : Settings) (g : Mat 4 4) (ps : Fin 3 → Mat 4 4)
    (k : Mat 3 3) (c : V 4) : Mat 4 4 :=
  let v := assemble 0 ((2 / sliceNormal g 0) • (k - kBase g ps))
  v + normalCorr ((g⁻¹ 0 0)⁻¹ • (c - gauge s g (Fin.cons v ps)))

/-- First form of slice data. -/
def dataH (G : V 3 → Mat 4 4) (x : V 3) : Mat 3 3 := sliceMetric (G x)

/-- Second form of slice data. -/
def dataK (G H : V 3 → Mat 4 4) (x : V 3) : Mat 3 3 :=
  kJet (G x) (grad G x) (H x)

/-- Gauge covector of slice data. -/
def dataC (S : V 3 → Settings) (G H : V 3 → Mat 4 4) (x : V 3) : V 4 :=
  gauge (S x) (G x) (Fin.cons (H x) (grad G x))

/-- Completion: coordinate velocity prescribed by second form and gauge. -/
def velocity (S : V 3 → Settings) (G : V 3 → Mat 4 4)
    (k : V 3 → Mat 3 3) (c : V 3 → V 4) (x : V 3) : Mat 4 4 :=
  velocityJet (S x) (G x) (grad G x) (k x) (c x)

/-- Gauge-fixed and vacuum-constrained at a point. -/
def ConstrainedAtΛ (Λ : ℝ) (S : V 3 → Settings) (G H : V 3 → Mat 4 4) (x : V 3) : Prop :=
  dataC S G H x = 0 ∧
  Coord.ham (dataH G) (dataK G H) x = 2 * Λ ∧
  Coord.mom (dataH G) (dataK G H) x = 0

class CauchyAPI : Prop where
  assemble_zero (r) (h) : assemble r h 0 = r
  assemble_apply_zero (r) (h) (i) : assemble r h i 0 = r i
  sliceMetric_assemble (r) (h) : sliceMetric (assemble r h) = h
  isSymm_assemble (r) {h : Mat 3 3} : h.IsSymm → (assemble r h).IsSymm
  assemble_sliceMetric {g : Mat 4 4} : g.IsSymm → assemble (g 0) (sliceMetric g) = g

  isSymm_dataK (G) {H : V 3 → Mat 4 4} {x} :
    (H x).IsSymm → (dataK G H x).IsSymm
  isSymm_velocity (S) (G) {k : V 3 → Mat 3 3} (c) {x} :
    (k x).IsSymm → (velocity S G k c x).IsSymm

  dataK_velocity (S) {G : V 3 → Mat 4 4} (k) (c) {x} :
    Sliced (G x) → dataK G (velocity S G k c) x = k x
  dataC_velocity (S) {G : V 3 → Mat 4 4} (k) (c) {x} :
    Sliced (G x) → dataC S G (velocity S G k c) x = c x
  velocity_data (S) {G H : V 3 → Mat 4 4} {x} :
    Sliced (G x) → (H x).IsSymm → velocity S G (dataK G H) (dataC S G H) x = H x

  contDiff_assemble : ContDiff ℝ ∞ (Function.uncurry assemble)
  contDiffAt_kJet {g : Mat 4 4} {ps v} :
    Sliced g →
    ContDiffAt ℝ ∞ (fun z => kJet z.1 z.2.1 z.2.2) (g, ps, v)
  contDiffAt_velocityJet {s} {g : Mat 4 4} {ps k c} :
    Sliced g →
    ContDiffAt ℝ ∞ (fun z => velocityJet z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (s, g, ps, k, c)

  dataK_congr {G G' H H' : V 3 → Mat 4 4} {x} :
    G =ᶠ[𝓝 x] G' → H x = H' x → dataK G H x = dataK G' H' x
  dataC_congr {S S' : V 3 → Settings} {G G' H H' : V 3 → Mat 4 4} {x} :
    S x = S' x → G =ᶠ[𝓝 x] G' → H x = H' x → dataC S G H x = dataC S' G' H' x
  velocity_congr {S S' : V 3 → Settings} {G G' : V 3 → Mat 4 4}
    {k k' : V 3 → Mat 3 3} {c c' : V 3 → V 4} {x} :
    S x = S' x → G =ᶠ[𝓝 x] G' → k x = k' x → c x = c' x →
    velocity S G k c x = velocity S' G' k' c' x
  constrainedAtΛ_congr {Λ} {S S' : V 3 → Settings} {G G' H H' : V 3 → Mat 4 4} {x} :
    S x = S' x → G =ᶠ[𝓝 x] G' → H =ᶠ[𝓝 x] H' →
    (ConstrainedAtΛ Λ S G H x ↔ ConstrainedAtΛ Λ S' G' H' x)

  dataC_slice (S) {g : V 4 → Mat 4 4} {t x} :
    DifferentiableAt ℝ g (tx t x) →
    dataC (slice S t) (slice g t) (slice (pd 0 g) t) x = C S g (tx t x)
  dataK_slice {g : V 4 → Mat 4 4} {t x} :
    Coord.IsMetricAt 1 g (tx t x) →
    dataK (slice g t) (slice (pd 0 g) t) x =
      Coord.second g (tx t) x (sliceNormal (g (tx t x)))
  gcΛ (Λ : ℝ) {g : V 4 → Mat 4 4} {t x} :
    Coord.IsMetricAt 2 g (tx t x) → Sliced (g (tx t x)) →
    let h := dataH (slice g t)
    let k := dataK (slice g t) (slice (pd 0 g) t)
    let E := Coord.einstein g (tx t x) + Λ • g (tx t x)
    let n := sliceNormal (g (tx t x))
    Coord.ham h k x - 2 * Λ = 2 * bil E n n ∧
      ∀ i, Coord.mom h k x i = bil E n (Pi.single i.succ 1)

  vanish_of_constrainedAtΛ {Λ} {S : V 4 → Settings} {g : V 4 → Mat 4 4} {t x} :
    Coord.IsMetricAt 2 g (tx t x) → Sliced (g (tx t x)) →
    ContDiffAt ℝ 1 S (tx t x) → FΛ Λ S g (tx t x) = 0 →
    (∀ᶠ y in 𝓝 x, ConstrainedAtΛ Λ (slice S t) (slice g t) (slice (pd 0 g) t) y) →
    C S g (tx t x) = 0 ∧ grad (C S g) (tx t x) = 0
  constrainedAtΛ_of_vanish {Λ} {S : V 4 → Settings} {g : V 4 → Mat 4 4} {t x} :
    Coord.IsMetricAt 2 g (tx t x) → Sliced (g (tx t x)) →
    ContDiffAt ℝ 1 S (tx t x) → FΛ Λ S g (tx t x) = 0 →
    C S g (tx t x) = 0 → grad (C S g) (tx t x) = 0 →
    ConstrainedAtΛ Λ (slice S t) (slice g t) (slice (pd 0 g) t) x

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein
