module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalPassage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalVariationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.EmitterHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cylinder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip.Defs

/-!
# Visible reflecting collapse

Causal conclusions of the visible part of “Visible collapse at fixed charges”,
items 2–3, to be used at `X : Universe` with `X.MG`. See also ADm.
We also specify a ray condition for “Bulk and both radiation fields”.

As elsewhere both compactified and physical metrics are in the same ambient
charts; regions can change. The Cauchy horizon and reception refer to causality
in the compactification with wall. Timelike geodesics, the extension obstruction
at the tip, Jacobi/curvature effects on the emitters and (separately specified)
possible futures refer to the physical metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff Matrix

/-- Markings for a visible collapse. The regions `D` and `S` are extensions
(including wall), `d` the deadline, `H` the horizon cylinder including its cut
on the wall. The emitters `γ` are given on intervals `(a,0)` (index true:
timelike, proper time; false: null, affine time). `tip` is a filter expressing
approach to the tip. See `IsCollapse` for the meaning. -/
structure Runaway (X : Universe) where
  d : sph 2 → ℝ
  H : Cylinder X.M
  D : Set X.M
  S : Set X.M
  a : Bool → ℝ
  γ : Bool → ℝ → Tangent X.M
  tip : Filter X.M

/-- Physical initial slice in Euclidean coordinates for applying `ObserverExit`. -/
def Universe.baseSlice (X : Universe) (x : V 3) : X.M :=
  X.σ ((Real.sqrt (1 + x ⬝ᵥ x))⁻¹ • x)

/-- The horizon in a region across the horizon.
Frontier is relative to that region. -/
structure Universe.Beyond (X : Universe) (k : ℕ∞ω) (D H : Set X.M) : Prop where
  wall : X.W.Good k D
  connected : IsConnected D
  strong : X.h.StronglyCausal D
  subset : X.U ⊆ D
  past : X.h.PastSet D X.U
  frontier_eq : (D ∩ closure X.U) \ X.U = H
  horizon_eq : X.h.horizon D X.initial = H

/-- Times reachable on the given angle of the wall from a given event.
No artificial restriction on wall time. -/
def Universe.reached (X : Universe) (x : X.M) (θ : sph 2) : Set ℝ :=
  {t | ∃ y ∈ X.face, X.mark y = (t, θ) ∧ X.h.Causal X.U x y}

namespace Runaway

variable {X : Universe} (r : Runaway X)

def cutMap (θ : sph 2) : cyl := (r.d θ, θ)

/-- Wall angle of the exceptional generator. -/
def scar : sph 2 := (X.mark (r.H.e (1, r.H.star))).2

def cut : Set X.M :=
  {x ∈ X.W.face r.D | X.mark x ∈ range r.cutMap}

def retained : Set X.M :=
  r.H.e '' {p ∈ Cylinder.domain | p.2 ≠ r.H.star}

/-- Approach to the singular end.

* Concretely, we have a chart with a chamber of shrinking spacelike disks,
  `tip` the filter of its tail. See `Tip.approach`, `Tip.Contracting`.
* Future causal paths can only escape through the horizon or through the tip.
* Tip escapes even in a continuous physical extension (C¹ isometric embedding
  into a time-oriented spacetime with continuous metric).
* The past end of the horizon belongs to this **same** singular end: even away
  from any compact, all sufficiently far points on the horizon are chronologically
  accessible from all sufficiently deep tip points (threshold may depend on point).
  In particular, topologically, emitters and past tails of generators escape into
  one and the same end. We even ask for these connections in the ordinary closure
  of the greatest Cauchy development in `D`.
-/
structure TipEnd : Prop where
  chamber : ∃ e : OpenPartialHomeomorph X.M (V 4),
    IsChart X.M ∞ e ∧ World.iCoords ⊆ e.target ∧ MapsTo e.symm World.iCoords X.phys ∧
    Tip.Contracting (X.g.inChart e).mat ∧ r.tip = Tip.approach e
  future : X.phys ∩ X.future ∈ r.tip
  escape : ∀ K, IsCompact K → K ⊆ r.D → Kᶜ ∈ r.tip
  exit : ∀ {I : Set ℝ} {p : ℝ → X.M}, I.OrdConnected → I.Nonempty →
    X.h.CausalOn p I → MapsTo p I X.U →
      (∃ x ∈ X.U ∪ r.H.complete, Tendsto p (upperEnd I) (𝓝 x)) ∨
      Tendsto p (upperEnd I) r.tip
  obstruction : ∀ {N : Mfd 4} {g : Lor N} {U : Set N} {f : X.M → N},
    X.g.IsoEmb g 0 X.phys U f → IsOpen U → g.GoodOn U →
      ∀ x ∈ U, Disjoint (map f r.tip) (𝓝 x)
  reaches : ∀ K, IsCompact K → K ⊆ r.D →
    ∀ᶠ t in atBot, ∀ θ, ∀ᶠ x in r.tip,
      X.h.Chron ((X.U ∪ r.H.complete) \ K) x (r.H.e (t, θ))

/-- Light from late points on each emitter reaches all wall angles with first
arrival approaching deadline, uniformly. Geodesic segment in affine
parameter for the compactified metric. -/
def FirstArrival : Prop :=
  ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[<] (0 : ℝ), ∀ θ : sph 2,
    ∃ t, IsLeast (X.reached (r.γ i s).base θ) t ∧ t < r.d θ ∧ r.d θ < t + ε ∧
      ∃ p : ℝ → Tangent X.M,
        (p 0).base = (r.γ i s).base ∧
        (p 1).base ∈ X.face ∧ X.mark (p 1).base = (t, θ) ∧
        (∀ u ∈ Ico (0 : ℝ) 1, (p u).base ∈ X.phys) ∧
        X.h.GeoOn p (Icc 0 1) ∧ X.h.IsCausal (p 0) ∧ X.h.normSq (p 0) = 0

/-- Strict access up to the wall; yields the strict-delay statement of ADo2
using boundary causality in the greatest development (apply strict access,
then perturb target vertically down into the greatest development). -/
def Strict : Prop :=
  ∀ x ∈ X.U, ∀ t, t < 1 → ∀ θ,
    (x, r.H.e (t, θ)) ∈ closure {p : X.M × X.M | X.h.Causal X.U p.1 p.2} →
    X.h.Chron r.D x (r.H.e (1, θ))

/-- The geometric and causal features. -/
structure Features (k : ℕ) : Prop where
  order : 2 ≤ k
  deadline_positive : ∀ θ, 0 < r.d θ
  deadline_cd : Cd (sph 2) line k r.d
  deadline_smooth : ∀ θ, θ ≠ r.scar → CdAt (sph 2) line ∞ r.d θ
  deadline_spacelike : ∀ θ, ((sph 2).pullback cyl r.cutMap cylMetric θ).PosDef
  deadline_cut : range r.cutMap ⊆ X.W.dom r.D
  future_eq : X.W.dom X.future = {q : cyl | 0 ≤ q.1 ∧ q.1 < r.d q.2}
  full : X.Beyond k r.D r.H.complete
  cylinder : r.H.IsNull X.h k
  cylinder_end : r.H.NullEnd X.Ω r.D r.cut
  cylinder_phys : r.H.image = r.H.complete ∩ interior r.D
  cd : ∀ p ∈ Cylinder.domain, CdAt cyl X.M k r.H.e p
  smooth : ∀ p ∈ Cylinder.domain, p.2 ≠ r.H.star → ∀ᶠ q in 𝓝 p, CdAt cyl X.M ∞ r.H.e q
  smaller : X.Beyond ∞ r.S r.retained
  subset : r.S ⊆ r.D
  retains : r.S ∩ r.H.complete = r.retained
  panels : X.g.Panels X.phys r.H.good
  tipEnd : r.TipEnd
  emit : ∀ i, X.g.IsEmitter X.phys true i (r.a i) (r.γ i)
  positive : ∀ i (C : ℝ), ∃ᶠ s in 𝓝[<] 0, C < X.g.kretsch (r.γ i s).base
  negative : ∀ i (C : ℝ), ∃ᶠ s in 𝓝[<] 0, X.g.kretsch (r.γ i s).base < C
  approach : ∀ i, Tendsto (fun s => (r.γ i s).base) (𝓝[<] 0) r.tip
  first : r.FirstArrival
  cont_first : ∀ i, ∀ᶠ s in 𝓝[<] (0 : ℝ), ∀ θ,
    ContinuousAt (fun p : ℝ × sph 2 => sInf (X.reached (r.γ i p.1).base p.2)) (s, θ)
  visible : X.phys ⊆ X.h.chronPast X.U X.face
  noTrap : X.g.NoWeakTrap X.phys
  finite : ∀ p : Tangent X.M, p.base ∈ X.phys → X.g.time p.base p.vec →
    BddAbove (X.g.life X.phys p)
  slice : X.g.InitialSlice X.baseSlice
  embedding : IsEmbedding X.baseSlice
  range_eq : range X.baseSlice = X.initial ∩ X.phys
  observers : X.g.ObserverExit (interior r.S) X.phys r.H.good X.baseSlice
  strict : r.Strict

/-- Visible collapse through at least order `k`. -/
def IsCollapse (k : ℕ) : Prop :=
  ∃ j ≥ k, r.Features j

lemma IsCollapse.mono {r : Runaway X} {k n : ℕ} (h : r.IsCollapse k) (hn : n ≤ k) :
    r.IsCollapse n :=
  let ⟨_, hj, hf⟩ := h; ⟨_, hn.trans hj, hf⟩

/-- All null geodesics ending at the tip come from `window` on the wall.
Both limits here are for the maximal geodesic in the physical MG. -/
def Back (window : Set cyl) : Prop :=
  ∀ p : Tangent X.M, p.base ∈ X.phys → p.vec ≠ 0 → X.g.IsCausal p → X.g.normSq p = 0 →
    Tendsto (X.g.pos X.phys p) (upperEnd (X.g.life X.phys p)) r.tip →
      ∃ x ∈ X.face, X.mark x ∈ window ∧
        Tendsto (X.g.pos X.phys p) (lowerEnd (X.g.life X.phys p)) (𝓝 x)

end Runaway

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
