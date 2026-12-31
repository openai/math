module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Mode
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Recording families

Geometry and label predicates for ADn1. See `Record.Headline` for the
statement, including comparisons of the physical spacetimes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-- The induced wall causal relation is precisely cylinder causality. -/
def Wall.Causality {M : Mfd 4} (W : Wall M) (U : Set M) : Prop :=
  ∀ x ∈ W.face U, ∀ y ∈ W.face U, W.h.Causal U x y ↔
    Real.arccos ((W.mark x).2.1 ⬝ᵥ (W.mark y).2.1) ≤
      ((W.mark y).1 : ℝ) - (W.mark x).1

namespace Record

abbrev Signal := cyl → Mat 3 3

/-- Parameterized null half-circle, extended by the same formula. -/
def Arc (c : ℝ → cyl) : Prop :=
  ∃ (t : ℝ) (a b : sph 2), a.1 ⬝ᵥ b.1 = 0 ∧
    ∀ s, (c s).1 = t + s ∧
      (c s).2.1 = Real.cos s • a.1 + Real.sin s • b.1

/-- Null average inequality. -/
def Average (D : Set cyl) (τ : Signal) : Prop :=
  ∀ c, Arc c → MapsTo c (Icc 0 Real.pi) D →
    let f (s : ℝ) := Real.sin s ^ 3 * bil (τ (c s)) (vel cyl c s) (vel cyl c s)
    ContinuousOn f (Icc 0 Real.pi) ∧ 0 ≤ ∫ s in 0..Real.pi, f s

/-- Time past the deadline. -/
def gap (d : sph 2 → ℝ) (q : cyl) : ℝ := (q.1 : ℝ) - d q.2

def strip (d b : sph 2 → ℝ) : Set cyl :=
  {q | 0 < gap d q ∧ gap d q < b q.2}

variable {X : Universe}

def world (M : Mode) (r : Runaway X) : Set X.M :=
  if M.smooth then r.S else r.D

structure Taper (M : Mode) (r : Runaway X) (b : sph 2 → ℝ) : Prop where
  continuous : Continuous b
  zero : M.smooth → b r.scar = 0
  positive : ∀ θ, (M.smooth → θ ≠ r.scar) → 0 < b θ
  open_strip : IsOpen (strip r.d b)
  nonempty_strip : (strip r.d b).Nonempty

def spanDom (r : Runaway X) (b : sph 2 → ℝ) : Set cyl :=
  X.dom ∪ {q | 0 ≤ gap r.d q ∧ gap r.d q < b q.2}

/-- We use extensions in the same ambient manifold. -/
structure Arm (M : Mfd 4) where
  w : Wall M
  V : Set M

abbrev Arm.τ {M : Mfd 4} (Y : Arm M) : Signal :=
  Y.w.stress Y.V

def Arm.physical {M : Mfd 4} (Y : Arm M) : Region :=
  ⟨M, Y.w.g, interior Y.V⟩

/-- Reflecting extension: same pre via inclusion, same marking,
retains through the regular (or full) cut (in particular a late tail on
each regular generator). `cone` equality includes metric equality. -/
structure Extension (M : Mode) (r : Runaway X) (b : sph 2 → ℝ) (Y : Arm X.M) : Prop where
  good : Y.w.Good M.wall Y.V
  rel_open : RelOpen Y.V (world M r)
  connected : IsConnected Y.V
  physical_connected : IsConnected (interior Y.V)
  subset : X.U ⊆ Y.V
  eq_cone : EqOn Y.w.h.cone X.h.cone X.U
  eq_scale : EqOn Y.w.Ω X.Ω X.U
  eq_mark : Y.w.mark = X.mark
  eq_face : Y.w.face Y.V = X.W.face Y.V
  dom : Y.w.dom Y.V = spanDom r b
  end_mem : ∀ θ, (M.smooth → θ ≠ r.H.star) → r.H.e (1, θ) ∈ Y.V
  past : Y.w.h.PastSet Y.V X.U
  strong : Y.w.h.StronglyCausal Y.V
  causality : Y.w.Causality Y.V
  average : Average (spanDom r b) Y.τ

abbrev Hilbert := ℕ → unitInterval

/-- Signals of a recording family. Global uniform C⁰ in preferred
frames, and compact-open convergence of jets on the marked domain
(tested in local screens). Includes admissibility of actual jets. -/
structure Recording (M : Mode) {L : Type} [TopologicalSpace L]
    (D : Set cyl) (τ : L → Signal) : Prop where
  stress : ∀ i, IsStress M.reg D (τ i)
  admissible : ∀ i (S : Screen), S.Valid → ∀ x ∈ S.D, S.e x ∈ D →
    ∀ m, M.Allows m → S.jet m (τ i) x ∈ Ward m
  continuous : Continuous (fun i => UniformFun.ofFun (τ i))
  plays : ∀ i (S : Screen), S.Valid → ∀ x ∈ S.D, S.e x ∈ D →
    TendsCAt M.reg (𝓝 i) (fun j => S.read (τ j)) (S.read (τ i)) x

/-- Coverage of a set by finitely many compact pieces of screens. -/
def Covered (D : Set cyl) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (C : ι → Screen) (K : ι → Set (V 3)),
    (∀ i, (C i).Valid ∧ IsCompact (K i) ∧ K i ⊆ (C i).D) ∧ D ⊆ ⋃ i, (C i).e '' (K i)

/-- Continuous for the uniform norms of stress jets on D, measured on
compact pieces of screens. We also state finite coverage (`Covered`)
in our results, so this gives actual uniform norms on D. -/
def Steady {L : Type} [TopologicalSpace L] (D : Set cyl) (n : ℕ)
    (τ : L → Signal) : Prop :=
  ∀ (C : Screen), C.Valid → ∀ K, IsCompact K → K ⊆ C.D →
    let V := K ∩ C.e ⁻¹' D
    (∀ l, ∃ R, ∀ x ∈ V, ‖C.jet n (τ l) x‖ ≤ R) ∧
    Continuous (fun l => UniformFun.ofFun (V.domRestrict (C.jet n (τ l))))

/-- Through control. Intermediate criterion for `Steady`. -/
def Through (M : Mode) {L : Type} [TopologicalSpace L] (D : Set cyl)
    (U : Set L) (τ : L → Signal) : Prop :=
  ∀ (C : Screen), C.Valid → ∃ f : L → V 3 → Mat 3 3,
    (∀ u ∈ U, EqOn (f u) (C.read (τ u)) (C.D ∩ C.e ⁻¹' D)) ∧
    ∀ u ∈ U, ∀ x ∈ C.D, C.e x ∈ closure D →
      TendsCAt (M.k + 1 : ℕ) (𝓝 u) f (f u) x

/-- One request to sample, including coordinates for specifying jets. -/
structure Sample where
  S : Screen
  x : V 3
  m : ℕ

def Sample.q (s : Sample) : cyl := s.S.e s.x

structure Sample.Valid (s : Sample) (M : Mode) (U : Set cyl) : Prop where
  valid : s.S.Valid
  x_mem : s.x ∈ s.S.D
  q_mem : s.q ∈ U
  allows : M.Allows s.m

variable {ι : Type}

structure Requests (M : Mode) (d b : sph 2 → ℝ) (s : ι → Sample) : Prop where
  valid : ∀ i, (s i).Valid M (strip d b)
  injective : Function.Injective fun i => (s i).q
  tends : Tendsto (fun i => gap d (s i).q) cofinite (𝓝 0)

/-- Independent balls, with a little room by including their boundaries. -/
structure Range (s : ι → Sample) where
  center : (i : ι) → Ward (s i).m
  radius : ι → ℝ
  positive : ∀ i, 0 < radius i

abbrev Range.Track {s : ι → Sample} (R : Range s) :=
  (i : ι) → Metric.closedBall (R.center i) (R.radius i)

/-- Label: prescribed record and independent Hilbert cube parameter. -/
abbrev Range.Label {s : ι → Sample} (R : Range s) :=
  R.Track × Hilbert

/-- Realization and recovery. The embedding uses ordinary pointwise
convergence (so in particular recovers the label continuously). -/
structure Prescribes (scar : sph 2) (d b : sph 2 → ℝ) {s : ι → Sample}
    (R : Range s) (τ : R.Label → Signal) : Prop where
  realizes : ∀ l i, (s i).S.jet (s i).m (τ l) (s i).x = (l.1 i).val.val
  recovers : ∃ (θ : sph 2) (u : ℕ → cyl), θ ≠ scar ∧ 0 < b θ ∧
    Tendsto u atTop (𝓝 (d θ, θ)) ∧
    (∀ n, u n ∈ strip d b) ∧ (∀ n i, u n ≠ (s i).q) ∧ Function.Injective u ∧
    ∀ k : ℕ, IsEmbedding (fun l n => τ l (u (n+k)))

/-- Pairwise distinction by value at every point. -/
def EveryPoint {L : Type} (U : Set cyl) (τ : L → Signal) : Prop :=
  ∀ i j, i ≠ j → ∀ q ∈ U, τ i q ≠ τ j q

/-- No interior accumulation point of pairwise coincidences, i.e.
the coincidence set is closed and discrete in `U`. -/
def Scattered {L : Type} (U : Set cyl) (τ : L → Signal) : Prop :=
  ∀ i j, i ≠ j → ∀ q ∈ U, ∀ᶠ p in 𝓝[≠] q, τ i p ≠ τ j p

/-- Measure Hausdorff dimension with ordinary ambient coordinates. -/
def outline (p : cyl) : ℝ × V 3 :=
  (p.1, p.2.1)

def Thick (U : Set cyl) : Prop :=
  0 < dimH (outline '' U)

/-- Encodes the label in readings on subsets of positive Hausdorff
dimension in U, or, in smooth mode, even subsets with an accumulation
point in U. Both pointwise and uniform convergence of values give back
the topology of labels. In smooth mode we also include the
non-accumulation property. -/
structure Encodes (M : Mode) {L : Type} [TopologicalSpace L]
    (U : Set cyl) (τ : L → Signal) : Prop where
  scattered : M.smooth → Scattered U τ
  embeds : ∀ A : Set cyl,
    (Thick (A ∩ U) ∨ (M.smooth ∧ ∃ q ∈ U, AccPt q (𝓟 A))) →
    IsEmbedding (fun i => A.domRestrict (τ i)) ∧
    IsEmbedding (fun i => UniformFun.ofFun (A.domRestrict (τ i)))

end Record

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
