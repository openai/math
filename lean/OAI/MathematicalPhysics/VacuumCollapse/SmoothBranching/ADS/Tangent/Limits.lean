module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Stability

/-!
# Tangent experiments: limits

See ADj. In the diagonal over tangent experiments we use separability for the
center data and waveform tests. Bulk convergence follows by ordinary Cauchy
stability on both sides of the center. This gives the same two-sided realization
as in ADj1 without having to track the convergence of gauges across bent joins
(cf. ADj2.3); once we have center-slice hits and early visibility, we no longer
need to use the quiet box.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Use positive wall times for readings. -/
def wallTimes (X : Universe) : Set cyl := X.dom ∩ {q | 0 < q.1}

/-- In the initial future and too late to signal wall times up to T−1. -/
def late (X : Universe) (T : ℝ) : Set X.M :=
  X.future \ X.h.past X.U {y ∈ X.face | (X.mark y).1 ≤ T - 1}

/-- Embedding candidate for bulk realization. -/
structure Placement (M : Mfd 4) (X : Universe) where
  center : Center X
  source : Set M
  map : M → X.M

namespace Placement

variable {M : Mfd 4} {X : Universe} (a : Placement M X)

/-- Pullback in core units. -/
def induced (m : ℝ) : Lor M :=
  (X.g.scale ((m ^ 2)⁻¹)).pullback M a.map

structure Valid (r : Scale) (g : Lor M) (σ : V 3 → M) : Prop where
  center : a.center.Good
  centerLate : a.center.slice ⊆ late X r.T
  isOpen : IsOpen a.source
  precompact : IsCompact (closure a.source)
  mapsTo : MapsTo a.map a.source (late X r.T ∩ X.phys)
  embedded : InjOn a.map a.source
  cd : CdOn M X.M ∞ a.map a.source
  det : ∀ p ∈ a.source, (jac M X.M a.map p).det ≠ 0
  centerMap : ∀ x, σ x ∈ a.source → x ∈ a.center.ball ∧ a.map (σ x) = a.center.σ x
  orientation : ∀ p ∈ a.source, ∃ v, g.time p v ∧ (a.induced r.m).time p v

end Placement

/-- Smooth convergence on compacta by uniform jet tests in fixed charts.
Used with metrics eventually smooth on each compact. -/
def MetricTest {M : Mfd 4} (G g : Lor M) (q : M) (K : Set M) (k : ℕ) : Prop :=
  ∀ z ∈ K, ContDiffAt ℝ k (G.inChart (M.chart q)).mat (M.chart q z) ∧
    JetClose k (tol k) (G.inChart (M.chart q)).mat (g.inChart (M.chart q)).mat (M.chart q z)

def LocalSmoothLimit {M : Mfd 4} (G : ℕ → Lor M) (g : Lor M) (U : Set M) : Prop :=
  ∀ (q : M) (K : Set M), IsCompact K → K ⊆ U → K ⊆ (M.chart q).source →
    ∀ k, ∀ᶠ n in atTop, MetricTest (G n) g q K k

/-- Realization of the whole two-sided spacetime in the initial futures.
Quantified on tails: as usual we can discard finitely many terms. -/
structure Realization (R : ℕ → Scale) (X : ℕ → Universe)
    {M : Mfd 4} (g : Lor M) (U : Set M) (σ : V 3 → M) (a : ∀ n, Placement M (X n)) : Prop where
  valid : ∀ᶠ n in atTop, (a n).Valid (R n) g σ
  monotone : Monotone (fun n => (a n).source)
  inside : ∀ n, closure (a n).source ⊆ U
  exhaustion : ∀ K : Set M, IsCompact K → K ⊆ U → ∀ᶠ n in atTop, K ⊆ (a n).source
  center : ∀ k, ∀ᶠ n in atTop, (a n).center.Valid k (R n).T
  limit : LocalSmoothLimit (fun n => (a n).induced (R n).m) g U

namespace Experiment

variable (E : Experiment)

/-- Finite hit. Includes offset and center accuracy tests. -/
structure Hit (r : Scale) (O : Offset) (X : Universe) (o : Offset) (k : ℕ)
    (ts : List E.Test) : Prop where
  fits : Fits r O o k
  center : ∃ c : Center X, c.Hit r E.data k
  passes : ∀ a ∈ ts, a.Pass (wallTimes X) X.stress r.m o k

/-- Realizations on exhausting regions of the two-sided maximal development.
There is such a development. You can use any development you like, in
particular *the same* one across any number of robustness tests. -/
def bulk (R : ℕ → Scale) (X : ℕ → Universe) : Prop :=
  (∃ (M : Mfd 4) (g : Lor M) (σ : V 3 → M), g.MG univ σ ∧ g.data σ = E.data) ∧
  ∀ {M : Mfd 4} {g : Lor M} {U : Set M} {σ : V 3 → M},
    g.Dev U σ → g.data σ = E.data → ∃ a, Realization R X g U σ a

structure Occurs (R : ℕ → Scale) (O : ℕ → Offset) (X : ℕ → Universe) (o : ℕ → Offset) : Prop where
  sync (k : ℕ) : ∀ᶠ n in atTop, Fits (R n) (O n) (o n) k
  radiation (a : E.Test) (k : ℕ) :
    ∀ᶠ n in atTop, a.Pass (wallTimes (X n)) (X n).stress (R n).m (o n) k
  realization : E.bulk R X

variable {E}

theorem Hit.mono {r : Scale} {O o : Offset} {X : Universe} {ts ts' : List E.Test} {j k : ℕ}
    (h : E.Hit r O X o k ts) (hm : 0 < r.m) (hm' : r.m ≤ 1) (hj : j ≤ k) (ht : ts' ⊆ ts) :
    E.Hit r O X o j ts' :=
  ⟨h.fits.mono hm hm' hj,
   h.center.imp (fun _ hc => hc.mono hj),
   fun _ ha => (h.passes _ (ht ha)).mono hj⟩

/-- In particular there is pointwise convergence. -/
theorem Occurs.pointwise {R : ℕ → Scale} {O o : ℕ → Offset} {X : ℕ → Universe}
    (h : E.Occurs R O X o) {w : Waveform} (hw : w ∈ E.waves) {q : cyl} (hq : q ∈ w.dom) :
    Tendsto (fun n => (R n).m • (X n).stress (stamp (R n).m w.pol (o n w.pol) q))
      atTop (𝓝 (w.signal q)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_tol_lt hε
  let a : E.Test := ⟨w, hw, {q}, isCompact_singleton, singleton_subset_iff.mpr hq⟩
  exact (h.radiation a k).mono (fun _ hn => (hn q rfl).2.dist_lt.trans hk)

end Experiment

/-- An open set of successes as in `Scale.Meets`, with an offset
common to the whole open set. -/
def Shared (r : Scale) (O : Offset) (k : ℕ) (P : Universe → Offset → Prop) : Prop :=
  ∃ o, Fits r O o k ∧ r.Meets k (fun X => P X o)

/-- Universal regular tangent experiment succeeds along R, openly, with
offsets synchronized to O. At each sufficiently high stage it works for any datum
in an open set meeting the reference charge level. P simply records which
witnesses to use. Thus one can have exact charge agreement throughout, robustly
with relative neighborhoods; the experiments are also robust allowing
super-small charge deviations. -/
def Regular (R : ℕ → Scale) (O : ℕ → Offset) (E : Experiment) : Prop :=
  ∃ P : ℕ → Universe → Offset → Prop,
    (∀ᶠ n in atTop, Shared (R n) (O n) (n+1) (P n)) ∧
    ∀ (X : ℕ → Universe) (o : ℕ → Offset), (∀ᶠ n in atTop, (R n).Comp (n+1) (X n) ∧ P n (X n) (o n)) →
      E.Occurs R O X o

/-- One sequence realizing every experiment along some subsequence; same openness
convention as for `Regular`. -/
def Single (R : ℕ → Scale) (O : ℕ → Offset) (A : Set Experiment) : Prop :=
  ∃ P : ℕ → Universe → Offset → Prop,
    (∀ᶠ n in atTop, Shared (R n) (O n) (n+1) (P n)) ∧
    ∀ E ∈ A, ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ (X : ℕ → Universe) (o : ℕ → Offset),
        (∀ᶠ n in atTop, (R n).Comp (n+1) (X n) ∧ P n (X n) (o n)) →
          E.Occurs (R ∘ f) (O ∘ f) (X ∘ f) (o ∘ f)

/-- Schedules of finite requests (ADj2.4). -/
class DenseAPI : Prop where
  exhaust {E : Experiment} (hE : E.Valid) :
    ∃ ts : ℕ → List E.Test, ∀ (R : ℕ → Scale) (O : ℕ → Offset) (X : ℕ → Universe) (o : ℕ → Offset),
      (∀ᶠ n in atTop, (R n).Good (n+1) ∧ (R n).Comp (n+1) (X n) ∧
        E.Hit (R n) (O n) (X n) (o n) (n+1) (ts n)) →
      E.Occurs R O X o

  dense (A : Set Experiment) (hA : ∀ E ∈ A, E.Valid) :
    ∃ ts : ℕ → List (Σ e : A, List e.val.Test), ∀ (R : ℕ → Scale) (O : ℕ → Offset),
      (∀ᶠ n in atTop, (R n).Good (n+1) ∧ ∀ p ∈ ts n,
        Shared (R n) (O n) (n+1) (fun X o => p.fst.val.Hit (R n) (O n) X o (n+1) p.snd)) →
      (∀ E ∈ A, Regular R O E) ∧ (A.Nonempty → Single R O A)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent
