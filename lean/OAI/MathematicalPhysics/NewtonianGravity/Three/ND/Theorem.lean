module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Runtime
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Data
public import OAI.MathematicalPhysics.NewtonianGravity.Three.ProcessorSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Trip

/-!
# Digital realization: specifications

## Ideal gate requirements (§CH to §CJ)

Local estimates and identities consumed in realizing the permutation specification.
These use normalized base centers, and the large scale H in the virtual coordinates.
-/

open scoped OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.ND

open Filter CJ

variable {ι : Type} {D : Dim}

/-- Ideal gate requirements at one normalized base point. -/
structure Laws (s : NBScale D) (S : D.NB → ℝ) (m : Model D.d D.NB)
    (H : ℝ) (count : ℕ) (p : D.NB) : Prop where
  analytic : AnalyticAt ℝ S p
  C_zero : m.C 0 p = p
  C_add {t u} : |t| ≤ H → |u| ≤ H → |t + u| ≤ H →
    m.C t (m.C u p) = m.C (t + u) p
  C_ode {t} : |t| ≤ H →
    HasDerivAt (fun r => m.C r p) (Symp.Sharp.ham s.tensor S (m.C t p)) t
  sensor {i} : i < count → ∀ v : ℝ,
    ∃ (p' : D.NB) (r : ℝ), ∀ z : D.Z, ‖z‖ ≤ H → z (.inr 0) = v →
      m.M i true (p, z) = (p', r • (z + Pi.single (.inl 0) (m.obs i p * v)))
  sensor_inverse {i} : i < count → ∀ z : D.Z, ‖z‖ ≤ H →
    m.M i false (m.M i true (p, z)) = (p, z)

structure Twin (m : Model D.d D.NB) (H : ℝ) (count : ℕ) (p q : D.NB) : Prop where
  C (g : D.Symmetry) : g.Diag → q = g.nb p →
    ∀ t, |t| ≤ H → m.C t q = g.nb (m.C t p)
  obs (g : D.Symmetry) : g.Diag → q = g.nb p →
    ∀ i < count, m.obs i q = m.obs i p
  virtual (g : D.Symmetry) : g.Diag → q = g.nb p →
    ∀ i < count, ∀ z, ‖z‖ ≤ H →
      (m.M i true (q, z)).2 = (m.M i true (p, z)).2

structure Nominal (l : Filter ι) (s : ι → NBScale D) (S : ι → D.NB → ℝ)
    (m : ι → Model D.d D.NB) (H : ι → ℝ) (count : ℕ) : Prop where
  laws : ∀ᶠ x in (ADom.local l D.nbDom).filter,
    Laws (s x.1) (S x.1) (m x.1) (H x.1) count x.2
  twin : ∀ᶠ x in (ADom.local l (D.nbDom ×ˢ D.nbDom)).filter,
    Twin (m x.1) (H x.1) count x.2.1 x.2.2
  obs : ∀ i < count, ∀ p ∈ D.nbDom,
    AEst l (fun _ => p) 1 (fun a => (m a).obs i) (fun a => (H a)⁻¹)
  C : ∀ p ∈ D.nbDom, ∀ t : ℝ,
    AEst l (fun _ => (t, p)) 1 (fun a y => (m a).C (H a * y.1) y.2 - y.2)
      (fun a => (H a ^ 11)⁻¹)
  sensor : ∀ i < count, ∀ p ∈ D.nbDom, ∀ z : D.Z,
    AEst l (fun _ => (p, z)) 1
      (fun a y => (m a).M i true (y.1, H a • y.2) - (y.1, H a • y.2))
      (fun a => (H a ^ 11)⁻¹)

/-!
## Realization of the digital specification (§CJ)

Specification of the ND (normalized → digital) step, used to assemble the
processor. `Ride` complements `Nominal` with approximation and physical
travel conditions for the actual gates of a schedule. `DigitalTheorem`
says that when these conditions hold, with a schedule implementing the
target circuit and the other hypotheses here, we have realized `Digital.Executes`
in physical coordinates.
-/

/-- Maps executed at a sequence of stages, with physical state maps at
the boundaries. -/
structure Train (D : Dim) where
  act : ℕ → D.NPhase → D.NPhase
  port : ℕ → D.NPhase → D.State
  cost : ℝ
  mark : ℕ → Checkpoint

def scaled (k : Knobs) (n : ℕ) (x : D.NPhase) : D.NPhase :=
  (x.1, (scaleL n ^ k.sch) • x.2)

abbrev centers (D : Dim) : Set D.NPhase := D.nbDom ×ˢ Set.univ

abbrev stages {α : Type} (l : Filter ι) (w : ι → List α) :=
  widen l (fun i => Fin (w i).length)

structure Train.Route (k : Knobs) (n : ℕ) (σ : NBScale D) (U : D.NB → ℝ)
    (ch : D.Charts) (len : ℕ) (T : Train D) : Prop where
  unit w e : ch.S w e = U ∘ σ.pack (k.qPhys n, w, e)
  point (a) (ha : a ≤ len) (w e) (x : D.Box) :
    T.port a (σ.pack (k.qPhys n, w, e) x.1, x.2) = ch.stop (T.mark a) w e x
  cost : (len : ℝ) * T.cost ≤ scaleL n ^ (1000 * k.A)
  nonneg : 0 ≤ T.cost
  start : T.mark 0 = .hatch false
  stop : T.mark len = .hatch true

variable (l : Filter ι) (k : Knobs) (n : ι → ℕ)
  (σ : ι → NBScale D) (U : ι → D.NB → ℝ) (m : ι → Model D.d D.NB)
  (ch : ι → D.Charts) (w : ι → List (VGate D.d))

structure Train.Good (T : ι → Train D) : Prop where
  route : ∀ᶠ i in l, Train.Route k (n i) (σ i) (U i) (ch i) (w i).length (T i)
  accurate : ∀ x ∈ centers D, AEst (stages l w) (fun _ => x) 1
    (fun z => ((T z.1).act z.2 - (m z.1).eval ((w z.1).get z.2)) ∘ scaled k (n z.1))
    (fun z => scaleL (n z.1) ^ (-k.gate - 1))
  physical : ∀ᶠ z in (ADom.local (stages l w) (centers D ×ˢ centers D)).filter,
    let i := z.1.1
    let a : ℕ := z.1.2
    let x := scaled k (n i) z.2.1
    let y := scaled k (n i) z.2.2
    Mech.Trip ((σ i).bench (k.qPhys (n i))) true (T i).cost
      ((T i).port a) ((T i).port (a + 1))
      (x, y) ((T i).act a x, (T i).act a y)

/-- Actual-gate requirements for the schedule `w`. -/
def Ride : Prop := ∃ T, Train.Good l k n σ U m ch w T

end OAI.MathematicalPhysics.NewtonianGravity.Three.ND

/-! ### The digital realization theorem -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.ND

open Filter CJ

variable {D : Dim}

def packedBus (S : Setup D) (k : Knobs) (j : ℝ) (count n : ℕ)
    (s : Setting D) (m : Model D.d D.NB) (ws : D.Weights) (e : ℝ) (b : D.Base) : ℕ :=
  (board S.sidePow k n count).bus m (S.pack j k n s ws e b)

/-- Realization principle, in a filter family with growing size index.
Requires the chart specification, circuit implementation specification,
and actual and nominal gate properties, including observable variation.
The settings can vary arbitrarily subject to readiness. -/
def DigitalFor (D : Dim) (k : Knobs) : Prop :=
  ∀ (S : Setup D) (j : ℝ) (microcode : ℕ)
    (virtual : Virtual D) (ch : ℕ → Setting D → D.Charts) (bus : BusFn D),
  0 < j → ChartsSpec S k j microcode ch →
  ∀ {ι : Type} (l : Filter ι) (n : ι → ℕ) (s : ι → Setting D),
  Tendsto n l atTop → (∀ᶠ i in l, (s i).Ready S k microcode (n i)) →
  ∀ (U : ι → D.NB → ℝ) (m : ι → Model D.d D.NB)
    (count : ℕ) (w : ι → List (VGate D.d)) (z : ι → ℕ → ℕ),
  let σ i := S.nb j k (n i) (s i)
  Nominal l σ U m (fun i => scaleL (n i) ^ k.sch) count →
  (∀ a < count, ObsSlope l σ (k.qPhys ∘ n) (fun i => (m i).obs a)) →
  Ride l k n σ U m (fun i => ch (n i) (s i)) w →
  (∀ᶠ i in l, Cuts D.NB (board S.sidePow k (n i) count) (bounds k (n i))
    (virtual (n i) (s i)) (w i) (z i)) →
  (∀ᶠ i in l, ∀ ws, bus ws (n i) (s i) = packedBus S k j count (n i) (s i) (m i) ws) →
  ∃ (proc : D.Weights → D.Env → ℝ → ι → Processor D) (cp : ι → ℕ → Checkpoint),
    ∀ K, D.Bounded S.idx K → ∀ C, 1 ≤ C →
      ∀ᶠ i in l, ∀ ws, Digital.Executes
        (S.goal k j virtual ch bus K C ws (n i) (s i)) (proc ws K C i) (cp i)

/-- Digital realization. -/
def DigitalTheorem : Prop := ∀ D, ∀ᶠ k in hierarchy, DigitalFor D k

end OAI.MathematicalPhysics.NewtonianGravity.Three.ND
