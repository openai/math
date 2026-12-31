module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import OAI.MathematicalPhysics.NewtonianGravity.VolumeDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Range

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

/-- Index into the family of section parametrizations. The hatch
sections are the distinguished ones at input and output. -/
inductive Checkpoint
  | hatch (out : Bool)
  | station (pulse word : ℕ)

end OAI.MathematicalPhysics.NewtonianGravity.Three

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Dim

open Filter MeasureTheory Set
open scoped Topology

-- Volumes on products with several Euclidean spaces can exceed the default synthesis size.
set_option synthInstance.maxSize 512

variable (D : Dim)

/-- Go from virtual pairs to standard. -/
def std (S : D.Base → ℝ) (x : D.Box) : D.Box :=
  (x.1, Real.sqrt (S x.1) • x.2)

/-- Symplectic form in virtual variables when action unit is `S`. -/
def vform (lam : ℝ) (S : D.Base → ℝ) : D.Box → Symp.Bil D.Box :=
  Symp.pull2 (fun _ => D.boxForm lam) (D.std S)

/-- Symplectic volume in base variables. For `some j`, conditioned at angular
momentum j (on regular part). -/
def baseFlux (lam : ℝ) (j : Option (Biv D.d)) : Measure D.Base :=
  ENNReal.ofReal (lam⁻¹ ^ (D.d * D.p)) •
    j.elim volume (fiberVol (D.J lam))

/-- Symplectic section volume, optionally conditioned, in virtual coordinates. -/
def flux (lam : ℝ) (S : D.Base → ℝ) (j : Option (Biv D.d)) : Measure D.Box :=
  ((D.baseFlux lam j).withDensity (fun b => ENNReal.ofReal (S b ^ D.d))).prod volume

/-- The processor charts and action unit (for any one index and choice of settings). -/
structure Charts where
  S : D.Weights → ℝ → D.Base → ℝ
  stop : Checkpoint → D.Weights → ℝ → D.Box → D.State

variable {D}

abbrev Charts.emb (ch : D.Charts) (out : Bool) := ch.stop (.hatch out)

/-- The local assertion that a section parametrization is good, for
given mass and energy parameters. -/
structure ChartAt (lam : ℝ) (m : Mass D.Body) (e : ℝ)
    (S : D.Base → ℝ) (f : D.Box → D.State) (x : D.Box) : Prop where
  pos : 0 < S x.1
  analytic_S : AnalyticAt ℝ S x.1
  analytic : AnalyticAt ℝ f x
  ordinary : f x ∈ OAI.MathematicalPhysics.NewtonianGravity.ordinary
  centered : ∀ᶠ z in 𝓝 x, m.com (f z) = 0
  energy : ∀ᶠ z in 𝓝 x, m.H (f z) = e
  angular : ∀ᶠ z in 𝓝 x, m.J (f z) = D.J lam z.1
  preserves : Symp.Preserves (D.vform lam S x) (Symp.ofPairing m.pairing) (fderiv ℝ f x)

/-- Requirements over a patch. -/
structure Charts.SpecOn (ch : D.Charts) (mass : D.Weights → Mass D.Body)
    (lam : ℝ) (s : Set ((D.Weights × ℝ) × D.Box)) : Prop where
  chartAt (c) {w e x} : ((w, e), x) ∈ s →
    ChartAt lam (mass w) e (ch.S w e) (ch.stop c w e) x
  inj (c) {w e x y} : ((w, e), x) ∈ s → ((w, e), y) ∈ s →
    ch.stop c w e x = ch.stop c w e y → y = x ∨ y = D.deckBox x
  equivariant (g : D.Symmetry) (hg : g.Diag) (c) {w e x} (hx : ((w, e), x) ∈ s)
      (hy : ((w, g.energy * e), g.vbox x) ∈ s) :
    ch.stop c w (g.energy * e) (g.vbox x) = g.state (ch.stop c w e x) ∧
    ch.S w (g.energy * e) (g.base x.1) = g.action * ch.S w e x.1

/-- Requirements on a local section map in virtual coordinates, at fixed energy. -/
structure IsSectionAt (lam : ℝ) (S : D.Base → ℝ)
    (F : D.Box → D.Box) (x : D.Box) : Prop where
  diff : ContDiffAt ℝ 1 F x
  pos_in : 0 < S x.1
  pos_out : 0 < S (F x).1
  diff_in : ContDiffAt ℝ 1 S x.1
  diff_out : ContDiffAt ℝ 1 S (F x).1
  angular : ∀ᶠ z in 𝓝 x, D.J lam (F z).1 = D.J lam z.1
  preserves : Symp.Preserves (D.vform lam S x) (D.vform lam S (F x)) (fderiv ℝ F x)

end OAI.MathematicalPhysics.NewtonianGravity.Three.Dim

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter MeasureTheory Set
open scoped Topology
open Dim

/-- Interface theorem for encounter geometry. -/
structure Geometry : Prop where
  compose : Pass.Composable

  isSymp {D : Dim} {lam : ℝ} {S : D.Base → ℝ} {x : D.Box}
    (hlam : lam ≠ 0) (hs : 0 < S x.1) (hd : DifferentiableAt ℝ S x.1) :
    Symp.IsSymp (D.vform lam S x)

  chart {D : Dim} {lam : ℝ} {m : Mass D.Body} {e S} {f : D.Box → D.State} {x}
    (hlam : lam ≠ 0) (hm : m.Pos) (h : ChartAt lam m e S f x) :
    Function.Injective (fderiv ℝ f x) ∧
      (m.vf D.d).vec (f x) ∉ range (fderiv ℝ f x)

  dim (D : Dim) :
    Module.finrank ℝ D.Box = 2 * D.d * (D.N - 1) - 2

  /-- Two parametrizations by states that are joined pointwise by passages
  have the same pullback two-form. No regularity in passage time required. -/
  pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Dim} {m : Mass D.Body} {e : ℝ} {f g : E → D.State} {x : E}
    (hm : m.Pos) (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (he : ∀ᶠ z in 𝓝 x, m.H (f z) = e)
    (hp : ∀ᶠ z in 𝓝 x, ∃ t, m.Pass t (f z) (g z)) :
    Symp.pull (Symp.ofPairing m.pairing) (fderiv ℝ g x) =
      Symp.pull (Symp.ofPairing m.pairing) (fderiv ℝ f x)

  isSectionAt {D : Dim} {m : Mass D.Body} {e lam} {S : D.Base → ℝ}
    {f g : D.Box → D.State} {F : D.Box → D.Box} {x} {i a fwd}
    (hin : ChartAt lam m e S f x) (hout : ChartAt lam m e S g (F x))
    (hd : ContDiffAt ℝ 1 F x)
    (hp : ∀ᶠ z in 𝓝 x, D.Pass i m lam a fwd (f z) (g (F z))) :
    IsSectionAt lam S F x

  carries_flux {D : Dim} {lam : ℝ} {S : D.Base → ℝ} {F} {s : Set D.Box}
    (hlam : 0 < lam) (hs : MeasurableSet s) (hi : InjOn F s)
    (h : ∀ x ∈ s, IsSectionAt lam S F x) (j) :
    Carries (D.flux lam S j) (D.flux lam S j) F s

end OAI.MathematicalPhysics.NewtonianGravity.Three

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Dim Filter

variable {D : Dim}

/-- Physical-use hypotheses on the settings. The angular word is unconstrained here;
it affects which longitude is accessible (see terminal specification). -/
structure Setting.Ready (s : Setting D) (S : Setup D) (k : Knobs) (microcode n : ℕ) : Prop
    extends s.Good S k n where
  microcode_eq : s.head.microcode = microcode

def Dim.Charts.act (ch : D.Charts) (x : D.ActPt) : ℝ :=
  ch.S x.1.1 x.1.2 x.2

variable (S : Setup D) (k : Knobs) (j : ℝ)

/-- Chart width around the installation triple weights and spin. -/
def Knobs.chartWidth (k : Knobs) (n : ℕ) :=
  scaleL n ^ ((-6.5 : ℝ) * k.A)

/-- The charts and common action unit. Uniform in settings; K runs over
fixed compact environments (no geometry conditions on the exterior sites). -/
structure ChartsSpec (microcode : ℕ) (ch : ℕ → Setting D → D.Charts) : Prop where
  specOn (K) (hK : Bounded S.idx K) (B : ℝ) :
    ∀ᶠ n in atTop, ∀ s : Setting D, s.Ready S k microcode n →
      (ch n s).SpecOn (fun w => w.mass S.idx) (scaleL n)⁻¹
        {x | S.Near j K n (k.chartWidth n) x.1.1 x.1.2 x.2.1 ∧ ‖x.2.2‖ ≤ B}
  bounds (K) (hK : Bounded S.idx K) (B : ℝ) :
    ∀ᶠ n in atTop, ∀ s : Setting D, s.Ready S k microcode n → ∀ c w e (x : D.Box),
      S.Near j K n (k.chartWidth n) w e x.1 → ‖x.2‖ ≤ B →
        dist (D.slowActual S.idx (w.mass S.idx) (scaleL n)⁻¹ ((ch n s).stop c w e x))
          (D.slowData x.1) ≤ scaleL n ^ (-1 + 1000 * k.A) ∧
        ABound (scaleL n ^ (-8 * k.A))
          (fun y : (D.Weights × ℝ) × D.Box => (ch n s).stop c y.1.1 y.1.2 y.2)
          ((w, e), x) (scaleL n ^ (3 : ℝ))
  act (K) (hK : Bounded S.idx K) :
    ∀ᶠ n in atTop, ∀ s : Setting D, s.Ready S k microcode n → ∀ w e b,
      S.Near j K n (k.chartWidth n) w e b →
      ABound (scaleL n ^ (-8 * k.A)) (ch n s).act ((w, e), b) (scaleL n ^ (5 * k.A)) ∧
      ABound (scaleL n ^ (-8 * k.A)) (fun x => ((ch n s).act x)⁻¹)
        ((w, e), b) (scaleL n ^ (5 * k.A))
  predict (K) (hK : Bounded S.idx K) :
    NC.Predict (k.lo 22000) (k.hi 22000) 100
      (fun n (s : Setting D) (x : D.ActPt) y =>
        s.Ready S k microcode n ∧
        S.Near j K n (k.chartWidth n) x.1.1 x.1.2 x.2 ∧
        y = ((ch n s).act x, fderiv ℝ (ch n s).act x))

end OAI.MathematicalPhysics.NewtonianGravity.Three
