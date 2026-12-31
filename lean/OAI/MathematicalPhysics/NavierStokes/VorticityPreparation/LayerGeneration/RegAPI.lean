module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Transcript
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Ribbon


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration

open Set Phys VortexLayer
open scoped FastVector

/-- Project to deep-phase data at the endpoint parameter u=0. -/
def Phys.Rival.deep (f : Rival) : Deep := ⟨f.m 0, f.π, f.plot.ℓ 0⟩

namespace Reg

/-- At the checkpoint, after smoothing. -/
def Paid (d : Rigging) (g : Plot) : Prop :=
  ∀ u : ℝ, |u| ≤ 0.80 →
    ∀ x : R3, 0.80 ≤ d.n.U.hot x →
      let y := d.U.F d.b x
      let m := max ‖g.gs u d.b x‖ ‖dParam g.gs u d.b x‖
      m ≤ d.p.tierBudget 172000 ∧
        (d.tfire d.b y ≤ 0.98 → d.wfire d.b y ≤ 0.98 → m ≤ d.p.D ^ (0.15 : ℝ))

/-- Main read region on late-chart labels. -/
def warm (d : Rigging) : Set R3 := {x | 0.80 ≤ d.n.T.hot x}

/-- State comparison. -/
def Close (d : Rigging) (g h : Plot) (t Δ : ℝ) : Prop :=
  ∀ x ∈ warm d, ‖g.gs 0 t x - h.gs 0 t x‖ ≤ Δ ^ 2 ∧
    ‖dParam g.gs 0 t x - dParam h.gs 0 t x‖ ≤ Δ

abbrev order (k : ℕ) := 3 * (k+100)

/-- Slice jet bounds in graph labels. -/
structure Bounds (d : Rigging) (k : ℕ) (g : Plot) (u t : ℝ) : Prop where
  base : DJetOn (order k) (d.slowT.d t) (g.gs u t) (warm d) (d.p.tierBudget 178000)
  tan : DJetOn (order k) (d.slowT.d t) (dParam g.gs u t) (warm d) (d.p.tierBudget 178000)

/-- Near a room (transversely). -/
def near (d : Rigging) (x : R3) (r : ℝ) : Prop :=
  ∃ y ∈ d.plan.B, dist (hor x) (hor y) ≤ r

/-- Spectrum estimates in graph labels at the end. -/
structure Bands (d : Rigging) (k : ℕ) (g : Plot) (u : ℝ)
    {Λ : Carriers} {quiet : Bool} (fees : Fees d.p Λ quiet) :
    Prop extends Bounds d k g u d.f where
  wave : ∀ x ∈ warm d, (quiet = true → near d x 1000) →
    Ribbon fees.endpt (order k) (d.slowT.d d.f) (g.gs u d.f) x (d.p.tierBudget 178000)
  waveTan : ∀ x ∈ warm d, (quiet = true → near d x 1000) →
    Ribbon fees.endpt (order k) (d.slowT.d d.f) (dParam g.gs u d.f) x (d.p.tierBudget 178000)

abbrev cost (d : Rigging) := d.p.tierBudget 179990

/-- Moving integration arena for nonlocal comparisons. -/
structure Map (d : Rigging) (R : ℝ) (σ : R3 → R3) : Prop where
  smooth : ContDiff ℝ 1 σ
  bij : BijOn σ (perBox d.L) (perBox d.L)
  shift (x) : ‖σ x - x‖ ≤ cost d / R
  det (x) : |(fderiv ℝ σ x).det| ≤ cost d

/-- Matched changes of variables (for comparing nonlocal integrals). -/
structure CloseMap (d : Rigging) (R Δ : ℝ) (σ τ : R3 → R3) : Prop where
  left : Map d R σ
  right : Map d R τ
  pos (x) : ‖σ x - τ x‖ ≤ cost d * Δ ^ 2 / R
  det (x) : |(fderiv ℝ σ x).det - (fderiv ℝ τ x).det| ≤ cost d * Δ ^ 2

/-- Similarity of two potentials in moving coordinates. -/
structure Move (d : Rigging) (R ε : ℝ) (σ τ : R3 → R3) (m n : R3 → R3) : Prop where
  size (x) : max ‖m x‖ ‖n x‖ ≤ cost d / R ^ 2
  value (x) : ‖m (σ x) - n (τ x)‖ ≤ ε / R ^ (1.7 : ℝ)

/-- Data to compare non-local terms at one time. -/
def Match (d : Rigging) (v : Tape) (e : Rival) (t Δ : ℝ) : Prop :=
  ∃ σ τ, CloseMap d (d.R t) Δ σ τ ∧
    Move d (d.R t) (Δ ^ 2) σ τ (v.m 0 t) (e.m 0 t) ∧
      ∃ π : R3 → R3, SpatiallyPeriodic 3 d.L π ∧ curl π = dParam v.w 0 t ∧
        Move d (d.R t) Δ σ τ π (e.π t)

/-- The reusable rules. -/
structure Rules (d : Rigging) (k : ℕ) : Prop where
  /-- Reset tangent gauge at checkpoint from paid state bounds. -/
  reset {v : Tape} {s a} : v.Early d s k a → Paid d v.slowU → v.Reset d k

  /-- Deep-phase Euler jets from jet bounds in labels. -/
  crude {e : Rival} {q s t} :
    e.Good q d s k → t ∈ d.plan.deep → Bounds d k e.plot 0 t →
    JetBoundOn (k + 3) 1 1 (e.m 0 t) univ d.p.loose ∧
      JetBoundOn (k + 3) 1 1 (e.π t) univ d.p.loose

  /-- Moving-coordinate match from state closeness (within deep phase). -/
  moves {v : Tape} {e : Rival} {q s s' t Δ} :
    v.Late d s k → e.Good q d s' k →
    t ∈ d.plan.deep →
    Bounds d k v.slowT 0 t → Bounds d k e.plot 0 t →
    Δ ∈ Icc d.p.τ (d.p.tierBudget 179000) →
    Close d v.slowT e.plot t Δ → Match d v e t Δ

  /-- Read out endpoint. Uses band estimates in labels and final state closeness. -/
  finish {v : Tape} {e : Rival} {q s s' Λ ε} :
    v.Late d s k → e.Good q d s' k →
    (∀ quiet, ∃ fees : Fees d.p Λ quiet,
      (∀ u : ℝ, |u| ≤ 0.7 → Bands d k v.slowT u fees) ∧
      Bands d k e.plot 0 fees) →
    ε ∈ Icc (d.p.Rs ^ (-1e-16 : ℝ)) d.p.mixed⁻¹ →
    Close d v.slowT e.plot d.f (ε ^ 8) →
    ∃ l : Ledger, l.Good d.p d.plan Λ k ε v.viscous e.deep

class Theory : Prop where
  rules (k : ℕ) :
    ∀ᶠ p in funded, ∀ d : Rigging, d.p = p → d.OK → Rules d k

end Reg
end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
