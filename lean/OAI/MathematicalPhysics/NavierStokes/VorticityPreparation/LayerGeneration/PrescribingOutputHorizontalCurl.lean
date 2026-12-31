module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Needle
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Shutter
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Basics
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.SpectralReadings


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration

open VortexLayer Set Metric
open scoped FastVector

/-- Point in Cartesian cell coordinates. -/
def Port.cart (d : Port) (X : R3) := d.h⁻¹ • d.cell X

/-- Active interior in port cell coordinates where estimates delivered. -/
def Port.inside (d : Port) :=
  VortexWinding.ctube (0.1 * d.period) (0.1 * d.period)

namespace Purify

lemma listOK {p : TierBudgets} {Λ : Carriers} (h : Palette p Λ) : ListOK p Λ.base where
  zero := h.zero_mem
  neg := h.neg_mem
  gap := h.gap_base
  size := h.freq _

/-- Canvas: all permitted data locations in Cartesian cells. -/
structure CanvasOK (p : TierBudgets) (d : Port) (K : Set R3) : Prop where
  box (x : R3) : x ∈ K → ∀ i, |d.h * x i| ≤ 0.02 * d.δ
  seat (x : R3) : x ∈ K → InRow p dataRow 0.01 x

/-- Size/regularity, reality symmetry, location (away from the far
right part for the nonzero frequencies). -/
structure RequestOK (p : TierBudgets) (d : Port) (K : Set R3) (Λ : Finset ℝ)
    (f : Target) : Prop where
  budget (k : ℝ) : k ∈ Λ → ∀ n, JetBoundOn n 2 (p.κ ^ (-0.981 : ℝ))
    (f k) univ (p.D ^ (0.99 : ℝ))
  conj (k : ℝ) : k ∈ Λ → ∀ x, f (-k) x = star (f k x)
  support (k : ℝ) : k ∈ Λ → ∀ x, f k x ≠ 0 →
    x ∈ K ∧ (k ≠ 0 → d.h * x 0 ≤ 1.1 * d.e)

/-- Requested horizontal curl. The zero carrier takes an x-derivative. -/
def signal (Λ : Finset ℝ) (f : Target) (x : R3) : ℝ :=
  ∑ k ∈ Λ, ((if k = 0 then partialDeriv 0 (f 0) x else f k x) * wave k x).re

/-! ## Programming the entrance

The gauge bound is *earned* at release. At the entrance one loads
site samples (normalized cube averages) instead. See `Design.Reads` for
the memory specification; here we choose the sites and the sample targets
to be used when making requests from fixed canvas `K` and palette `Λ`.
-/

/-- Room at the entrance for pilot design. -/
def pilots (p : TierBudgets) (d : Port) : Set R3 :=
  {x | (∃ b, InRow p (pilotRow b) 0.01 x) ∧
    (∀ i, |d.h * x i| ≤ 0.08 * d.δ) ∧ d.h * x 0 ≤ 1.6 * d.e}

/-- Enabled sites on the data bank, in physical coordinates. -/
def enabledData (p : TierBudgets) (d : Port) (K : Set R3) : Set R3 :=
  p.sites .data ∩
    {x | ∃ y ∈ K ∪ pilots p d, dist (d.h⁻¹ • x) y ≤ p.κ ^ (-0.9815 : ℝ)}

/-- Requested normalized cube average, from desired effective impulse
in Cartesian cell coordinates `u`. -/
def dataSample (p : TierBudgets) (d : Port) : (R3 → R3) →ₗ[ℝ] (R3 → R3) where
  toFun u x := ((d.h / p.h₀) ^ 2) • u (d.h⁻¹ • x)
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' t u := funext fun x => smul_comm _ t (u (d.h⁻¹ • x))

/-- Encode requested waveforms to effective impulse in Cartesian cells.
Use `dataSample p d (pre f)` for data-bank site samples. -/
abbrev Code := Target →ᵃ[ℝ] (R3 → R3)

def CanWrite (p : TierBudgets) (d : Port) (K : Set R3) (Λ : Finset ℝ) (pre : Code) : Prop :=
  ∀ f, RequestOK p d K Λ f → ∀ x, ‖dataSample p d (pre f) x‖ ≤ p.Rf

/-- Entrance memory specification in terms of the full memory read.
Matching with the pair used in purification (`z`, normalized to
cell-scale units) only asked near the data bank. No specification of
the spectator targets. -/
def Loaded (p : TierBudgets) (d : Port) (K : Set R3) (u : R3 → R3) (z : Pair) : Prop :=
  ∃ L D f m,
    p.tierBudget 49000 ≤ L ∧
    Design.Reads D p L f m ∧
    D.enabled .spectator ⊆ p.sites .spectator ∧
    D.enabled .data = enabledData p d K ∧
    D.sample .data f = dataSample p d u ∧
    ∀ x, d.h * ‖x‖ ≤ p.tierBudget 40000 →
      m (d.h • x) = (p.a * d.h ^ 2) • z.m x

/-! ## Guarantees at release

Test proxies are used to measure field and curl in the real domain,
even though the ideal request is stated just in terms of the horizontal
curl component. The accompanying spectral bounds are also real-domain.
-/

/-- Area mechanism receives this for the total pair, at a chord point and
for the variation separately. Local proxy is very accurate in value,
linked to request at lesser precision through first horizontal derivatives.
-/
structure PortTest (cost err tol : ℝ) (d : Port) (Λ : Finset ℝ) (f : Target)
    (m W : R3 → R3) (X : R3) (F : R3 → R3) : Prop where
  jet : JetBoundOn 2 1 1 F (closedBall X 1) cost
  jetcurl : JetBoundOn 2 1 1 (curl F) (closedBall X 1) cost
  near (x : R3) : x ∈ closedBall X 1 → ‖m x - F x‖ ≤ err
  nearcurl (x : R3) : x ∈ closedBall X 1 → ‖W x - curl F x‖ ≤ err
  third : |curl F X 2 - signal Λ f (d.cart X)| ≤ tol
  horiz (i : Fin 3) : i ≠ 2 →
    |partialDeriv i (curl F) X 2 - partialDeriv i (signal Λ f) (d.cart X)| ≤ tol

abbrev PortProxy (p : TierBudgets) (d : Port) (Λ : Finset ℝ) (f : Target)
    (m W : R3 → R3) (X : R3) (F : R3 → R3) :=
  PortTest (p.D ^ (0.7 : ℝ)) (p.E ^ (-7 : ℝ)) (p.D ^ (1.5 : ℝ)) d Λ f m W X F

def Hit (p : TierBudgets) (d : Port) (Λ : Finset ℝ) (f : Target) (m W : R3 → R3) : Prop :=
  ∀ X ∈ d.inside, ∃ F, PortProxy p d Λ f m W X F

/-- Spectral estimates throughout the inside region for the two fields.
Stronger silence estimate in the quiet part, using just the zero carrier. -/
def ReleaseGauge (p : TierBudgets) (d : Port) (Λ : Finset ℝ) (z : Pair) (budget : ℝ) : Prop :=
  ∀ X ∈ d.inside, ∀ w,
    (ReleasePrice p Λ w ∨ (2.5 * d.e ≤ d.h * X 0 ∧ ReleasePrice p {0} w)) →
    ∀ j, Bound w .xy X (z.get j) budget

/-- Estimates at release, with room for later interpolation. -/
structure RawPortrait (p : TierBudgets) (d : Port) (Λ : Finset ℝ) (f : Target) (z : Pair) : Prop where
  hits : ∀ X ∈ d.inside, ∃ F,
    PortTest (p.D ^ (0.8 : ℝ)) (p.E ^ (-12 : ℝ)) (p.D ^ (1.66 : ℝ)) d Λ f z.m z.W X F
  spectrum : ReleaseGauge p d Λ z (p.b ^ (-250 : ℝ))

/-- Estimates at release. -/
structure Portrait (p : TierBudgets) (d : Port) (Λ : Finset ℝ) (f : Target) (z : Pair) : Prop where
  hits : Hit p d Λ f z.m z.W
  spectrum : ReleaseGauge p d Λ z (p.T ^ (0.00001 : ℝ))

/-! ## Passing to increments by interpolation

Transfer promises on the active pair, pointwise in chord parameter, to
promises on both total value and total increment, using also control in
a complex neighborhood of the chord.
-/

def rim (d : Port) := VortexWinding.ctube (0.11 * d.period) (0.11 * d.period)

/-- Closing hypotheses: discrepancy with total fields is very small on
the port region; total fields need only pointwise holomorphy with a budget. -/
structure Ghost (p : TierBudgets) (d : Port) (z active : ℝ → Pair) : Prop where
  leak (vort : Bool) (x : R3) (hx : x ∈ rim d) (u : ℝ) (hu : |u| ≤ 0.86) :
    ‖(z u).get vort x - (active u).get vort x‖ ≤ (p.bond 155000)⁻¹
  holo (vort : Bool) (x : R3) (hx : x ∈ rim d) (u : ℝ) (hu : |u| ≤ 0.85) :
    let s := ball (u : ℂ) (p.D ^ (0.0001 : ℝ))
    ∃ h : ℂ → C3, DifferentiableOn ℂ h s ∧ (∀ v ∈ s, ‖h v‖ ≤ p.E ^ 10) ∧
      ∀ v : ℝ, |v| ≤ 0.86 → (v : ℂ) ∈ s → h v = ofRealVec ℂ ((z v).get vort x)

/-- Two-point shot (difference quotient, not derivative). -/
def snapshot (p : TierBudgets) (u : ℝ) (z : ℝ → Pair) : Pair where
  m x := step p fun i => (z (p.pair u i)).m x
  W x := step p fun i => (z (p.pair u i)).W x

/-- Verdict across chord parameters on total values & shots. -/
structure Verdict (p : TierBudgets) (d : Port) (Λ : Finset ℝ)
    (f g : Target) (z : ℝ → Pair) : Prop where
  base (u : ℝ) : |u| ≤ 0.86 → Portrait p d Λ (f + u • g) (z u)
  shot (u : ℝ) : |u| ≤ 0.85 → Portrait p d Λ g (snapshot p u z)

end Purify
end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
