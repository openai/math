module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FrameIdentities
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CuspBound
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ChainRule
import all OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicCurvatureProof
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TensorFlatnessProofs

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Flatness of the boundary connection
-/

open Matrix KaehlerDifferential
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport HodgeMetric Filter _root_.Topology
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n] {V : PeriodVariation B n}

def value (x : B.D.Mark) (g : Sq n B.D.A) : Sq n ℂ :=
  g.map (B.D.eval x)

def sheet (g : Sq n B.A) : Sq n B.D.A :=
  g.map B.base.ψ

def diff (i : ι) (g : Sq n B.D.A) : Sq n B.D.A :=
  g.map (B.face.partialD i)

def form (V : PeriodVariation B n) (i : ι) : Sq n B.D.A := sheet (V.ω (some i))

section

variable [Tangent.Current] {b : NearbyMark B}

open OAI.NumberTheory.Transcendence.IteratedPeriods

theorem flat (c : BoundaryVariation b V) (i j) :
    diff i (form V j) + form V i * form V j = diff j (form V i) + form V j * form V i := by
  classical
  let ω : Sq n Ω[B.D.A⁄ℚ] := of fun r s =>
    ∑ k, form V k r s • D ℚ B.D.A (B.face.X k)
  have fit : c.panel.Fits ω := by
    intro g r s
    have eq : ω.map g.hit = V.boundaryEval g := by
      ext
      simp only [ω,map_apply,of_apply,map_sum,map_smulₛₗ,PeriodVariation.boundaryEval,Matrix.sum_apply,
        Matrix.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    rw [eq]
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (c.fits g) r) s
  have coeff (k) : ω.map (evaluateOnBaseDerivation (B.face.partialD k)) = form V k := by
    ext
    simp only [ω,map_apply,of_apply]
    simp [evaluateOnBaseDerivation_D, B.face.partialD_X]
  let := OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TensorFlatnessLaws.holds
  have flat := connectionMatrices_commute (TensorFlatnessLaws.flat (X := c.panel) c.cont fit) (δ := B.face.partialD i)
    (η := B.face.partialD j) (B.face.partialD_comm i j)
  rw [coeff, coeff] at flat
  exact flat
