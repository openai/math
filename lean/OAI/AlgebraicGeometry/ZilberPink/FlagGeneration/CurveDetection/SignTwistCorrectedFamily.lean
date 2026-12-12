module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistLatticeCorrection
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.TwistedFamily
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistInfinity
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistDoublePole
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistLiftedDerivations
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistScaling
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BlockShift
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LoopLifts
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.BaseChange

/-!
# The corrected family on the punctured line
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace SignTwist

open Transport Polynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {P : Plain E ι}

namespace TwistGeometry
variable {D : MobiusBoundary P} {B : BoundaryPair E (FaceIx ι)} (m : TwistGeometry D B)

open LineCohomology Geometry

open LogLattice Coefficients

variable {n : Type} [DecidableEq n] [Fintype n]

variable (M : m.geo.Choice) (S : CoefficientLattice D.out n)
  (X₀ : ArithmeticSystem 2 B.U (m.geo.Index n))
  (L : ArithmeticSystem 2 m.geo.U (n ⊕ m.geo.Index n))

private def line : Line m.geo n := ⟨(m.hoist S).V,(m.hoist S).K,X₀,L⟩

variable {S X₀ L}

private lemma good_line (g : S.V.Good) (h : Done D.out S.V D.full.poly S.K)
    (k : M.Good) (c : HasExtension M (m.line S X₀ L)) :
    (m.line S X₀ L).Good M := by
  have r := m.arm_regular h
  obtain ⟨v,l,p⟩ := r.log
  unfold HasExtension at c
  refine {
    coeff := m.correctedLattice_good g
    adapted := m.mod_adapted r.adapted
    fits := m.correctedLattice_match h
    deg := m.mod_deg r.num_deg
    pol := m.mod_pair r.q_deg
    simple := fun _ _ => m.mod_simple l p
    double := fun _ => m.mod_double l p
    lift := m.mod_lift l
    static := fun _ _ => m.correctedLattice_static S
    speed := fun _ => m.correctedLattice_speed S
    integral := c.integral
    bettiIntegral := c.bettiIntegral
    block := c.tandem.shift
    detects := ?_
  }
  intro b
  have := k.simple b
  obtain ⟨s,hs⟩ := Classical.choice (inferInstance : Nonempty (M.Fiber b))
  exact c.noVerticalInvariants.detects M.openBase b ⟨s,hs⟩

private lemma high_line (w : S.V.w = 0) {h} (worth : S.ExtremeForm (h+1)) (p) :
    (m.line S X₀ L).High p h := by
  have wt : (m.line S X₀ L).V.w = -2 := by change S.V.w - 2 = _; omega
  obtain ⟨a,ne,d,t⟩ := worth.2 (m.σ.pt p)
  refine ⟨?_,(X : ℂ[X]) • a,?_,fun i => coeff_X_mul_zero _, ?_, ?_⟩
  · intro i
    have := worth.1 i
    rw [wt]
    change h ≤ S.V.grade i - 1 ∧ S.V.grade i - 1 ≤ _
    omega
  · intro e
    apply ne
    exact funext fun i => (mul_eq_zero.mp (show X*a i = 0 from congrFun e i)).resolve_left X_ne_zero
  · intro i
    change Deg (X * a i) ((m.d : ℤ)+(S.K.δ i - 3))
    exact (Deg.X.mul (d i)).mono (by unfold TwistGeometry.d; omega)
  · intro i
    rw [wt]
    change S.V.grade i - 1 < _ →
      (((m.hoist S).K.map _).S.val *ᵥ _) i = 0
    intro k
    rw [m.correctedLattice_S,mulVec_smul,Pi.smul_apply,t i (by omega),smul_zero]

lemma sturdy
    (big : 2 ≤ Fintype.card n)
    (g : S.V.Good) (w : S.V.w = 0)
    (d : Done D.out S.V D.full.poly S.K)
    (f : MovingPuncture.SignConditions m.geo.toStrip (some t) m.p (m.hoist S).V.toArithmeticSystem)
    {h} (worth : S.ExtremeForm (h+1)) :
    TwistConditions m.wing (m.hoist S) h where
  big := big
  wt := by rw [m.correctedLattice_w,w]; rfl
  coeff := m.correctedLattice_good g
  signConditions := f
  line M X L _k _c := ⟨m.good_line M g d _k _c, m.high_line w worth⟩
