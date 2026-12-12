module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineBoundary
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Mobius

/-!
# Logarithmic correction for the local parameter
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Filter _root_.Topology Tangent

namespace MobiusBoundary

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {P : Plain E ι} (D : MobiusBoundary P)

def offset (w : ℂ) := Complex.log D.b / (2 * Real.pi * Complex.I) + Puiseux.tip 2 w

lemma offset_zero : AnalyticAt ℂ D.offset 0 :=
  analyticAt_const.add (Puiseux.tip_analytic _)

lemma q_offset (w) (hw : 1 + w ≠ 0) : Puiseux.q (D.offset w) = D.b / (1+w) := by
  have ne : (D.b : ℂ) ≠ 0 := by exact_mod_cast D.ne
  rw [offset,Puiseux.q_add,Puiseux.q_tip,Puiseux.q,mul_div_cancel₀ _ Complex.two_pi_I_ne_zero,
    Complex.exp_log ne,div_eq_mul_inv]
  · norm_num
  · norm_num; exact hw

lemma normal (s : D.out.total.H.Pt) (z) (hz : Puiseux.q z = s D.out.z) :
    Puiseux.q (z + D.offset (s D.out.z)) = D.letIn.pt s D.t := by
  rw [Puiseux.q_add,D.q_offset _ (D.denout_pt s),hz,D.t_pt,D.z_pt]
  ring
