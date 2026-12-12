module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MobiusBoundary
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Evaluation

/-!
# Möbius boundary coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MobiusBoundary

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {P Q : Plain E ι} (D : MobiusBoundary P)

def letIn : Hom D.out.total.H D.full.total.H := D.shrinks.incl

lemma letIn_base : D.full.base.comp D.letIn = D.out.base := by
  refine P.ext_hom _ fun i => ?_
  rw [Hom.comp_ψ,RingHom.comp_apply,D.full.base_X,D.out.base_X]
  exact D.shrinks.incl_X _

lemma letIn_z : D.letIn.ψ D.full.z = D.out.z := D.shrinks.incl_X _

lemma base_pt (t) : D.full.base.pt (D.letIn.pt t) = D.out.base.pt t :=
  congrArg (fun g => g.pt t) D.letIn_base

lemma z_pt (t) : D.letIn.pt t D.full.z = t D.out.z :=
  congrArg t D.letIn_z

lemma t_pt (s : D.full.total.H.Pt) : s D.t = D.b * s D.full.z / (1 + s D.full.z) := by
  rw [t,an,map_mul,map_mul,cast_q,map_unit_inv,map_add,map_one]
  ring

lemma denom_pt (s : D.full.total.H.Pt) : 1 + s D.full.z ≠ 0 := by
  rw [← map_one s, ← map_add]
  exact (D.denom.map s.toRingHom).ne_zero

lemma zout_pt (t : D.out.total.H.Pt) : t D.out.z ≠ 0 :=
  (D.unit_z.map t.toRingHom).ne_zero

lemma denout_pt (t : D.out.total.H.Pt) : 1 + t D.out.z ≠ 0 := by
  rw [← D.z_pt]
  exact D.denom_pt _
