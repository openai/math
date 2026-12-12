module

import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import all OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimitProof
import all OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLengthEstimates
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Vertical
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.UntwistVariation
import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodMapLimits
import OAI.NumberTheory.Transcendence.IteratedPeriods.NilpotentOrbitLimits
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc

/-!
# The limit mixed Hodge structure

This is where we reuse OAI.NumberTheory.Transcendence.IteratedPeriods nilpotent-orbit theory; identify our flag with `brink` by uniqueness of limits.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

namespace UntwistedFrame

open Filter _root_.Topology OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.IteratedPeriods OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

variable {b : NearbyMark B} {V : PeriodVariation B n} (s : UntwistedFrame b V)

@[expose] def limitFlag (y : B.D.Mark) :=
  FlagInterpolation.push (s.F y 0).val (V.Fd (B.base.pt (B.D.loc y)))

lemma nil_nc : IsNilpotent s.nc :=
  s.map ▸ s.nil.map (algebraMap ℚ ℂ).mapMatrix


local notation "high" => comap Complex.im atTop

private lemma ap (hv : V.Good) (y) :
    HasUntwistedLimit s.nc (V.F ∘ b.seat y) (s.limitFlag y) := by
  obtain ⟨g,e,h,ug⟩ := hv.cover (B.base.pt (B.D.loc y))
  have p : ‖(0:ℂ)‖ < 2*b.rad y := by rw [norm_zero]; have := b.pos y; positivity
  have q : Tendsto Puiseux.q high (𝓝 0) := by
    rw [Puiseux.q_eq, show Function.Periodic.qParam 1 = qCover 1 by funext; simp [qCover]]
    exact tendsto_qCover zero_lt_one
  let M w := (s.F y w).val * view B g y w
  have ug0 : IsUnit (view B g y 0) := by rwa [view_zero]
  obtain ⟨U,u⟩ : IsUnit (M 0) := (s.F y 0).isUnit.mul ug0
  have vf : ContinuousAt (fun w => (s.F y w).val) 0 := (s.hol _ _ p).continuousAt
  have vg : ContinuousAt (view B g y) 0 := (analytic_view b _ _ p.le).continuousAt
  refine ⟨fun z => M (Puiseux.q z) * U⁻¹.val,?_,?_⟩
  · rw [← U.mul_inv, u]
    exact (((vf.mul vg).tendsto).comp q).mul_const _
  open scoped Matrix.Norms.Operator in
    filter_upwards [q.eventually (vg.eventually (Units.isOpen.mem_nhds ug0)),
      q.eventually ((continuous_norm.tendsto _).eventually (gt_mem_nhds p))]
        with z uz hz
  have top : s.limitFlag y = FlagInterpolation.push U.val (FlagInterpolation.std e) := by
    rw [limitFlag,h _ ug,u,← FlagInterpolation.push_mul,← view_zero]
  change FlagInterpolation.push (wave s.nc (-z)) (V.F _) = FlagInterpolation.push _ (s.limitFlag y)
  change IsUnit (view B g y _) at uz
  rw [b.view_q _ _ _ hz.le] at uz
  rw [top,PeriodVariation.F,h _ uz,← b.view_q _ _ _ hz.le,← FlagInterpolation.push_mul,← FlagInterpolation.push_mul,
    ← FlagInterpolation.push_mul,mul_assoc (M _),Units.inv_mul,mul_one,← s.minus hz.le]

lemma boundary (hv : V.Good) (y) :
    Lowers s.nc (s.limitFlag y) ∧ ∃ M : Groups.MHS n,
      M.F = s.limitFlag y ∧ M.W = fun j => mw s.nc (j - V.w) := by
  obtain ⟨r,h⟩ := hv.vertical b y
  obtain ⟨C,c⟩ := exists_uniformPeriodBound V.vine.pair V.w h.quasiUnipotent
  have e : s.nc = logarithm (tc b V) := by
    simpa using eq_smul_logarithm zero_lt_one s.nil_nc (T := tc b V) (by rw [pow_one]; exact s.expN)
  have a := s.ap hv y
  rw [e] at a
  rw [e,ConvergesByGauges.unique a h.hasUntwistedLimit]
  refine ⟨lowers_limitFlag h,?_⟩
  simpa [monodromyShift_zero] using (shiftedNilpotentOrbit c h 0).mhs RayControl.assemblyStep

end UntwistedFrame

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
