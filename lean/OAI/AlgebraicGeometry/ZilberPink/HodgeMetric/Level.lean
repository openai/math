module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SeedBoundary
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Fullness
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ConstantRank
import OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodBase.Bases

/-!
# Level at the boundary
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

open FlagInterpolation

private lemma test_open {g : Matrix n n B.A} {x : B.H.Pt} (h : IsUnit (g.map x)) :
    ∃ s : B.U.Mark, IsUnit (g.map (B.loc.pt (B.U.loc s))) := by
  by_contra! h'
  have e : B.edge.loc g.det = B.edge.loc 0 := by
    let := GeometricPeriods.Tin.of_prerequisites
    apply Hall.eval_ext (H := B.U)
    intro s
    rw [map_zero, map_zero]
    by_contra d
    apply h' s
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact ((B.loc.pt (B.U.loc s)).toRingHom.map_det g).symm.trans_ne d
  have g0 := B.edge.loc_injective e
  apply ((isUnit_iff_isUnit_det _).mp h).ne_zero
  exact (x.toRingHom.map_det g).symm.trans (by rw [g0,map_zero])

lemma PeriodVariation.Good.fd_level {V : PeriodVariation B n} (h : V.Good) (x) : Fits V.pairing.L (V.Fd x) := by
  obtain ⟨g,e,a,u⟩ := h.cover x
  obtain ⟨s,u'⟩ := test_open u
  have p := (h.anti s).1
  have v : Shows (V.F s) e ((V.P s).val * g.map (B.loc.pt (B.U.loc s))) :=
    ⟨(V.P s).isUnit.mul u', by rw [push_mul, ← a _ u', F]⟩
  have sc := v.fits_iff.mp (show Fits V.pairing.L (V.F s) from ⟨p.anti,p.top,p.bot⟩)
  rw [a _ u]
  exact sc.fits.push u

lemma BoundaryVariation.fiber_level [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B n}
    (c : BoundaryVariation b V) (h : V.Good) (y) : Fits V.pairing.L (c.fiber y).F := by
  rw [c.F]
  exact (h.fd_level _).push (c.P y).isUnit

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
