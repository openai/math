module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CuspBound
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.IntegralFlags
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RJordan
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# Rational weight frame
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

open OAI.NumberTheory.Transcendence.MumfordTate.Spec
local notation "gc" => GeneralLinearGroup.map (algebraMap ℚ ℂ)

private lemma rational (M : Groups.MHS n) :
    ∃ (h : n → ℤ) (R : GL n ℚ),
      FlagInterpolation.Shows (fun p => M.W (-p)) (-h) (gc R).val := by
  obtain ⟨g,w,h⟩ := SchwarzBounds.LatticeSplittings.adapt M
  let R := (GeneralLinearGroup.map (algebraMap ℤ ℚ) g)⁻¹
  refine ⟨w,R,(gc R).isUnit,?_⟩
  have hs : FlagInterpolation.std (R := ℂ) (-w) =
      FlagInterpolation.push ((gc R)⁻¹).val (fun p => M.W (-p)) := by
    have e : (gc R)⁻¹ = GeneralLinearGroup.map (algebraMap ℤ ℂ) g := by
      dsimp only [R]; rw [map_inv, inv_inv]; ext; simp [GeneralLinearGroup.map]
    rw [e]
    ext p x
    refine Iff.trans ?_ (h (-p) x).symm
    simp only [FlagInterpolation.mem_std, Pi.neg_apply]
    exact forall_congr' fun i => imp_congr (by omega) Iff.rfl
  rw [hs, ← FlagInterpolation.push_mul, Units.mul_inv, FlagInterpolation.push_one]

variable [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B n}

structure WeightBasis (c : BoundaryVariation b V) (h : n → ℤ) (R : GL n ℚ) : Prop where
  sum : ∑ i, (V.w - h i) = 0
  frame (y : B.D.Mark) (j : ℤ) :
    (c.fiber y).W j = FlagInterpolation.push (gc R).val (FlagInterpolation.std (-h)) (-j)
  col (i) : (gc R).val.col i ∈ mw c.nc (h i - V.w)

lemma BoundaryVariation.lot (c : BoundaryVariation b V) : ∃ h R, WeightBasis c h R := by
  obtain ⟨h,R,s⟩ := rational (c.fiber B.D.zero)
  refine ⟨h,R,?_,?_,?_⟩
  · have nil : IsNilpotent c.nc := c.nil.map (algebraMap ℚ ℂ).mapMatrix
    obtain ⟨J,_⟩ := exists_standard nil
    have j : FlagInterpolation.Shows (fun p => (c.fiber B.D.zero).W (-p)) (fun i => -(V.w + J.w i)) J.P := by
      refine ⟨J.unit,?_⟩
      ext p x
      refine (mem_push_iff J.unit).trans ?_
      rw [FlagInterpolation.mem_std, c.W]
      refine Iff.trans ?_ J.compat.symm
      exact forall_congr' fun i => imp_congr (by omega) Iff.rfl
    have e := s.ht.symm.trans j.ht
    simp [Finset.sum_add_distrib, J.sum] at e
    simp [Finset.sum_sub_distrib, e]
  · intro y j
    rw [s.eq]; simp only [neg_neg, c.W]
  · intro i
    have e := s.column i
    rwa [Pi.neg_apply, neg_neg, c.W] at e

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
