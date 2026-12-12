module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Compact
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Condition
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Maxima

/-!
# Condition number at the checkpoint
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

open GeneralLinearGroup

namespace UniformPeriod

open FlagGeneration.GrowthBounds _root_.Topology Filter
open Groups (FI)

variable [Tangent.Current]
variable {n : ℕ → FI} {b : NearbyMark B} {V : ∀ m, PeriodVariation B (n m)}
variable {c : ∀ m, BoundaryVariation b (V m)} {G : VariationBase B}
variable (h : UniformPeriod G c)
include h

private abbrev Axis {n : Type} [DecidableEq n] [Fintype n] (V : PeriodVariation B n) (x : B.U.Mark) (D : GL n ℂ) :=
  D = V.P x ∨ Reads V.vine.pair (V.F x) D

private lemma axis_move (x y e) : BoundExists fun t =>
    ∀ m (D : GL (n m) ℂ), Axis (V m) x D →
      let M := ((V m).shift x y e).val
      WithinBound ⟨m,.two⟩ (M, D⁻¹.val * M.map (algebraMap ℚ ℂ) * D.val) t := by
  start_ticket
  intro m D ax M
  apply WithinBound.pair ((h.shift x y e).pay m)
  let A := map (algebraMap ℚ ℂ) ((V m).shift x y e)
  rw [Matrix.mul_assoc]
  change WithinBound _ (D⁻¹ * (A * D)).val _
  obtain ⟨_,d,l⟩ := (h.point_fare x y).pay m
  apply WithinBound.split (D = (V m).P x)
  · intro k
    rw [k,show A * _ = (V m).P y from ((h.good m).P_eq x y e).symm]
    exact l.snd
  · intro ne
    have r := ax.resolve_left ne
    have g := (h.good m).vine_good (h.generates m)
    have r' := r.isom (g.positive x) (A := A) (g.isom x y e) (g.flag x y e)
    exact ((WithinBound.zexp.pay l.fst).zprice (d.control r r')).val

theorem cp_condition : BoundExists fun t =>
    ∀ m [Nonempty (n m)] (D : GL (n m) ℂ),
      D = (V m).P G.cp ∨ Reads (V m).vine.pair ((V m).F G.cp) D →
      WithinBound ⟨m,.two⟩ (‖D⁻¹.val‖ * ‖D.val‖) t := by
  let y (i : G.loops) := B.U.covering.monodromy i.val.symm ⟨G.cp,rfl⟩
  let e (i : G.loops) : B.U.loc G.cp = B.U.loc (y i) := (y i).property.symm
  obtain ⟨t,l⟩ := GrowthTerm.cap (fun i => (h.axis_move _ _ (e i)).bill)
  start_ticket
  intro m _ D ax
  let f (i : G.loops) := ((V m).betti G.cp G.cp i.val).val
  have b (i) : WithinBound ⟨m,.two⟩ (f i, D⁻¹.val * (f i).map (algebraMap ℚ ℂ) * D.val) t := by
    have p := (V m).shift_symm _ _ (e i).symm
    change (V m).shift G.cp (y i) (e i) = ((V m).betti _ _ i.val.symm)⁻¹ at p
    rw [ArithmeticSystem.betti_symm,inv_inv] at p
    unfold f
    rw [← p]
    exact ((h.axis_move _ _ (e i)).pay m D ax).widen (l i m)
  exact condition_number.pay f (by simpa [f,VariationBase.Generates,Set.range] using h.generates m)
    D (h.rank m) (fun i => (b i).fst) (fun i => (b i).snd)

end UniformPeriod
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
