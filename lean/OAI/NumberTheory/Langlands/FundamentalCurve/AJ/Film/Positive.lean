module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Film.Negative

import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcMetric
import OAI.NumberTheory.Langlands.FundamentalCurve.GridSpin
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Good.GridBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.BaseAmbient

/-! # Sector mean -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ
open _root_.MeasureTheory Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y i : J} {X : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

namespace Film

open Combinatorics.Langlands

variable {P : T.Port y i} {A : T.Atlas} [A.Valid]
    {V : Profile.Cell T.K} {s : ℝ} {w : NNReal} (F : Film P A V s w)


private theorem continuous_cost {L : Type} [Lattice L] [OrderTop L] [Ranked L]
    [MetricSpace L] [RankMetric L] {G : Type} {xs : ℕ → G → L} {x : G → L}
    (t : LatExpr G) (h : ∀ g, Tendsto (fun n => xs n g) atTop (𝓝 (x g))) :
    Tendsto (fun n => gap ⊤ (t.eval (xs n))) atTop (𝓝 (gap ⊤ (t.eval x))) := by
  have := RankMetric.topologicalLattice L
  have conv : Tendsto (fun n => t.eval (xs n)) atTop (𝓝 (t.eval x)) := by
    induction t with
    | sup _ _ a b => exact a.sup_nhds b
    | inf _ _ a b => exact a.inf_nhds b
    | leaf g => exact h g
  exact (continuous_gap.tendsto _).comp (tendsto_const_nhds.prodMk_nhds conv)

private theorem lip {L D : Type} [MetricSpace L] [MetricSpace D]
    {xs : ℕ → L} {x : L} (f : L → D) {c : ℝ} (h : Tendsto xs atTop (𝓝 x))
    (k : ∀ a b, dist (f a) (f b) ≤ c * dist a b) :
    Tendsto (fun n => f (xs n)) atTop (𝓝 (f x)) := by
  have t := (tendsto_iff_dist_tendsto_zero.mp h).const_mul c
  rw [mul_zero] at t
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => k ..) t)

variable [StageCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveVertical] [A.Unit]

variable {α β : Type} (h : α → (T.prod J).pred X) (v : β → T.unary.pred X)
    (hh : ∀ a, (T.const y).mem (h a))

include hh F in
private theorem extend (t : LatExpr (Grid α β)) :
    gap ⊤ (t.eval (A.plate i V s w h v)) =
      ∫ ζ in (P.addr ⁻¹' V),
        (P.read ζ s).voids 1 t h (fun b => T.axis y (v b)) ∂P.law := by
  choose v' ht lo using fun b => T.smooth_axis y (v b)
  have rat (b n) : T.d y (T.axis y (v' b n)) ≠ ⊥ := by
    obtain ⟨_, k⟩ := lo b n
    have z := k ⊥ bot_le
    rw [T.d_eq_zero.mpr (T.const y).bot,zero_add] at z
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) z
  have conv (j : J) (b) := ((Isometry.of_dist_eq ((T.axis j).dist_app (X := X))).continuous.tendsto _).comp
    (ht b)
  refine tendsto_nhds_unique_of_eventuallyEq (l := atTop) ?_ ?_ (Eventually.of_forall fun n =>
    F.develop h (fun b => v' b n) hh (fun b => rat b n) t)
  · apply continuous_cost
    rintro (_|b|_)
    · exact tendsto_const_nhds
    · exact lip (A.jet i w (V.layer s)) (conv i b) ((A.verticalLaws i).ready F.hw.le).dist_wCut_le
    · exact tendsto_const_nhds
  · apply tendsto_integral_of_dominated_convergence (fun _ => max s 0 * (T.prod J).mass X)
    · exact fun _ => (WinRead.chamber_voids ..).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      refine Eventually.of_forall fun ζ => ?_
      rw [WinRead.voids,div_one,Real.norm_eq_abs,abs_of_nonneg (gap_nonneg ..),
          gap,top_inf_eq, ((P.line ζ).good s).rk_top]
      exact sub_le_self _ (RankPP.rk_nonneg _ _)
    · refine Eventually.of_forall fun ζ => ?_
      simp only [WinRead.voids,div_one]
      apply continuous_cost
      rintro (_|b|_)
      · exact tendsto_const_nhds
      · exact lip (P.read ζ s).sp (conv y b) ((P.line ζ).good s).dist_sp
      · exact tendsto_const_nhds

include hh in
public theorem positive
    {S : Scene y (T := T) .full .loss} (good : S.Good)
    {m : BasedMap S.F P.e.F} (wit : S.Witness P.d m)
    {q : Looking A S} (recv : Receives A S q)
    (hw : (V.layer s).mass = w) (sub : V ≤ P.U) (hs : 0 ≤ s) (t : LatExpr (Grid α β)) :
    gap ⊤ (t.eval (A.plate i V s w h v)) =
      ∫ ζ in (P.addr ⁻¹' V),
        (P.read ζ s).voids 1 t h (fun b => T.axis y (v b)) ∂P.law := by
  rcases w.coe_nonneg.lt_or_eq with pos|nil
  · exact extend ⟨S,m,q,good,wit,recv,sub,hs,hw,pos⟩ h v hh t
  refine Eq.trans (b := 0) ?_ ?_
  · have zero : (T.prod J).mass (A.tapeWire w) = 0 :=
      ((A.ledgerOK i).mass w).trans (by rw [← nil,mul_zero])
    refine le_antisymm ?_ (gap_nonneg ..)
    rw [gap,top_inf_eq, ← WireSys.mass,(T.prod J).mass_tensor, zero,mul_zero]
    exact sub_le_self _ (RankPP.rk_nonneg _ _)
  rw [V.mass_layer hs, ← nil] at hw
  rcases mul_eq_zero.mp hw with null|hz
  · have e := V.measurableSet_coe
    have clean : P.law (P.addr ⁻¹' V) = 0 := by
      rw [P.mp.measure_preimage e.nullMeasurableSet, Measure.restrict_apply e, Set.inter_eq_self_of_subset_left sub]
      exact ((ENNReal.toReal_eq_zero_iff _).mp null).resolve_right V.measure_lt_top.ne
    rw [Measure.restrict_eq_zero.mpr clean,integral_zero_measure]
  · rw [setIntegral_eq_zero_of_forall_eq_zero (fun ζ _ =>
      ((P.line ζ).good s).voids_zero hz.le ..)]

end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
