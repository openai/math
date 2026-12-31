module

public import OAI.NumberTheory.Langlands.Drawing
public import OAI.NumberTheory.Langlands.Frost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.Geometry.Langlands.BasepointDisplacement
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SunClear
import OAI.NumberTheory.Langlands.IsSolarOps
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-! # Drawing: dilation and the strip inequality -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open _root_.Filter

variable {S : Arith} [Full S] {B : Row S.B}

namespace RowBridge

open Geometry.Langlands

variable {I : Type} {U : UFrame I} {R : I → Arith} [∀ i, Full (R i)]
    {p : Passage U R S}
    {A : ∀ i, Row (R i).B} {q : RowBridge p A B}
    {x : ∀ i, (R i).generic (A i)} {y : S.generic B}

private lemma level_dilate {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (z : Score2 L) {r : ℝ} (hr : 0 < r) (t) :
    (dilate r z).ge t = z.ge (t / r) := by
  rw [Score2.dilate_eq]
  exact z.toScore.ge_scale hr t

lemma Drawing.dilate (d : q.Drawing x y) {r : ℝ} (hr : 0 < r) :
    q.Drawing (fun i => dilate r (x i)) (dilate r y) := by
  refine ⟨fun t => ?_,fun t => ?_,fun i => ?_⟩
  · simp only [Row.toScore_dilate]
    simp_rw [level_dilate _ hr]
    exact d.tight _
  · simp only [Row.toScore_dilate]
    simp_rw [level_dilate _ hr]
    exact d.levels _
  · have := BTMetric.rankCC ((R i).generic (A i))
    have := BTMetric.rankCC (S.generic B)
    rw [displacement_zero_dilate (x i) hr.le, displacement_zero_dilate y hr.le, d.law i]

lemma Drawing.rank (d : q.Drawing x y) (i) : rk (x i) = rk y := by
  have hx := integral_displacement 0 (x i)
  rwa [d.law, integral_displacement, LMS.rk_zero, LMS.rk_zero, sub_zero, sub_zero,
    eq_comm] at hx

lemma Drawing.frost [HaveSun] [EvalRank] (d : q.Drawing x y) (v : ∀ i, (R i).Place) :
    Frost U (fun i => (v i).canSun (x i)) := by
  refine frost_of_fixedLaw (μ := displacement 0 y) (fun i => (v i).good_canSun _) ?_
  intro i e
  have w : IsSolar (0 : (R i).generic (A i)) 0 (fun z => e.canSun z) :=
    ⟨fun z => by simpa [BTMetric.dist_eq_d₂] using e.canSun.dist_zero z,
      e.canSun.map_shift, e.canSun.monotone _⟩
  rw [(v i).rep_canSun]
  exact (w.displacement_base _).trans (d.law i)

end RowBridge

namespace Place

variable [HaveSun] (w : S.Place)

lemma sun_le_iff (y : S.generic B) (z : w.system B) :
    w.canSun y ≤ z ↔ ∀ (a b : ℝ), a ≤ b →
      (w.canSpec.strip a b B.bdl ((B.toScore y).ge b)).pt ≤ z ⊔ BT.shift 0 a := by
  have h := w.canSpec.sends_app y
  constructor
  · intro hy a b hab
    rw [← w.canSpec.strip_prismSystem B hab]
    refine le_trans ?_ (sup_le_sup_right hy (BT.shift 0 a))
    exact (h a).1 (Set.mem_range_self b)
  intro hs
  have hh (a) : w.canSun y ≤ z ⊔ BT.shift 0 a := by
    refine le_trans (le_sup_left (b := BT.shift 0 a)) ?_
    change (⟨w.canSun y⟩ : w.Total B) ⊔ BT.shift 0 a ≤ ⟨_⟩
    apply (h a).2
    rintro _ ⟨b,rfl⟩
    rcases le_total a b with hab | hba
    · have hh := hs a b hab
      rw [← w.canSpec.strip_prismSystem B hab] at hh
      exact hh
    · dsimp only [Prism.strip]
      rw [dite_eq_right (by linarith)]
      exact (le_sup_right : BT.shift 0 a ≤ z ⊔ BT.shift 0 a)
  suffices w.canSun y ≤ z ⊔ z by simpa
  have : ContinuousSup (w.system B) := ⟨BTMetric.lipschitz_sup.continuous⟩
  have : OrderClosedTopology (w.system B) := BTMetric.orderClosedTopology _
  exact ge_of_tendsto (tendsto_const_nhds.sup_nhds (tendsto_chop 0 z))
    (Eventually.of_forall fun t => (hh (-t)).trans (sup_le_sup_left le_sup_right _))

end Place
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
