module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Wall
public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.DiagHeads
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.DiagMeetLong
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.DiagErode

import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.Base.Coherent

/-! Scalar contact erosions and eventual formula from the surface theory. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

open _root_.MeasureTheory _root_.Filter Set _root_.Topology TimeGroup

open ArithmeticIntersections Tower

class Rain : Prop where
  both [HaveContact] {B : Base} [B.Valid] [B.R.NeutralTensor]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K] :
    Needle T ∧ Halo T

class ContactCore : Prop where
  depHaveDiagActual : HaveDiagActual
  depStageCore : StageCore
  depTowerCompletionAPI : TowerCompletionAPI
  depLevelSourceAPI : LevelSourceAPI
  depProductLawsAPI : ProductLawsAPI
  depHaveContact : HaveContact
  depRain : Rain

namespace ContactCore
attribute [instance] depHaveDiagActual
attribute [instance] depStageCore
attribute [instance] depTowerCompletionAPI
attribute [instance] depLevelSourceAPI
attribute [instance] depProductLawsAPI
attribute [instance] depHaveContact
attribute [instance] depRain
end ContactCore

open ArithmeticIntersections Tower
open scoped Ac
variable {B : Base} [B.Valid] [B.R.NeutralTensor]
  {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
  {J : Type} [Finite J] {y i : J}

variable [ContactCore]
  (A : T.Atlas) [A.Valid]
  {w : NNReal} {P Q : Scalar}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal


lemma wall_notch (j : J) (q : LieQuotient T.K) :
    wall A j w P = T.axis j
      ((A.proj_isTape (.lie q)).notch w.property (P.pull 1)) := by
  rw [wall, A.kernel_axis]
  congr 1
  apply T.D.sub.incl.injective
  exact (A.labelValid.kernel_post A.tapeValid q.proj q.proj_surjective _
    (P.pull 1)).symm

lemma length_meet (hi : i ≠ y) (q : LieQuotient T.K) (z d) :
    length A y i w P Q z d = T.diagMeet y i z d
      ((A.proj_isTape (.lie q)).notch w.property (P.pull 1))
      ((A.proj_isTape (.lie q)).notch w.property (Q.pull 1)) := by
  simp only [length, ((diag_heads hi z).good d).rk_top, wall_notch A _ q]
  rfl

variable (hi : i ≠ y) [A.Unit]

include hi

lemma length_long (hw : P.mass + Q.mass ≤ w) {d : ℝ} (hd : 0 ≤ d)
    (hp : ∀ a x, 0 < τ Q a → 0 < τ P x → Real.exp a * (τ Q a + τ P x) ≤ d) :
    length A y i w P Q 1 d = Q.interaction P 1 := by
  rw [length_meet A hi ⊥,
    (A.proj_isTape _).ultimate _ (Rain.both T).2 hi _ hd]
  · rw [interaction_repeat, map_one, map_one, Atlas.Unit.mult, one_mul]
  · rw [mass_repeat, mass_repeat, add_comm]; exact hw
  · intro a x
    exact hp _ _

lemma length_eventually (hw : P.mass + Q.mass ≤ w) :
    ∀ᶠ d in atTop, length A y i w P Q 1 d = Q.interaction P 1 := by
  obtain ⟨M, hM⟩ := P.bdd
  obtain ⟨N, hN⟩ := Q.bdd
  obtain ⟨E, hE⟩ := ((τ_cpt Q).image Real.continuous_exp).bddAbove
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (E*(N+M))] with d hd hd'
  refine length_long A hi hw hd (fun a x ha hx => ?_)
  have he : Real.exp a ≤ E := hE ⟨a, subset_tsupport _ ha.ne', rfl⟩
  apply le_trans _ hd'
  exact mul_le_mul he (add_le_add ((le_abs_self _).trans (hN _))
    ((le_abs_self _).trans (hM _))) (add_nonneg ha.le hx.le) ((Real.exp_pos _).le.trans he)

omit hi [ContactCore] in
private lemma margin {b c r d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : d ≤ c-b) (a) (ha : 0 < τ (bar r b) a) :
    d ≤ Real.exp a * (τ (bar r c) a - τ (bar r b) a) := by
  rw [τ_bar] at ha
  have hx : a ∈ Ioc 0 r := by
    by_contra n
    rw [indicator_of_notMem n] at ha
    exact lt_irrefl _ ha
  rw [τ_bar, τ_bar, indicator_of_mem hx, indicator_of_mem hx, max_eq_left hc,
      max_eq_left hb]
  exact h.trans (le_mul_of_one_le_left (hd.trans h)
    (Real.one_le_exp hx.1.le))

lemma length_short {b c r d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : (bar r b).mass ≤ w) (hq : (bar r c).mass ≤ w)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (h : d ≤ |b-c|) :
    length A y i w (bar r b) (bar r c) 1 d = d * min b c * r := by
  let q : LieQuotient T.K := ⊥
  have vp : ((bar r b).pull (1 : q.G →ₜ* Unit)).mass ≤ w.val := by
    rw [mass_repeat]; exact hp
  have vq : ((bar r c).pull (1 : q.G →ₜ* Unit)).mass ≤ w.val := by
    rw [mass_repeat]; exact hq
  rw [length_meet A hi q]
  rcases le_total b c with v|v
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr v)] at h
    rw [(A.proj_isTape _).erode_here _ (Rain.both T).1 hi hd vp vq]
    · rw [mass_repeat, Atlas.Unit.mult, one_mul, mass_bar hr,
          max_eq_left hb, min_eq_left v, mul_assoc]
    · intro _ a
      exact margin hb hc hd h a.1.toAdd
  · rw [abs_of_nonneg (sub_nonneg.mpr v)] at h
    rw [(A.proj_isTape _).erode_pass _ (Rain.both T).1 hi _ hd vp vq]
    · rw [mass_repeat, Atlas.Unit.mult, one_mul, mass_bar hr,
          max_eq_left hc, min_eq_right v, mul_assoc]
    · intro _ a
      rw [map_one, mul_one]
      exact margin hc hb hd h a.1.toAdd

end OAI.NumberTheory.Langlands.FundamentalCurve.Band
