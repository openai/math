module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NetCutTilt
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Fees on arithmetic ultralimits
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open Real (log exp)
open Filter Topology

variable {I : Type} {U : UFrame I}

section

variable {R : I → Arith} {S : Arith} [∀ i, (R i).Coherent]
  {A : ∀ i, (R i).Bundle}
  {X : ∀ i, (A i).Cut}

public theorem tight_iff_levy (ha : ∀ᶠ i in U.f, (A i).Neutral) :
    Tight U A X ↔ ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in U.f, (A i).degree.levy t (X i) ≤ ε := by
  rw [tight_iff]
  constructor
  · intro h ε hε
    obtain ⟨c,Y,hY⟩ := h (ε/2) (half_pos hε)
    have ht : Tendsto (fun t => (-c) / exp t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_exp_atTop
    obtain ⟨t,hct⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
    refine ⟨t, hY.mono ?_⟩
    rintro i ⟨hc,hxy⟩
    exact ((A i).degree.levy_le_of_le hxy.le (b := -c) (by rw [neg_neg]; exact hc) t).trans
      ((add_le_add_right hct.le _).trans (add_halves ε).le)
  · intro h ε hε
    obtain ⟨t,ht⟩ := h (ε/2) (half_pos hε)
    let c := -(exp t * ε)
    refine ⟨c, ?_⟩
    refine (U.eventually_exists (P := fun i y => (c : EReal) ≤ (A i).d y ∧ dist (X i) y < ε)).mp ?_
    filter_upwards [ha,ht] with i hai hxi
    obtain ⟨y,h1,h2⟩ := (A i).degree.witness_of_levy_lt hai.nonpos
      (hxi.trans_lt (half_lt_self hε))
    exact ⟨y,h2.le,h1⟩

variable [S.Coherent] {p : Passage U R S} {B : S.Bundle} {b : Bridge p A B} {Y : B.Cut}

private theorem coe_profit_tilt {T : Arith} [T.Coherent]
    (A : T.Bundle) (J : CutTilt A.Cut) (r : ℝ) :
    ((A.degree + J.degree).profit r : EReal) = A.tiltSup J r := by
  rw [Degree.coe_profit, A.tiltSup_eq_iSup_net]

open scoped NNReal

public theorem Bridge.Cut.tendsto_levy (h : b.Cut X Y) (t : ℝ) :
    Tendsto (fun i => (A i).degree.levy t (X i)) U.f (𝓝 (B.degree.levy t Y)) := by
  have hp (s r : ℝ) :
      Tendsto (fun i => ((A i).degree + (Degree.winTilt s (X i)).degree).profit r)
        U.f (𝓝 ((B.degree + (Degree.winTilt s Y).degree).profit r)) := by
    rw [← EReal.tendsto_coe]
    simp_rw [coe_profit_tilt]
    let c : ℝ≥0 := ⟨exp s, Real.exp_nonneg s⟩
    exact b.tendsto_tiltSup [()] (X := fun _ => X) (Y := fun _ => Y)
      (c := fun _ _ => c) (d := fun _ => c) (fun _ => h)
      (fun _ => tendsto_const_nhds) tendsto_const_nhds
  simp_rw [Degree.levy_eq_profit]
  exact tendsto_const_nhds.mul
    ((tendsto_const_nhds.mul h.tendsto_rk).sub ((hp _ _).div_const _))

end

section

variable {R S : Arith} [R.Coherent] [R.NeutralTensor] [R.IsDense]
  (pr : R.Pricing)
  {A : I → R.N} {x : ∀ i, R.wires.pred (A i)}

public theorem Pricing.tight_iff :
    pr.quoted.Tight U.f x ↔ Tight U (fun i => R.ofN (A i)) x :=
  (tight_iff_levy (.of_forall fun i => R.neutral_ofN (A i))).symm

public theorem Pricing.free_iff [S.Coherent] [S.NeutralTensor]
    {p : Passage U (fun _ => R) S} {B : S.N} {y : S.wires.pred B}
    {b : Bridge p (fun i => R.ofN (A i)) (S.ofN B)} (h : b.Cut x y) :
    pr.quoted.Free U.f x ↔ S.wireDeg y = 0 := by
  have ht : Tendsto (fun i => (pr.quoted.fees 0).fee (x i)) U.f (𝓝 (S.levy 0 y)) :=
    h.tendsto_levy 0
  rw [← S.levy_zero_iff 0]
  exact ⟨fun h => tendsto_nhds_unique ht h, fun e => by rw [e] at ht; exact ht⟩

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
