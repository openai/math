module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.HighAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.Horizon

/-! Two-cut version of the high-box inequality. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith JetLaw Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

variable [EvalRank]

lemma scaled (q : PPoint P) [(P.spec q.1).Good] (D : R.Bundle) (X : D.Cut) {d}
    (h : 0 ≤ d) :
    q.scaledGap ⊤ (P.spDepth q.1 d D X) = d * gap ⊤ X := by
  unfold PPoint.scaledGap Place.Eval.gap PrimePlaces.spDepth
  rw [top_inf_eq]
  have u := deltaPrime_pos q.1
  rw [←(P.spec q.1).sp_top (depthLo q.1 d) 0 D]
  rw [Place.Eval.len_sp, Place.Eval.len_sp]
  rw [gap,top_inf_eq]
  have e : width (depthLo q.1 d) 0 = d * deltaPrime q.1 := by
    simp [width, depthLo, mul_nonneg h u.le]
  rw [e, ←mul_sub, div_eq_iff u.ne',mul_right_comm]
  rfl

variable (e : LowBox L) (w : ℝ)

def Hooks (X : (t.S e.B w).Cut) (p) (Y : (t.S (e.C p) w).Cut) :=
  (t.cross p e.B (e.C p) w (depthLo p e.d) 0).push (P.spDepth p e.d _ X) ≤
    P.spDepth p e.d _ Y

variable [Ambient R] [IsDense R] [GermExactAPI] [HighAPI]

lemma hook (v : t.Valid) {γ : ReturnGerm P} (g : γ.Good)
    (A B : (t.S e.B w).Cut) (U V : (p : Nat.Primes) → (t.S (e.C p) w).Cut)
    (h : ∀ᶠ i in γ.filter,
      let p := i.2.1
      Hooks e w A p (U p) ∧ Hooks e w B p (V p)) :
    ∃ z, z ≤ e.h * e.B.band.upper * gap ⊤ (A ⊔ B) ∧
      Tendsto (fun i => e.d * gap ⊤ (U i.2.1 ⊔ V i.2.1)) γ.filter (𝓝 z) := by
  let W : ∀ i, Sb (e.low t w i) :=
    fun i => P.spDepth i.2.1 e.d _ (U i.2.1 ⊔ V i.2.1)
  let D := t.S e.B w
  have dh := γ.depthValid D e.d
  have b := HighAPI.bound v e w γ
  have low := b.valid
  refine ⟨gap ⊤ (γ.cutOf W), (gap_anti_right ?_ ⊤).trans (b.gap_push _),?_⟩
  · rw [g.bar_sup _ (D.visible_of_dense _) (D.visible_of_dense _)]
    unfold ReturnGerm.bar ReturnGerm.specialize
    rw [←γ.cutOf_sup, dh.push_cutOf low]
    apply low.cutOf_le
    filter_upwards [h,g.eventually_spec] with i m s
    rw [Mor.push_sup]
    exact sup_le
      (m.1.trans ((P.spec _).sp_mono _ _ _ le_sup_left))
      (m.2.trans ((P.spec _).sp_mono _ _ _ le_sup_right))
  · refine (low.tendsto_gap (fun _ => ⊤) W).congr' ?_
    filter_upwards [g.eventually_spec] with i s
    exact scaled _ _ _ e.nonneg

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
