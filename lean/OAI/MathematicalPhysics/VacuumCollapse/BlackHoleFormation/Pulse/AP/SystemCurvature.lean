module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemD
public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemLinear

/-! # Components and symmetries of the curvature residual -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section
open AP.Extensions

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

theorem curl_comm (e f p i j) : curl e f p i j = - curl e f p j i := by simp [curl]
@[simp] theorem curl_self (e f p i) : curl e f p i i = 0 := sub_self _

theorem State.chi_comm (s : State) (w l n i j) :
    s.chi w l n i j = - s.chi w l n j i := by
  unfold State.chi
  conv_lhs => simp only [wed_comm _ _ i j]
  rw [← neg_sub', mul_neg, mul_neg, mul_neg, ← neg_add, ← neg_add]

variable (e : ℝ) (l : Pt → ℝ) (s : Pt → State) (p : Pt) (i j : Fin 4)

theorem F_0 : F e l s p i j 0 = Fa e l s p i j := rfl
theorem F_1 : F e l s p i j 1 = Fb e l s p i j := rfl
theorem F_2 : F e l s p i j 2 = Fc e l s p i j := rfl
theorem F_3 : F e l s p i j 3 = Ft e l s p i j := rfl
theorem F_4 : F e l s p i j 4 = Fq e l s p i j := rfl
theorem F_5 : F e l s p i j 5 = Fy e l s p i j := rfl

theorem F_comm : F e l s p i j = - F e l s p j i := by
  funext k
  simp only [Pi.neg_apply, F]
  split_ifs <;>
    simp only [Fa, Fb, Fc, Ft, Fq, Fy, State.fa, State.fb, State.fc, State.ft, State.fq,
      State.fy, curl_comm _ _ _ i j, wed_comm _ _ i j, State.chi_comm _ _ _ _ i j,
      State.chi_comm _ _ _ _ (flip i) (flip j), map_neg, mul_neg, neg_add, neg_sub']

theorem F_self : F e l s p i i = 0 := by
  funext k
  change F _ _ _ _ _ _ _ = (0 : ℂ)
  have h : F e l s p i i k = - _ := congrFun (F_comm e l s p i i) k
  linear_combination h / 2

theorem wed_rc (u v : Row) : wed (rc u) (rc v) i j = conj (wed u v (flip i) (flip j)) := by
  simp [wed, rc]

theorem curl_rc {p} {f : Pt → Row} (hf : DifferentiableAt ℝ f p) (i j) :
    curl e (fun r => rc (f r)) p i j = conj (curl e f p (flip i) (flip j)) := by
  unfold curl rc
  have h k : DifferentiableAt ℝ (fun q => f q k) p := differentiableAt_pi.mp hf k
  rw [D_conj (h _), D_conj (h _), map_sub]

theorem Fy_real {e l s p} (hl : DifferentiableAt ℝ l p) (i j) :
    conj (Fy e l s p (flip i) (flip j)) = Fy e l s p i j := by
  simp only [Fy, State.fy, map_add, ← curl_rc _ hl.ap_y, rc_y, ← wed_rc, rc_add, rc_rc]
  rw [add_comm (rc (s p).a), add_right_comm (wed _ (y _) _ _)]

theorem Fq_real {e l s p} (hs : DifferentiableAt ℝ s p) (i j) :
    conj (Fq e l s p (flip i) (flip j)) = Fq e l s p i j := by
  simp only [Fq, State.fq, map_add, ← curl_rc _ hs.state_q, State.rc_q, map_sub, map_neg,
    ← wed_rc, rc_add, rc_rc, flip_flip, starRingEnd_self_apply]
  rw [add_comm (rc (s p).a), add_right_comm (-wed _ _ _ _), sub_right_comm]

namespace FullAt

variable {e l s p}

theorem F_eq_zero (h : FullAt e l s p) : F e l s p = 0 :=
  funext fun i => funext fun j => h.curv i j

theorem fa (h : FullAt e l s p) (i j) : Fa e l s p i j = 0 :=
  congrFun (h.curv i j) 0

theorem fb (h : FullAt e l s p) (i j) : Fb e l s p i j = 0 :=
  congrFun (h.curv i j) 1

theorem fc (h : FullAt e l s p) (i j) : Fc e l s p i j = 0 :=
  congrFun (h.curv i j) 2

theorem ft (h : FullAt e l s p) (i j) : Ft e l s p i j = 0 :=
  congrFun (h.curv i j) 3

theorem fq (h : FullAt e l s p) (i j) : Fq e l s p i j = 0 :=
  congrFun (h.curv i j) 4

theorem fy (h : FullAt e l s p) (i j) : Fy e l s p i j = 0 :=
  congrFun (h.curv i j) 5

end FullAt

@[elab_as_elim] theorem FslotCases {P : Fin 6 → Prop} (i)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
