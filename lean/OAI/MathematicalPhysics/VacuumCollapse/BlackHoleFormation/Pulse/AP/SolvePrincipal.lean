module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveCoLeg

/-! # AP residual in complex components -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable (e : ℝ) (l : Pt → ℝ) (s : Pt → State)

@[expose] public def apPrincipal (u : Pt → State) (p : Pt) : State :=
  ∑ i, (s p).symbol p.w (l p) (coLeg e i) (fderiv ℝ u p (leg p i))

public section

lemma apPrincipal_conn (u) (p) :
    (apPrincipal e l s u p).conn = (fderiv ℝ u p dw).conn := by
  rw [apPrincipal, ← State.connL_apply, map_sum]
  simp only [State.connL_apply, State.symbol, State.symBlock_conn, coLeg_depth]
  simp [leg, Fin.sum_univ_four]

lemma apPrincipal_ψ {p : Pt} {u : Pt → State} (hu : DifferentiableAt ℝ u p) {j} (hj : j < 5) :
    (apPrincipal e l s u p).ψ j =
      let Dψ k := D e (fun q => (u q).ψ k) p
      (if j < 4 then Dψ j 3 - pair (Dψ (j + 1)) ((s p).Z p.w) else 0) +
      (if 0 < j then pair (Dψ j) ((s p).Y p.w (l p)) -
        pair (Dψ (j - 1)) (rc ((s p).Z p.w)) else 0) := by
  have fd k v : fderiv ℝ (fun q => (u q).ψ k) p v = (fderiv ℝ u p v).ψ k :=
    DFunLike.congr_fun ((State.ψL k).hasFDerivAt.comp p hu.hasFDerivAt).fderiv v
  rw [apPrincipal, ← State.ψL_apply, map_sum]
  simp only [State.ψL_apply, State.symbol, State.symBlock_ψ _ _ _ _ hj,
    Finset.sum_add_distrib, pair_D_coLeg, D_3, fd]
  congr 1
  · split_ifs
    · rw [Finset.sum_sub_distrib]
      congr 1
      simp [coLeg_depth, Fin.sum_univ_four, leg]
    · simp
  · split_ifs
    · simp only [Finset.sum_sub_distrib, pair_coLeg_conj, pair_coLeg_re _ _ (State.rc_Y ..)]
    · simp

lemma apRes_eq (p) :
    apRes e l s p = apPrincipal e l s s p + (s p).lower p.w (l p) := by
  unfold apRes Law.resid apParam
  simp only [apLaw_A]
  rfl

lemma apRes_conn (p) :
    (apRes e l s p).conn = (fderiv ℝ s p dw).conn - (s p).radial p.w (l p) := by
  simp [apRes_eq, apPrincipal_conn, State.lower, sub_eq_add_neg]

variable {e l s} {p : Pt}

lemma apRes_ψ (hs : DifferentiableAt ℝ s p) {j} (hj : j < 5) :
    (apRes e l s p).ψ j =
      (if j < 4 then A e s p j else 0) + (if 0 < j then B e l s p (j - 1) else 0) := by
  simp only [apRes_eq, State.add_ψ, apPrincipal_ψ _ _ _ hs hj, State.lower,
    State.ofConn_ψ hj]
  rw [add_add_add_comm]
  congr 1
  · split_ifs
    · rw [A, nab, nab, Pi.add_apply, pair_add_left]
      abel
    · simp
  · split_ifs with h
    · rw [B, Nat.sub_add_cancel h, nab, nab, pair_add_left, pair_add_left]
      abel
    · simp

namespace ReducedAt
variable (h : ReducedAt e l s p)
include h

lemma radial_eq : (fderiv ℝ s p dw).conn = (s p).radial p.w (l p) := by
  rw [← sub_eq_zero, ← apRes_conn e, h.res]; rfl

lemma A_eq (hs : DifferentiableAt ℝ s p) {j} (hj : j < 4) :
    A e s p j = -(if 0 < j then B e l s p (j - 1) else 0) := by
  have ha := apRes_ψ (e := e) (l := l) hs (hj.trans (by decide))
  rw [h.res, State.zero_ψ, ite_eq_left hj] at ha
  exact eq_neg_of_add_eq_zero_left ha.symm

lemma B_eq (hs : DifferentiableAt ℝ s p) {j} (hj : j < 4) :
    B e l s p j = -(if j + 1 < 4 then A e s p (j + 1) else 0) := by
  have ha := apRes_ψ (e := e) (l := l) hs (Nat.succ_lt_succ hj)
  rw [h.res, State.zero_ψ, ite_eq_left (Nat.succ_pos _)] at ha
  exact eq_neg_of_add_eq_zero_right ha.symm

end ReducedAt

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
