module
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Complete
public import OAI.NumberTheory.BSD.RADCOM.HMat.Reduce
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Quaternion Topology Classical


def onesCol (I : Type) [Finite I] : QCol I :=
  QMat.select (fun _ => ())

@[simp] theorem onesCol_apply (I : Type) [Finite I] (i j) : onesCol I i j = 1 := by
  simp [onesCol, QMat.select_apply]

namespace Sky

variable {G : QGroup} {a : ℕ}
variable (S : Sky G a) [S.CenterLaw]
variable {I J : Type} [Finite I] [Finite J]

theorem center_smul_zero (D : HMat J) {u : ℝ} (hu : 0 ≤ u) :
    S.center 0 (u • D) = u ^ Nat.card J * S.center 0 D := by
  let := Fintype.ofFinite J
  have e := S.center_scale 0 D (fun _ => √u) (fun _ => Real.sqrt_nonneg _)
    (fun _ _ _ => rfl)
  have h : D.push ((HMat.diag (fun _ => √u)).mat) = u • D := by
    rw [HMat.diag_const]
    apply HMat.ext
    simp [smul_smul, Real.mul_self_sqrt hu]
  rw [h] at e
  simpa [Real.sq_sqrt hu, Nat.card_eq_fintype_card] using e

theorem rate_cov (x : QCol J) {u : ℝ} (hu : 0 < u) :
    S.rate 0 (u • x.cov) x =
      (Nat.card J : ℝ) * u⁻¹ * S.center 0 (u • x.cov) := by
  have h := S.deriv_center 0 0 x u
  simp only [zero_add] at h
  refine (uniqueDiffWithinAt_Iic _).eq_deriv _ h ?_
  rw [S.center_smul_zero _ hu.le, ← mul_assoc]
  have h' : (Nat.card J : ℝ) * u⁻¹ * u ^ Nat.card J =
      (Nat.card J : ℝ) * u ^ (Nat.card J - 1) := by
    cases Nat.card J with
    | zero => simp
    | succ n => rw [pow_succ', mul_assoc, inv_mul_cancel_left₀ hu.ne', Nat.succ_sub_one]
  rw [h']
  refine ((hasDerivAt_pow (Nat.card J) u).mul_const (S.center 0 x.cov)).hasDerivWithinAt.congr_of_eventuallyEq
    ?_ (S.center_smul_zero _ hu.le)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu)] with v (hv : 0 < v)
    using S.center_smul_zero _ hv.le

omit [S.CenterLaw] [Finite J] in
private theorem aug_cov_nonneg (x : QCol J) {u : ℝ} (hu : 0 < u) :
    0 ≤ (u • x.cov).aug x u⁻¹ := by
  have e : (u • x.cov).aug x u⁻¹ =
      u • (x.vcat (u⁻¹ • (1 : QMat Unit Unit))).cov := by
    rw [HMat.aug, HMat.scalar_eq_smul]
    hmat [hu.ne']
  rw [e]
  exact smul_nonneg hu.le (QMat.cov_nonneg _)

theorem center_aug_cov (x : QCol J) {u : ℝ} (hu : 0 < u) :
    S.center 0 ((u • x.cov).aug x u⁻¹) =
      (a - (Nat.card J : ℝ)) * u⁻¹ * S.center 0 (u • x.cov) := by
  rw [S.center_aug_of_nonneg (aug_cov_nonneg x hu), S.rate_cov x hu]; ring

theorem center_onesCol (J : Type) [Finite J] (hj : Nat.card J ≤ a) :
    S.center 0 (onesCol J).cov = a.descFactorial (Nat.card J) := by
  induction hcard : Nat.card J generalizing J with
  | zero =>
    have : IsEmpty J := Finite.card_eq_zero_iff.mp hcard
    simp [S.center_isEmpty]
  | succ n ih =>
    have : Nonempty J := Finite.card_pos_iff.mp (by omega)
    obtain ⟨j⟩ := this
    let x := onesCol {k // k ≠ j}
    have he : S.center 0 (onesCol J).cov =
        S.center 0 (( (1:ℝ) • x.cov).aug x 1⁻¹) := by
      apply S.center_congr (eraseEquiv j) rfl
      apply HMat.ext_apply
      rintro (_|_) (_|_) <;> simp [x, QMat.col_mul_row_apply, QMat.one_apply]
    have hc : Nat.card {k // k ≠ j} = n := by have := card_cut j; omega
    rw [he, S.center_aug_cov x one_pos, inv_one, mul_one, one_smul, hc,
      ih _ (by omega) hc, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega)]

private theorem rate_internal (D D' : HMat (I ⊕ J)) (B : Edges I Packet)
    (d : I → ℝ) (hd : B.fee ≤ d) (he : D' = D + wdiag a (Sum.elim d 0))
    (x : QCol (I ⊕ J)) {b : ℝ} (hb : 0 ≤ b)
    (hz : S.center 0 (D.lr.aug x.bot (b/a)) = 0)
    (hw : ∀ i, 0 < widths a D' i)
    (hp : 0 ≤ D'.aug x (b/a)) :
    S.rate (B.block 0 0) D x = b * S.center (B.block 0 0) D := by
  have hz' : S.center ((B.block 0 0).aug 0) (D.aug x (b/a)) = 0 := by
    apply S.center_eq_zero_of_select
      (Sum.inr_injective.sumMap Function.injective_id)
    convert hz using 2
    · apply Edges.ext; rintro (_|_) (_|_) <;> rfl
    apply HMat.ext_apply
    rintro (_|_) (_|_) <;> simp
  refine le_antisymm ?_ ?_
  · have hz'' : S.center 0 (D'.lr.aug x.bot (b/a)) = 0 := by
      rw [he, wdiag_block, wdiag_zero]
      conv => lhs; rw [← HMat.block_parts D, HMat.add_block, HMat.lr_block, add_zero]
      exact hz
    apply le_of_tendsto (S.tendsto_loss _ _ _)
    filter_upwards [eventually_ge_atTop b] with t ht
    have g := S.center_internal D' hw B d hd x hb ht hz''
    dsimp only at g
    rw [show D' - wdiag a (Sum.elim d 0) = D by rw [he, add_sub_cancel_right]] at g
    have s := S.sat_nonneg hp (.inr ())
    have slope := S.sat_iff.mp s (t-b) (sub_nonneg.mpr ht)
    rw [aug_add_wdiag_inr, ← add_div, add_sub_cancel, ← Edges.aug_zero,
      S.without_aug_inr, Edges.aug_zero] at slope
    rw [loss]
    linarith only [g, slope, S.center_nonneg 0 (D'.aug x (b/a))]
  · simpa [loss, hz'] using S.loss_le_rate (B.block 0 0) D x hb

include S in
private theorem exists_diagonal_majorant (D : HMat I) (f : I → ℝ) :
    ∃ d, f ≤ d ∧ (D + wdiag a d).PosDef := by
  obtain ⟨r, hr⟩ := Finite.exists_le (fun i => f i / a)
  let t := max r (‖D‖ + 1)
  have ha : 0 < (a : ℝ) := by exact_mod_cast Basic.pos' S
  refine ⟨fun _ => t * a, fun i => (div_le_iff₀ ha).mp ((hr i).trans (le_max_left ..)), ?_⟩
  simp only [wdiag, mul_div_cancel_right₀ _ ha.ne', HMat.diag_const]
  apply HMat.posDef_one.of_le
  calc
    _ = D + (-D + 1) := by abel
    _ ≤ D + (‖D‖ • (1 : HMat I) + 1) := by
      gcongr; simpa using (-D).le_norm_smul_one
    _ ≤ D + t • (1 : HMat I) := by
      gcongr
      simpa [add_smul] using smul_le_smul_of_nonneg_right
        (le_max_right r (‖D‖+1)) (zero_le_one (α := HMat I))

theorem rate_pivot (D : HMat I) (B : Edges I Packet)
    (x : QCol (I ⊕ J)) (hx : x.bot = onesCol J)
    (hj : Nat.card J = a) {u : ℝ} (hu : 0 < u) :
    S.rate (B.block 0 0) (D.block 0 0 + u • x.cov) x =
      (a * u⁻¹) * S.center (B.block 0 0) (D.block 0 0 + u • x.cov) := by
  have ha : 0 < (a : ℝ) := by exact_mod_cast Basic.pos' S
  obtain ⟨d, hd, hp⟩ := S.exists_diagonal_majorant D B.fee
  let D' := D + wdiag a d
  have lr (A : HMat I) : (A.block 0 0 + u • x.cov).lr = u • x.bot.cov := by hmat
  have hblock : 0 ≤ D'.block 0 (0 : HMat J) := by
    rw [HMat.block_nonneg_iff hp, HMat.schur_zero]
  refine S.rate_internal _ (D'.block 0 0 + u • x.cov) B d hd ?_ x (by positivity) ?_ ?_ ?_
  · rw [wdiag_block, wdiag_zero, add_right_comm (D.block _ _), HMat.add_block,
      add_zero, add_zero]
  · rw [lr, mul_div_cancel_left₀ _ ha.ne', S.center_aug_cov _ hu, hj,
      sub_self, zero_mul, zero_mul]
  · rintro (i|j)
    · rw [widths_add, widths_block, Pi.add_apply]
      exact add_pos_of_pos_of_nonneg (S.widths_pos_of_pd hp i)
        (mul_nonneg ha.le (HMat.diagonal_nonneg (smul_nonneg hu.le x.cov_nonneg) _))
    · change 0 < (a:ℝ) * (D'.block 0 0 + u • x.cov).lr.diagonal j
      rw [lr, hx, HMat.diagonal_smul]
      have : (onesCol J).cov.diagonal j = 1 := by simp [HMat.diagonal, QMat.col_mul_row_apply]
      rw [this, mul_one]
      exact mul_pos ha hu
  · rw [mul_div_cancel_left₀ _ ha.ne']
    exact (aug_cov_nonneg x hu).trans
      ((HMat.block_le_block _).mpr ⟨le_add_of_nonneg_left hblock, le_rfl⟩)

theorem center_block_scale (D : HMat I) (P : QMat I J) (U : HMat J)
    (B : Edges I Packet) {s : ℝ} (hs : 0 ≤ s) :
    S.center (B.block 0 0) (D.block (s • P) (s^2 • U)) =
      (s^2) ^ Nat.card J * S.center (B.block 0 0) (D.block P U) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let f := Sum.elim (fun _ : I => (1:ℝ)) (fun _ : J => s)
  have h : HMat.diag f = (1 : HMat I).block 0 (s • (1 : HMat J)) := by
    apply HMat.ext_apply
    rintro (_|_) (_|_) <;>
      simp [QMat.diag_apply, QMat.one_apply, f]
    split <;> simp [← Quaternion.coe_mul_eq_smul]
  have he : D.block (s • P) (s^2 • U) = (D.block P U).push (HMat.diag f).mat := by
    rw [h]; hmat
  rw [he, S.center_scale]
  · rw [Fintype.prod_sum_type]
    simp [f, Nat.card_eq_fintype_card]
  · rintro (_|_)
    · exact zero_le_one
    exact hs
  · rintro (_|_) hn
    · exact (hn rfl).elim
    rintro (_|_) <;> simp

theorem center_pivot (D : HMat I) (B : Edges I Packet)
    (x : QCol (I ⊕ J)) (hx : x.bot = onesCol J)
    (hj : Nat.card J = a) {u : ℝ} (hu : 0 ≤ u) :
    S.center (B.block 0 0) (D.block 0 0 + u • x.cov) =
      u ^ a * (S.center B D * a.factorial) := by
  let F (t : ℝ) := S.center (B.block 0 0)
    ((D + t • x.top.cov).block (√t • (x.top * x.bot.adj)) x.bot.cov)
  let V (t : ℝ) := S.center (B.block 0 0) (D.block 0 0 + t • x.cov)
  have cont : Continuous F :=
    (S.continuous_center _).comp (by fun_prop)
  have e (t : ℝ) (ht : 0 ≤ t) : V t = t ^ a * F t := by
    have eq := S.center_block_scale (D + t • x.top.cov) (√t • (x.top * x.bot.adj))
      x.bot.cov B (Real.sqrt_nonneg t)
    rw [smul_smul, ← pow_two, Real.sq_sqrt ht, hj] at eq
    unfold V F
    rw [← eq]
    congr 1
    hmat
  have e' (t : ℝ) (ht : 0 < t) : F t = V t / t ^ a := by
    rw [e _ ht.le, mul_div_cancel_left₀ _ (by positivity)]
  have fzero : F 0 = S.center B D * a.factorial := by
    unfold F
    rw [zero_smul, add_zero, Real.sqrt_zero, zero_smul, S.center_block,
      hx, S.center_onesCol _ hj.le, hj, Nat.descFactorial_self]
  rw [← fzero, ← eq_of_deriv_left_zero hu cont.continuousOn _, ← e _ hu]
  intro t ht
  have hd : HasDerivWithinAt V ((a * t⁻¹) * V t) (Set.Iic t) t := by
    unfold V
    rw [← S.rate_pivot _ _ _ hx hj ht.1]
    exact S.deriv_center ..
  have pt : t^a ≠ 0 := pow_ne_zero _ ht.1.ne'
  have te : (a * t⁻¹) * V t * t^a - V t * (a * t^(a-1)) = 0 := by
    have e1 : t^(a-1) = t^a * t⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff ht.1.ne', ← pow_succ,
        Nat.sub_add_cancel (Basic.pos' S)]
    rw [e1]; ring
  have hdiv := hd.div (hasDerivAt_pow a t).hasDerivWithinAt pt
  rw [te, zero_div] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_ (e' _ ht.1)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)] with v hv using e' v hv

theorem center_replicated (D : HMat I) (B : Edges I Packet)
    (x : QCol I) {d : ℝ} (hd : 0 < d) (hj : Nat.card J = a) :
    S.center (B.block 0 0) (D.block (x * (onesCol J).adj) (d • (onesCol J).cov)) =
      d ^ a * (S.center B (D - d⁻¹ • x.cov) * a.factorial) := by
  have e : D.block (x * (onesCol J).adj) (d • (onesCol J).cov) =
      (D - d⁻¹ • x.cov).block 0 0 + d • ((d⁻¹ • x).vcat (onesCol J)).cov := by
    hmat [hd.ne']
  rw [e, S.center_pivot _ _ _ (by simp) hj hd.le]

theorem center_repeat_one (B : Edges I Packet)
    (D : HMat (Unit ⊕ I)) (hj : Nat.card J = a) :
    S.center (Edges.block 0 B 0)
        (D.select (Sum.map (fun _ : J => ()) id)) =
      a.factorial * (D.ul.detP ^ a * S.center B D.reduce) := by
  let d := D.ul.diagonal ()
  let R := D.select (Sum.map (fun _ : J => ()) id)
  have e : D.ul = .scalar d := (HMat.scalar_diagonal _ _).symm
  rw [e, HMat.detP_scalar]
  by_cases hd : 0 < d
  · have he : S.center (Edges.block 0 B 0) R =
        S.center (B.block 0 0)
          (D.lr.block (D.ur.adj * (onesCol J).adj) (d • (onesCol J).cov)) := by
      apply S.center_congr (Equiv.sumComm _ _)
      · apply Edges.ext
        rintro (_|_) (_|_) <;> simp
      · unfold R
        conv => lhs; rw [← HMat.block_parts D]
        rw [HMat.select_sum_map_block, HMat.select_sumComm_block, e,
          HMat.select_id, HMat.select, HMat.scalar_push]
        simp [onesCol]
    rw [he, S.center_replicated _ _ _ hd hj,
      max_eq_left hd.le, HMat.reduce, HMat.schur, e,
      HMat.inv_scalar_of_ne_zero hd.ne', HMat.scalar_pull,
      QMat.cov_adj]
    ring
  · rw [max_eq_right (not_lt.mp hd), zero_pow (Basic.pos' S).ne', zero_mul, mul_zero]
    obtain ⟨j⟩ : Nonempty J := Finite.card_pos_iff.mp (hj.symm ▸ Basic.pos' S)
    apply S.center_eq_zero (i := .inl j)
    rw [widths_select]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hd)

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
