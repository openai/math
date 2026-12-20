module
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Pivot
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Quaternion Topology Classical


variable {G : QGroup} {a : ℕ}
variable {I J : Type}

theorem norm_sq_onesCol (I : Type) [Finite I] :
    ‖onesCol I‖ ^ 2 = (Nat.card I : ℝ) := by
  let := Fintype.ofFinite I
  rw [QMat.norm_sq_eq_sum (QMat.rows_univ _) (QMat.cols_univ _)]
  simp [Nat.card_eq_fintype_card]

namespace Foam

/-- Log budget. -/
def cap (a : ℕ) (D : HMat I) : ℝ := a * D.tr - Nat.card I

theorem cap_mono (a : ℕ) {D D' : HMat I} (h : D ≤ D') :
    cap a D ≤ cap a D' := by
  unfold cap; gcongr; exact HMat.tr_mono h

theorem cap_block [Finite I] [Finite J] (D : HMat I) (P : QMat I J) (C : HMat J) :
    cap a (D.block P C) = cap a D + cap a C := by
  rw [cap, HMat.tr_block, Nat.card_sum, Nat.cast_add, cap, cap]; ring

theorem budget_cap [Finite I] (a : ℕ) (D : HMat I) :
    budget (widths a D) = Real.exp (cap a D) := by
  let := Fintype.ofFinite I
  simp [budget_eq, widths, Finset.sum_sub_distrib, ← Finset.mul_sum, cap,
    HMat.tr_fintype, Nat.card_eq_fintype_card]

theorem budget_le [Finite I] {D : HMat I} {M : ℝ} (h : cap a D ≤ M) :
    budget (widths a D) ≤ Real.exp M := by
  rw [budget_cap]
  exact Real.exp_le_exp.mpr h

end Foam

namespace Sky

open Foam

variable (S : Sky G a) [S.CenterLaw]

theorem center_le_of_cap [Finite I] (B : Edges I Packet) {D : HMat I} {M : ℝ}
    (h : cap a D ≤ M) : S.center B D ≤ Real.exp M :=
  (S.center_le_budget B D).trans (budget_le h)

theorem secant_cov_backward [Finite I] (B : Edges I Packet)
    (D : HMat I) (x : QCol I) {s : ℝ} (hs : 0 ≤ s) :
    S.center B D - S.center B (D - s • x.cov) ∈
      Set.Icc (s * S.rate B (D - s • x.cov) x) (s * S.rate B D x) := by
  simpa using S.secant_cov B (D - s • x.cov) x hs

private theorem sparse (M b : ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ {I : Type} [Fintype I] (B : Edges I Packet)
      (D : HMat I) (x : QCol I), cap a D ≤ M → (∑ i, ‖x i ()‖) ≤ b →
      S.center B D - S.center B (D - s • x.cov) ≤
        s * S.loss B D x t + ε := by
  obtain ⟨η, hη, herr⟩ : ∃ η : ℝ, 0 < η ∧
      s * (η * Real.exp M) + Real.exp 1 * a * (η * b) * Real.exp M < ε := by
    let f (η : ℝ) := s * (η * Real.exp M) + Real.exp 1 * a * (η * b) * Real.exp M
    have h : Continuous f := by fun_prop
    have hf : f 0 < ε := by simpa [f]
    exact ((show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin).and
      ((h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually (gt_mem_nhds hf))).exists
  obtain ⟨T, hT, h⟩ := S.rate_le_loss_add b hη
  filter_upwards [eventually_ge_atTop T] with t ht
  intro I _ B D x hD hx
  let d := HMat.diag (fun i => ‖x i ()‖)
  let A := D - η • d
  have hA : A ≤ D := sub_le_self _ (smul_nonneg hη.le
    (HMat.diag_nonneg.mpr (fun _ => norm_nonneg _)))
  have hr : S.rate B A x ≤ S.loss B D x t + η * Real.exp M := by
    refine (h B A x hx).trans ?_
    rw [show A + η • d = D from sub_add_cancel ..]
    exact add_le_add (S.loss_mono_width B D x hT.le ht)
      (mul_le_mul_of_nonneg_left (budget_le ((cap_mono a hA).trans hD)) hη.le)
  have hc : S.center B A - S.center B (D - s • x.cov) ≤
      s * (S.loss B D x t + η * Real.exp M) :=
    calc
      _ ≤ S.center B A - S.center B (A - s • x.cov) :=
        sub_le_sub_left (S.center_mono _ (sub_le_sub_right hA _)) _
      _ ≤ _ := (S.secant_cov_backward B A x hs.le).2.trans
        (mul_le_mul_of_nonneg_left hr hs.le)
  have hd : S.center B D - S.center B A ≤ Real.exp 1 * a * (η * b) * Real.exp M := by
    refine (S.center_sub_le B hA).trans ?_
    rw [show D - A = η • d from sub_sub_cancel .., HMat.tr_smul, HMat.tr_diag]
    apply (mul_le_mul_of_nonneg_left (budget_le hD) _).trans
    · gcongr
    exact mul_nonneg (by positivity) (mul_nonneg hη.le
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  linarith only [hc, hd, herr]

/-- Adjoin repeated pivot of diagonal one. -/
private def framed (J : Type) [Finite J] (D : HMat I) (X : QCol I) :
    HMat (I ⊕ J) := D.block 0 0 + (X.vcat (onesCol J)).cov

private def rcol (I J : Type) [Finite J] (u : ℝ) : QCol (I ⊕ J) :=
  QMat.vcat 0 ((-u) • onesCol J)

private theorem center_frame [Finite I] [Finite J] (B : Edges I Packet)
    (D : HMat I) (X : QCol I) (hj : Nat.card J = a) :
    S.center (B.block 0 0) (framed J D X) = S.center B D * a.factorial := by
  simpa [framed] using S.center_pivot D B (X.vcat (onesCol J)) (by simp) hj zero_le_one

private theorem frame_le [Finite J] (D : HMat I) (X : QCol I)
    (u : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    framed J D X - s • (rcol I J u).cov ≤
      framed J (D - s • (u • X).cov) ((1 + s * u^2) • X) := by
  let q := s * u^2
  let P := (X.vcat (onesCol J)).cov
  let T := (X.vcat (0 : QCol J)).cov
  have e : framed J (D - s • (u • X).cov) ((1 + s * u^2) • X) =
      framed J D X - s • (rcol I J u).cov + (q • P + q^2 • T) := by
    unfold framed rcol q P T; hmat
  rw [e]
  exact le_add_of_nonneg_right (add_nonneg (smul_nonneg (by unfold q; positivity)
    (QMat.cov_nonneg _)) (smul_nonneg (sq_nonneg _) (QMat.cov_nonneg _)))

private theorem loss_frame [Finite I] [Finite J] (B : Edges I Packet)
    (D : HMat I) (X : QCol I) (hj : Nat.card J = a) (u t : ℝ) :
    S.loss (B.block 0 0) (framed J D X) (rcol I J u) (t + a * u^2) =
      (S.loss B D (u • X) t + a * u^2 * S.center B D) * a.factorial := by
  have ha : (a : ℝ) ≠ 0 := by exact_mod_cast (Basic.pos' S).ne'
  have e : S.center ((B.block 0 0).aug 0)
      ((framed J D X).aug (rcol I J u) (t/a + u^2)) =
      S.center ((B.aug 0).block 0 0)
        (framed J (D.aug (u • X) (t/a)) (X.vcat ((-u) • 1))) := by
    let w := onesCol J
    rw [show framed J (D.aug (u • X) (t/a)) (X.vcat ((-u) • 1)) =
      ((D + X.cov).aug 0 (t/a + u^2)).block
        ((X * w.adj).vcat (((-u) • w).adj)) w.cov by
      simp only [framed, HMat.aug, HMat.scalar_eq_smul, w]
      hmat]
    rw [show framed J D X = (D + X.cov).block (X * w.adj) w.cov by
      unfold framed w; hmat]
    apply S.center_congr ((Equiv.sumAssoc ..).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm ..)).trans (Equiv.sumAssoc ..).symm))
    · apply Edges.ext
      rintro ((_|_)|_) ((_|_)|_) <;> simp
    · apply HMat.ext_apply
      rintro ((_|_)|_) ((_|_)|_) <;> simp [rcol, w]
  rw [loss, loss, add_div, mul_div_cancel_left₀ _ ha, e,
    S.center_frame _ _ _ hj, S.center_frame _ _ _ hj]; ring

private theorem cap_frame [Finite I] [Finite J] {D : HMat I} {x : QCol I} {M b : ℝ}
    (hj : Nat.card J = a) (hD : cap a D ≤ M) (hx : ‖x‖ ^ 2 ≤ b) (u : ℝ) :
    cap a (framed J D (u • x)) ≤ M + a * (u^2 * b + a) - a := by
  rw [cap, framed, HMat.tr_add, HMat.tr_block, HMat.tr_zero, add_zero,
    HMat.tr_cov, QMat.norm_sq_vcat, norm_sq_onesCol, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, Nat.card_sum, hj, Nat.cast_add]
  have : cap a D + a * (u^2 * ‖x‖ ^ 2 + a) - a ≤ M + a * (u^2 * b + a) - a := by
    gcongr
  refine le_trans (le_of_eq ?_) this; rw [cap]; ring

private theorem rcol_sum [Fintype I] [Fintype J] (hj : Nat.card J = a) (u : ℝ) :
    (∑ i, ‖rcol I J u i ()‖) ≤ a * |u| := by
  simp [rcol, Fintype.sum_sum_type, norm_smul, ← hj, Nat.card_eq_fintype_card]

/-- The dimension-uniform finite-loss secant estimate. -/
theorem eventually_secant_le_loss (M b : ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ {I : Type} [Finite I] (B : Edges I Packet)
      (D : HMat I) (x : QCol I), cap a D ≤ M → ‖x‖ ^ 2 ≤ b →
      S.center B D - S.center B (D - s • x.cov) ≤ s * (S.loss B D x t + ε) := by
  obtain ⟨u, hu, herr⟩ : ∃ u : ℝ, 0 < u ∧ a * u^2 * Real.exp M < ε / 2 := by
    let f (u : ℝ) := a * u^2 * Real.exp M
    have hf : Continuous f := by fun_prop
    have hf0 : f 0 < ε / 2 := by simpa [f] using half_pos hε
    exact ((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).and
      (hf.continuousWithinAt.eventually (gt_mem_nhds hf0))).exists
  let m := M + a * (u⁻¹^2 * b + a) - a
  have happ := S.sparse m (a * |u|) hs
    (show 0 < s * (ε / 2) * a.factorial by positivity)
  have ht : Tendsto (fun t : ℝ => t + a * u^2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by positivity)) tendsto_id
  filter_upwards [ht.eventually happ] with t h
  intro I _ B D x hD hx
  let := Fintype.ofFinite I
  have hj : Nat.card (Fin a) = a := by simp
  let X := u⁻¹ • x
  have he : u • X = x := smul_inv_smul₀ hu.ne' _
  have hz := h (B.block 0 0) (framed (Fin a) D X) (rcol I (Fin a) u)
    (cap_frame hj hD hx _) (rcol_sum hj _)
  have hp := (sub_le_sub_left (S.center_mono _
    (frame_le D X u hs.le)) _).trans hz
  rw [S.loss_frame _ _ _ hj, S.center_frame _ _ _ hj, S.center_frame _ _ _ hj,
    he, ← sub_mul, ← mul_assoc s, ← add_mul] at hp
  have hc : a * u^2 * S.center B D ≤ ε / 2 :=
    le_trans (mul_le_mul_of_nonneg_left (S.center_le_of_cap B hD) (by positivity)) herr.le
  refine ((mul_le_mul_iff_left₀ (by positivity)).mp hp).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hc hs.le]

theorem eventually_rate_le_loss (M b : ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ {I : Type} [Finite I] (B : Edges I Packet)
      (D : HMat I) (x : QCol I), cap a D ≤ M → ‖x‖ ^ 2 ≤ b →
      S.rate B (D - s • x.cov) x ≤ S.loss B D x t + ε := by
  filter_upwards [S.eventually_secant_le_loss M b hs hε] with t h
  intro I _ B D x hD hx
  exact (mul_le_mul_iff_right₀ hs).mp ((S.secant_cov_backward B D x hs.le).1.trans
    (h B D x hD hx))

end Sky

end OAI.NumberTheory.BSD.RADCOM.C09
