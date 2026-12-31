module

public import OAI.NumberTheory.Langlands.EulerData.ZetaReg.Series

/-!
# Shifting a regularized sequence

Regularization for sequences `x` (with multiplicities). We encode a
continued spectral zeta function as `g(u)/(u-1)` for entire `g`, so that
`g(1)` and `g'(1)` are the residue and finite part at one. `det g` is the
exponential of minus the derivative of this zeta function at zero.

The key lemma is `SequenceHyp.shift`: suppose the sequence is in the closed
right half-plane, avoids zero, has exponent of convergence at most one, and
has such regularization `g`. Then after a shift `w`, still avoiding zero,
there is again such a regularization; moreover the value at zero of the
zeta function and the determinant change by explicit formulas. The proof
uses the binomial tail as in P3. We use principal powers after shifting, including for finitely
many terms that might leave the principal branch domain. If the shift
also varies (holomorphically on some domain, away from the branch cut),
we get a family of numerators (`shiftNum`) jointly holomorphic in the
power variable and shift.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Set Filter Complex
open scoped Topology ComplexConjugate

namespace ZetaReg

open Canonical

variable {ι : Type}

variable {m : ι → ℕ} {x : ι → ℂ}

def zeta (g : ℂ → ℂ) (u : ℂ) : ℂ := g u / (u-1)

/-- Regularized spectral zeta, encoded by its numerator `g`. -/
structure HasZeta (m : ι → ℕ) (x : ι → ℂ) (g : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ g
  hasSum (u : ℂ) (hu : 1 < u.re) :
    HasSum (fun i ↦ m i * x i ^ (-u)) (zeta g u)

def det (g : ℂ → ℂ) : ℂ := exp (-deriv (zeta g) 0)

variable {g : ℂ → ℂ} {w : ℂ}

lemma diff_zeta_zero (hg : Differentiable ℂ g) : DifferentiableAt ℂ (zeta g) 0 :=
  (hg 0).div (differentiableAt_id.sub_const _) (by norm_num)

lemma one_sub_ne {u : ℂ} (hu : 1 < u.re) : u - 1 ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  simp at hu

lemma HasZeta.unique (hg : HasZeta m x g) {f : ℂ → ℂ} (hf : HasZeta m x f) : g = f := by
  have e : g =ᶠ[𝓝 2] f := by
    filter_upwards [((isOpen_lt continuous_const continuous_re).mem_nhds
      (show 1 < (2:ℂ).re by norm_num))] with u hu
    exact (div_left_inj' (one_sub_ne hu)).mp ((hg.hasSum u hu).unique (hf.hasSum u hu))
  exact AnalyticOnNhd.eq_of_eventuallyEq
    (fun _ _ ↦ hg.diff.analyticAt _) (fun _ _ ↦ hf.diff.analyticAt _) e

-- `corr` is the j=k+1 coefficient times the respective power of the shift,
-- with the apparent zeta pole canceled explicitly.
private def corr (g : ℂ → ℂ) (w : ℂ) (k : ℕ) (u : ℂ) : ℂ :=
  -(Ring.choose (-u) k * w^(k+1) / (k+1) * g (u+(k+1)))

private def stage (m : ι → ℕ) (x : ι → ℂ) (g : ℂ → ℂ) (w : ℂ) (k : ℕ) (u : ℂ) : ℂ :=
  g u + (u-1) * (remSum m x w (k+1) u + ∑ j ∈ Finset.range k, corr g w j u)

private lemma stage_succ (h : SequenceHyp m x) (hg : HasZeta m x g)
    (hne : ∀ i, m i ≠ 0 → x i + w ≠ 0)
    (k : ℕ) {u : ℂ} (hu : 1 < u.re + (k+1)) :
    stage m x g w (k+1) u = stage m x g w k u := by
  have huz : 1 < (u + (k+1)).re := by simpa using hu
  have hc : corr g w k u = Ring.choose (-u) (k+1) * w^(k+1) * zeta g (u+(k+1)) := by
    rw [corr, choose_succ, zeta]
    have := one_sub_ne huz
    field_simp
    ring
  have hr (j : ℕ) (hj : 1 < u.re + j) :
      HasSum (fun i ↦ m i * rem j (x i) w u) (remSum m x w j u) :=
    (h.series_rem (a := fun _ ↦ w) hne (fun _ _ ↦ le_rfl) hj).hasSum
  have hs : remSum m x w (k+1+1) u + corr g w k u = remSum m x w (k+1) u := by
    rw [hc]
    refine HasSum.unique ?_ (hr _ (by simpa using hu))
    refine ((hr _ (by push_cast; linarith)).add
      ((hg.hasSum _ huz).mul_left _)).congr_fun (fun i ↦ ?_)
    rw [rem, rem, Finset.sum_range_succ _ (k+1), Nat.cast_add, Nat.cast_one]
    ring
  rw [stage, stage, Finset.sum_range_succ, ← hs]
  ring

private lemma high (u : ℂ) : ∃ k : ℕ, 1 < u.re + (k+1 : ℕ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-u.re)
  exact ⟨k, by push_cast; linarith⟩

/-- Zeta numerator for a shifted sequence via binomial expansion to
sufficient order. -/
@[no_expose] def shiftNum (m : ι → ℕ) (x : ι → ℂ) (g : ℂ → ℂ) (w u : ℂ) : ℂ :=
  stage m x g w (high u).choose u

namespace SequenceHyp

variable (h : SequenceHyp m x) (hg : HasZeta m x g)

include h hg

private lemma shiftNum_eq (hne : ∀ i, m i ≠ 0 → x i + w ≠ 0)
    (u : ℂ) (k : ℕ) (hu : 1 < u.re + (k+1 : ℕ)) :
    shiftNum m x g w u = stage m x g w k u := by
  rw [shiftNum]
  have step (i : ℕ) (hi : 1 < u.re + (i+1 : ℕ)) (j : ℕ) (hj : i ≤ j) :
      stage m x g w j u = stage m x g w i u := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      refine (stage_succ h hg hne j ?_).trans ih
      push_cast at hi
      exact hi.trans_le (by gcongr)
  rcases le_total (high u).choose k with hk'|hk'
  · exact (step _ (high u).choose_spec k hk').symm
  exact step k hu _ hk'

lemma shiftNum_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u a : E → ℂ} {t : E} (hd : ∀ᶠ y in 𝓝 t, ShiftFamily m x u a y) :
    DifferentiableAt ℂ (fun y ↦ shiftNum m x g (a y) (u y)) t := by
  obtain ⟨k, hk⟩ := high (u t)
  have du := hd.self_of_nhds.diff_u
  have ee : (fun y ↦ shiftNum m x g (a y) (u y)) =ᶠ[𝓝 t]
      fun y ↦ stage m x g (a y) k (u y) := by
    filter_upwards [hd, du.continuousAt.eventually
      ((isOpen_lt continuous_const (continuous_re.add continuous_const)).eventually_mem hk)]
      with y hy hk'
    exact h.shiftNum_eq hg hy.ne _ _ hk'
  have hc (j : ℕ) : DifferentiableAt ℂ (fun y ↦ corr g (a y) j (u y)) t := by
    unfold corr
    simp_rw [div_eq_mul_inv]
    exact (((((diff_choose j _).comp t du.neg).mul (hd.self_of_nhds.diff_w.pow _)).mul_const _).mul
      ((hg.diff _).comp t (du.add_const _))).neg
  have hr := (h.rem_shift hd hk).fderiv_sum.1
  refine DifferentiableAt.congr_of_eventuallyEq ?_ ee
  exact ((hg.diff _).comp t du).add ((du.sub_const _).mul
    (hr.add (DifferentiableAt.fun_sum (fun j _ ↦ hc j))))

private lemma shiftNum_zeta (hne : ∀ i, m i ≠ 0 → x i + w ≠ 0) :
    HasZeta m (fun i ↦ x i + w) (shiftNum m x g w) := by
  refine ⟨fun u ↦ h.shiftNum_diff hg (u := id) (a := fun _ ↦ w)
    (Eventually.of_forall fun _ ↦ ⟨differentiableAt_id, differentiableAt_const _,
      hne, fun _ _ ↦ differentiableAt_const _⟩), fun u hu ↦ ?_⟩
  have hu' : 1 < u.re + (0+1 : ℕ) := by push_cast; linarith
  have hr := (h.series_rem (a := fun _ ↦ w) hne (fun _ _ ↦ le_rfl) hu').hasSum
  have he : zeta (shiftNum m x g w) u = zeta g u + remSum m x w (0+1) u := by
    rw [zeta, zeta, h.shiftNum_eq hg hne u 0 hu', stage, Finset.range_zero, Finset.sum_empty,
      add_zero, add_div, mul_div_cancel_left₀ _ (one_sub_ne hu)]
  rw [he]
  refine ((hg.hasSum _ hu).add hr).congr_fun (fun i ↦ ?_)
  simp [rem]
  ring

/-- Shifting a spectral sequence by a constant. The residue is unchanged;
the zeta value at zero is affine-linear, and the determinant varies by
a genus-one product and an exponential in the finite part at one. -/
lemma shift (hne : ∀ i, m i ≠ 0 → x i + w ≠ 0) :
    let f := shiftNum m x g w
    HasZeta m (fun i ↦ x i + w) f ∧
      f 1 = g 1 ∧
      zeta f 0 = zeta g 0 - w * g 1 ∧
      det f = det g * exp (w * deriv g 1) * canon m x (-w) := by
  intro f
  have he (u) := h.shiftNum_eq hg hne u
  change ∀ u k, _ → f u = _ at he
  have ee : zeta f =ᶠ[𝓝 0]
      (fun u ↦ zeta g u - w * g (u + 1) + remSum m x w 2 u) := by
    have hu : 1 < (0 : ℂ).re + (1+1 : ℕ) := by norm_num
    filter_upwards [((isOpen_lt continuous_const (continuous_re.add continuous_const)).mem_nhds
      hu), eventually_ne_nhds zero_ne_one] with u hu hu'
    rw [zeta, zeta, he u 1 hu, stage, add_div,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hu')]
    simp [corr]
    ring
  refine ⟨h.shiftNum_zeta hg hne, ?_, ?_, ?_⟩
  · rw [he 1 0 (by norm_num), stage]
    simp
  · simpa [remSum, rem_two_zero] using ee.self_of_nhds
  · have hd : deriv (zeta f) 0 =
        deriv (zeta g) 0 - w * deriv g 1 + deriv (remSum m x w 2) 0 := by
      have hr : DifferentiableAt ℂ (remSum m x w 2) 0 :=
        (h.series_rem (a := fun _ ↦ w) hne (fun _ _ ↦ le_rfl) (by norm_num)).analytic.differentiableAt
      rw [ee.deriv_eq, deriv_fun_add _ hr, deriv_fun_sub (diff_zeta_zero hg.diff),
        deriv_const_mul_field, deriv_comp_add_const, zero_add]
      · exact (((hg.diff.comp (differentiable_id.add_const 1)) _).const_mul _)
      · exact (diff_zeta_zero hg.diff).sub
          (((hg.diff.comp (differentiable_id.add_const 1)) _).const_mul _)
    rw [det, det, hd, neg_add, neg_sub', sub_neg_eq_add, exp_add, exp_add, h.exp_deriv_remSum hne]

end SequenceHyp
end ZetaReg
end OAI.NumberTheory.Langlands.EulerData
