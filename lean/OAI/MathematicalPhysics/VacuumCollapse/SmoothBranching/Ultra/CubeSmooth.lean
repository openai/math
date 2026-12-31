module

import Mathlib.Analysis.Calculus.Deriv.Pow

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubePath

/-!
# Smooth composition on cubes

Sharp `Box.osc` estimate with **Taylor factorials**. If ‖D^j f‖ ≤ M j for j up to
the cube dimension on the convex domain, then `osc(f x)` is bounded by the corresponding
Taylor majorant polynomial, with no constant term, evaluated at `osc x`. Same for
`Box.N` with a constant term. We only really need Lipschitz at top order (see
`Box.osc_le_of_axBound`).

Proof: peel off one cube direction, writing the oscillation as A (oscillation on
the base face) + B (the norm of the finite difference quotient across that axis).
Use the induction hypothesis on the derivative as we move along this axis; the
increment in the majorant integrates via FTC from A to A+B.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set
open scoped FastInstances FastInstances.Normed

/-! ### A Taylor polynomial (starting at degree one) -/

variable {M : ℕ → ℝ} {n j : ℕ}

private def poly (M : ℕ → ℝ) (n j : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (n - j), M (j + k) * t ^ k / k.factorial

private theorem poly_mono (hm : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ M k)
    (j : ℕ) {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) :
    poly M n j t ≤ poly M n j u := by
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have := hm (j + k) (by omega) (by omega)
  gcongr

private theorem poly_zero (M : ℕ → ℝ) (n j : ℕ) : poly M n j 0 = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  simp [zero_pow (Nat.ne_zero_of_lt (Finset.mem_Icc.mp hk).1)]

private theorem add_poly (M : ℕ → ℝ) (n j : ℕ) (t : ℝ) :
    M j + poly M n j t = ∑ k ∈ Finset.range (n - j + 1), M (j + k) * t ^ k / k.factorial := by
  have he : Finset.range (n - j + 1) = insert 0 (Finset.Icc 1 (n - j)) := by
    ext
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [he, Finset.sum_insert (by simp)]
  simp [poly]

private theorem poly_deriv (M : ℕ → ℝ) (hj : j < n) (t : ℝ) :
    HasDerivAt (poly M n j) (M (j + 1) + poly M n (j + 1) t) t := by
  have h : Finset.Icc 1 (n - j) = Finset.Ico 1 (n - j + 1) := by
    ext; simp
  rw [add_poly, show n - (j + 1) + 1 = n - j by omega]
  unfold poly
  simp only [h, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  apply HasDerivAt.fun_sum
  intro k hk
  rw [add_comm 1 k, show j + (k + 1) = j + 1 + k by omega]
  convert! ((hasDerivAt_pow (k + 1) t).const_mul _).div_const _ using 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### The finite difference step -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {s : Set E} {x y : Cu E} {f : E → F} {b : Box} {l : ℝ}

/-- The estimate we need for the gap between two opposite faces of a cube, in
the endpoint case (cube of dimension one, using only Lipschitz continuity). -/
private theorem gap_top (hn : n = j + 1) (hb : b.dim = 0) (hl : 0 < l)
    (h : ∀ y ∈ s, ∀ x ∈ s, ‖f y - f x‖ ≤ M n * ‖y - x‖)
    (hx : b.At (x ∈ s)) (hy : b.At (y ∈ s)) :
    b.N (f y - f x) / l ≤
      poly M n j (b.osc x + b.N (y - x) / l) - poly M n j (b.osc x) := by
  have he : b.axes = ∅ := Finset.card_eq_zero.mp hb
  rw [b.osc_empty he, b.N_empty he, b.N_empty he, poly_zero, sub_zero, zero_add]
  subst n
  have hu (t) : poly M (j + 1) j t = M (j + 1) * t := by simp [poly]
  rw [hu, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hl.le
  exact h _ (hy.vertex (Finset.empty_subset _)) _ (hx.vertex (Finset.empty_subset _))

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Estimate for the finite difference, given a majorant on the derivative. -/
private theorem gap (hj : j < n) (hm : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ M k)
    (hl : 0 < l) (hle : l ≤ 1) (cv : Convex ℝ s) {g : E → E →L[ℝ] F}
    (hd : ∀ z ∈ s, HasFDerivWithinAt f (g z) s z)
    (h : ∀ z : Cu E, b.At (z ∈ s) →
      b.N (g z) ≤ M (j + 1) + poly M n (j + 1) (b.osc z))
    (hx : b.At (x ∈ s)) (hy : b.At (y ∈ s)) :
    b.N (f y - f x) / l ≤
      poly M n j (b.osc x + b.N (y - x) / l) - poly M n j (b.osc x) := by
  let A := b.osc x
  let B := b.N (y - x) / l
  let w (t : ℝ) := A + t * B
  let p : Cu (ℝ → E) := AffineMap.lineMap x y
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : b.At (p t ∈ s) :=
    fun _ i => cv.lineMap_mem (hx i) (hy i) ht
  let W (t : ℝ) := poly M n j (w t) * l
  let W' (t : ℝ) := (M (j + 1) + poly M n (j + 1) (w t)) * b.N (y - x)

  apply (div_le_iff₀ hl).mpr
  suffices b.N (f (p 1) - f (p 0)) ≤ W 1 - W 0 by
    rw [sub_mul]
    simpa [p, W, w] using this
  refine b.N_sub_le_of_deriv (f := f ∘ p) (f' := fun t => g (p t) (y - x))
    (B' := W') zero_le_one ?_ ?_ ?_
  · intro t ht c hc
    exact (hd _ (hp t ht hc)).comp_hasDerivWithinAt t
      AffineMap.hasDerivAt_lineMap.hasDerivWithinAt (fun r hr => hp r hr hc)
  · intro t _
    have hw : HasDerivAt w B t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const B).const_add A
    have hg := (((poly_deriv M hj _).comp t hw).mul_const l)
    rw [mul_assoc, show B * l = _ from div_mul_cancel₀ _ hl.ne'] at hg
    exact hg.hasDerivWithinAt
  · intro t ht
    have hw : b.osc (p t) ≤ w t := by
      change b.osc (t • (y - x) + x) ≤ _
      refine (b.osc_add_le ..).trans ?_
      rw [b.osc_const_smul, Real.norm_of_nonneg ht.1, add_comm]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ht.1)
      exact (b.osc_le_N _).trans (le_div_self (b.N_nonneg _) hl hle)
    exact (b.N_clm_apply_le ..).trans <| mul_le_mul_of_nonneg_right
      ((h _ (hp t ht)).trans (add_le_add le_rfl (poly_mono hm _ (b.osc_nonneg _) hw)))
      (b.N_nonneg _)

/-! ### Induction -/

private theorem osc_ind {t : Set E} (cv : Convex ℝ s) (hst : s ⊆ t)
    (hm : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ M k)
    (hn : ∀ j, 1 ≤ j → j < n → ∀ z ∈ s, ‖iteratedFDerivWithin ℝ j f t z‖ ≤ M j)
    (hd : ∀ j, j + 1 < n → ∀ z ∈ s,
      DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ j f t) t z)
    (hl : ∀ j, n = j + 1 → ∀ y ∈ s, ∀ x ∈ s,
      ‖iteratedFDerivWithin ℝ j f t y - iteratedFDerivWithin ℝ j f t x‖ ≤ M n * ‖y - x‖)
    (hb : b.dim ≤ n) (hx : b.At (x ∈ s)) :
    b.osc (f x) ≤ ∑ j ∈ Finset.Icc 1 n, M j * b.osc x ^ j / j.factorial := by
  suffices h : ∀ j, j + b.dim ≤ n →
      b.osc (iteratedFDerivWithin ℝ j f t x) ≤ poly M n j (b.osc x) by
    let e := continuousMultilinearCurryFin0 ℝ E F
    have := (b.osc_map_le' e (fun z => (e.norm_map z).le) _).trans (h 0 (by omega))
    simpa [e, iteratedFDerivWithin_zero_eq_comp, poly] using this
  clear hb
  induction b using (measure Box.dim).wf.induction generalizing x with
  | h b ih =>
    intro j hj
    rcases b.axes.eq_empty_or_nonempty with he | ⟨i, hi⟩
    · rw [b.osc_empty he, b.osc_empty he, poly_zero]

    let c := b.erase i
    have hc : c.dim < b.dim := b.dim_erase_lt hi
    obtain ⟨hxc, hyc⟩ : c.At (x ∈ s) ∧ c.At (cshift {i} x ∈ s) := (onCube_erase hi).mp hx
    -- Peel the cube. The base is controlled directly by induction, so
    -- we have to pay for the difference by an increment of the majorant.
    rw [b.osc_peel hi, b.osc_peel hi]
    refine (add_le_add (ih c hc hxc j (by omega)) le_rfl).trans ?_
    rw [add_comm, ← le_sub_iff_add_le]
    rcases eq_or_lt_of_le (show j + 1 ≤ n by omega) with he | he
    · exact gap_top (b := c) (f := iteratedFDerivWithin ℝ j f t)
        (x := x) (y := cshift {i} x) he.symm (by omega) (b.pos i) (hl j he.symm) hxc hyc
    refine gap (b := c) (f := iteratedFDerivWithin ℝ j f t)
      (x := x) (y := cshift {i} x) (by omega) hm (b.pos i) (b.le_one i) cv
      (fun _ hz => (hd j he _ hz).hasFDerivWithinAt.mono hst) ?_ hxc hyc
    intro z hz
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
    have hf := c.N_map_le' e (fun v => (e.norm_map v).le)
      (iteratedFDerivWithin ℝ (j + 1) f t z)
    have ha : c.N (fderivWithin ℝ (iteratedFDerivWithin ℝ j f t) t z) ≤
        c.N (iteratedFDerivWithin ℝ (j + 1) f t z) := by
      simpa only [iteratedFDerivWithin_succ_eq_comp_left, e,
        Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using hf
    refine ha.trans ?_
    rw [c.N_eq]
    exact add_le_add (hn _ (by omega) he _ (hz.vertex (Finset.empty_subset _)))
      (ih c hc hz (j + 1) (by omega))

/-! ### Results -/

namespace Box

variable (b)

/-- A cube oscillation estimate with sharp Taylor coefficients. -/
theorem osc_le_of_contDiffWithinAt {t : Set E}
    (hs : Convex ℝ s) (hst : s ⊆ t) (hu : UniqueDiffOn ℝ t)
    (hf : ∀ z ∈ s, ContDiffWithinAt ℝ b.dim f t z)
    (hm : ∀ j, 1 ≤ j → j ≤ b.dim → ∀ z ∈ s, ‖iteratedFDerivWithin ℝ j f t z‖ ≤ M j)
    (hx : b.At (x ∈ s)) :
    b.osc (f x) ≤ ∑ j ∈ Finset.Icc 1 b.dim, M j * b.osc x ^ j / j.factorial := by
  have hd (j : ℕ) (hj : j < b.dim) (z) (hz : z ∈ s) :
      DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ j f t) t z :=
    (hf z hz).differentiableWithinAt_iteratedFDerivWithin (by exact_mod_cast hj)
      (by rwa [insert_eq_of_mem (hst hz)])
  refine osc_ind hs hst (fun j hj h => (norm_nonneg _).trans
    (hm j hj h _ (hx.vertex (Finset.empty_subset _))))
    (fun j hj h => hm j hj h.le)
    (fun j h => hd j (Nat.lt_of_succ_lt h)) ?_ le_rfl hx
  intro j he y hy z hz
  have hj : j < b.dim := he.ge
  refine hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => (hd j hj w hw).hasFDerivWithinAt.mono hst) ?_ hz hy
  intro w hw
  have := hm (j + 1) (Nat.succ_pos j) hj w hw
  rw [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply,
    LinearIsometryEquiv.norm_map, ← he] at this
  exact this

theorem osc_le_of_contDiffOn
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ b.dim f s)
    (hm : ∀ j, 1 ≤ j → j ≤ b.dim → ∀ z ∈ s, ‖iteratedFDerivWithin ℝ j f s z‖ ≤ M j)
    (hx : b.At (x ∈ s)) :
    b.osc (f x) ≤ ∑ j ∈ Finset.Icc 1 b.dim, M j * b.osc x ^ j / j.factorial :=
  b.osc_le_of_contDiffWithinAt hs (Subset.refl s) hu hf hm hx

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem N_from_osc
    (h : b.osc (f x) ≤ ∑ j ∈ Finset.Icc 1 b.dim, M j * b.osc x ^ j / j.factorial)
    (h0 : ‖f (vertex ∅ x)‖ ≤ M 0) :
    b.N (f x) ≤ ∑ j ∈ Finset.range (b.dim + 1), M j * b.osc x ^ j / j.factorial := by
  rw [b.N_eq]
  refine (add_le_add h0 h).trans_eq ?_
  simpa only [poly, Nat.sub_zero, zero_add] using add_poly M b.dim 0 (b.osc x)

/-- A cube norm estimate with sharp Taylor coefficients. -/
theorem N_le_of_contDiffWithinAt {t : Set E}
    (hs : Convex ℝ s) (hst : s ⊆ t) (hu : UniqueDiffOn ℝ t)
    (hf : ∀ z ∈ s, ContDiffWithinAt ℝ b.dim f t z)
    (hm : ∀ j ≤ b.dim, ∀ z ∈ s, ‖iteratedFDerivWithin ℝ j f t z‖ ≤ M j)
    (hx : b.At (x ∈ s)) :
    b.N (f x) ≤ ∑ j ∈ Finset.range (b.dim + 1), M j * b.osc x ^ j / j.factorial := by
  refine b.N_from_osc (b.osc_le_of_contDiffWithinAt hs hst hu hf (fun j _ => hm j) hx) ?_
  simpa using hm 0 (Nat.zero_le _) (vertex ∅ x) (hx.vertex (Finset.empty_subset _))

theorem N_le_of_contDiffOn
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ b.dim f s)
    (hm : ∀ j ≤ b.dim, ∀ z ∈ s, ‖iteratedFDerivWithin ℝ j f s z‖ ≤ M j)
    (hx : b.At (x ∈ s)) :
    b.N (f x) ≤ ∑ j ∈ Finset.range (b.dim + 1), M j * b.osc x ^ j / j.factorial :=
  b.N_le_of_contDiffWithinAt hs (Subset.refl s) hu hf hm hx

theorem osc_le_of_contDiffAt
    (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, ContDiffAt ℝ b.dim f z)
    (hm : ∀ j, 1 ≤ j → j ≤ b.dim → ∀ z ∈ s, ‖iteratedFDeriv ℝ j f z‖ ≤ M j)
    (hx : b.At (x ∈ s)) :
    b.osc (f x) ≤ ∑ j ∈ Finset.Icc 1 b.dim, M j * b.osc x ^ j / j.factorial := by
  refine b.osc_le_of_contDiffWithinAt hs (subset_univ _) uniqueDiffOn_univ ?_ ?_ hx
  · exact fun z hz => (hf z hz).contDiffWithinAt
  · simpa only [iteratedFDerivWithin_univ] using hm

theorem N_le_of_contDiffAt
    (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, ContDiffAt ℝ b.dim f z)
    (hm : ∀ j ≤ b.dim, ∀ z ∈ s, ‖iteratedFDeriv ℝ j f z‖ ≤ M j)
    (hx : b.At (x ∈ s)) :
    b.N (f x) ≤ ∑ j ∈ Finset.range (b.dim + 1), M j * b.osc x ^ j / j.factorial := by
  refine b.N_le_of_contDiffWithinAt hs (subset_univ _) uniqueDiffOn_univ ?_ ?_ hx
  · exact fun z hz => (hf z hz).contDiffWithinAt
  · simpa only [iteratedFDerivWithin_univ] using hm

variable [CompleteSpace F] {r η : ℝ}

/-- Affine cube bounds (even at tiny mesh) imply general cube bounds. -/
theorem osc_le_of_axBound
    (hs : Convex ℝ s) (hu : CubeDomain s)
    (hr : 0 < r) (hη : 0 < η)
    (hf : AxBound b.dim s r η M f)
    (hx : b.At (x ∈ s)) :
    b.osc (f x) ≤ ∑ j ∈ Finset.Icc 1 b.dim, (M j / r ^ j) * b.osc x ^ j / j.factorial := by
  refine osc_ind (M := fun j => M j / r ^ j) hs (Subset.refl s) ?_
    (fun _ _ hj _ hz => hf.deriv_le hr hη hu hj hz) ?_ ?_ le_rfl hx
  · exact fun _ _ hj => div_nonneg (hf.nonneg hr.le hη
      ⟨_, hx.vertex (Finset.empty_subset _)⟩ hj) (pow_nonneg hr.le _)
  · exact fun j hj => (hf.contDiffOn hr hη hu hj).differentiableOn_iteratedFDerivWithin
      (by exact_mod_cast Nat.lt_succ_self j) hu.uniqueDiffOn
  · intro j he y hy z hz
    have hd := hf.iter hr hη hu (show j < b.dim from he.ge)
    have := hd.norm_sub_le_convex hr hη hs (by omega) hy hz
    rw [add_comm 1 j, div_div] at this
    rwa [he, pow_succ]

theorem N_le_of_axBound
    (hs : Convex ℝ s) (hu : CubeDomain s)
    (hr : 0 < r) (hη : 0 < η)
    (hf : AxBound b.dim s r η M f)
    (hx : b.At (x ∈ s)) :
    b.N (f x) ≤ ∑ j ∈ Finset.range (b.dim + 1), (M j / r ^ j) * b.osc x ^ j / j.factorial := by
  refine b.N_from_osc (M := fun j => M j / r ^ j)
    (b.osc_le_of_axBound hs hu hr hη hf hx) ?_
  rw [pow_zero, div_one]
  exact hf.norm_le hη.le (hx.vertex (Finset.empty_subset _))

end Box

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
