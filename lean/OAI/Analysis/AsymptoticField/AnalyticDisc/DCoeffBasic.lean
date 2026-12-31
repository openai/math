module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscBasic

/-!
# Taylor coefficients on open discs

The shift is just division after removing the constant. On bounded discs
it preserves the bound, so gives precise control of all disc coefficients
and errors of truncation. We include diagonal-polarization in two disc
variables, needed for play interpolation in the tail.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace AnalyticDisc

open Filter Topology
open scoped FastNormed

variable {K E F : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
  {f g : K → E} {x a : K} {A B C : ℝ} {n : ℕ}

attribute [simp] dcoeff_zero

theorem dcoeff_one (f : K → E) : dcoeff f 1 = deriv f 0 := dslope_same _ _

private theorem small_zero : ‖(0 : K)‖ < 1 := by simp

private theorem small_eventually : ∀ᶠ x : K in 𝓝 0, ‖x‖ < 1 :=
  continuousAt_id.norm.eventually (gt_mem_nhds small_zero)

theorem dcoeff_eq_of_eventuallyEq (h : f =ᶠ[𝓝 0] g) (n : ℕ) : dcoeff f n = dcoeff g n := by
  induction n generalizing f g with
  | zero => exact h.eq_of_nhds
  | succ n ih =>
    rw [dcoeff_succ, dcoeff_succ]
    refine ih (h.mono fun x e => ?_)
    rcases eq_or_ne x 0 with rfl | ne
    · rw [dslope_same, dslope_same, h.deriv_eq]
    · rw [← smul_right_inj ne, smul_dslope_zero, smul_dslope_zero, e, h.eq_of_nhds]

theorem dcoeff_congr (h : ∀ x, ‖x‖ < 1 → f x = g x) (n : ℕ) : dcoeff f n = dcoeff g n :=
  dcoeff_eq_of_eventuallyEq (small_eventually.mono h) n

theorem dcoeff_const (e : E) (n : ℕ) :
    dcoeff (fun _ : K => e) n = if n = 0 then e else 0 := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    have h : dslope (fun _ : K => e) 0 = fun _ => 0 := by
      funext x
      rcases eq_or_ne x 0 with rfl | ne
      · rw [dslope_same, deriv_const]
      · rw [← smul_right_inj ne, smul_dslope_zero, sub_self, smul_zero]
    rw [dcoeff_succ, h, ih, ite_self, ite_eq_right (Nat.succ_ne_zero n)]

theorem dcoeff_zero_fn (n : ℕ) : dcoeff (fun _ : K => (0 : E)) n = 0 := by
  rw [dcoeff_const, ite_self]

theorem dcoeff_const_smul (f : K → E) (a : K) (n : ℕ) :
    dcoeff (fun x => a • f x) n = a • dcoeff f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have e : dslope (fun x => a • f x) 0 = fun x => a • dslope f 0 x := by
      funext x
      obtain rfl | hx := eq_or_ne x 0
      · rw [dslope_same, dslope_same, deriv_fun_const_smul_field]
      · rw [← smul_right_inj hx, smul_dslope_zero, smul_comm x, smul_dslope_zero, smul_sub]
    rw [dcoeff_succ, e, ih, dcoeff_succ]

theorem dcoeff_neg (f : K → E) (n : ℕ) :
    dcoeff (fun x => -f x) n = -dcoeff f n := by
  simpa only [neg_one_smul] using dcoeff_const_smul f (-1) n

theorem dcoeff_scale_any (f : K → E) (a : K) (n : ℕ) :
    dcoeff (fun x => f (a * x)) n = a ^ n • dcoeff f n := by
  induction n generalizing f with
  | zero => rw [dcoeff_zero, mul_zero, dcoeff_zero, pow_zero, one_smul]
  | succ n ih =>
    have e : dslope (fun z => f (a * z)) 0 = fun x => a • dslope f 0 (a * x) :=
      funext fun x => by rw [dslope_rescale, mul_zero]
    rw [dcoeff_succ, e, dcoeff_const_smul, ih, dcoeff_succ, pow_succ', mul_smul]

namespace BDisc

theorem monomial (m : ℕ) {v : E} (hv : ‖v‖ ≤ A) : BDisc (fun x : K => x ^ m • v) A := by
  induction m with
  | zero => simp only [pow_zero, one_smul]; exact (const v).weaken hv
  | succ m ih =>
    simp only [pow_succ', mul_smul]
    simpa only [one_mul] using BDisc.id.smul ih

theorem scale (hf : BDisc f A) (ha : ‖a‖ ≤ 1) : BDisc (fun x => f (a * x)) A := by
  have h x (hx : ‖x‖ < 1) : ‖a * x‖ < 1 := mul_comm x a ▸ norm_rescale hx ha
  refine ⟨fun {r} hr => ?_, fun hx => hf.norm_le (h _ hx)⟩
  simpa only [mul_assoc] using hf.tate (h _ hr)

variable [IsUltrametricDist K] [IsUltrametricDist E]
variable [NormSurj K] [InfResidue K] [CompleteSpace E]

theorem continuousAt_zero (hf : BDisc f A) : ContinuousAt f 0 :=
  (hf.differentiableAt small_zero).continuousAt

theorem dcoeff_step (hf : BDisc f A) (hg : BDisc g B)
    (h : ∀ x, ‖x‖ < 1 → f x - f 0 = x • g x) (n : ℕ) :
    dcoeff f (n + 1) = dcoeff g n := by
  rw [dcoeff_succ]
  apply dcoeff_eq_of_eventuallyEq
  rw [← hf.dslope_zero.continuousAt_zero.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hg.continuousAt_zero]
  filter_upwards [small_eventually.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with x hx (hne : x ≠ 0)
  rw [← smul_right_inj hne, smul_dslope_zero, h _ hx]

theorem dcoeff_id_smul (hf : BDisc f A) (n : ℕ) :
    dcoeff (fun x => x • f x) (n + 1) = dcoeff f n :=
  (BDisc.id.smul hf).dcoeff_step hf (fun _ _ => by rw [zero_smul, sub_zero]) n

theorem dcoeff_add (hf : BDisc f A) (hg : BDisc g B) (n : ℕ) :
    dcoeff (fun x => f x + g x) n = dcoeff f n + dcoeff g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [(hf.add hg).dcoeff_step (hf.dslope_zero.add hg.dslope_zero),
      ih hf.dslope_zero hg.dslope_zero, dcoeff_succ, dcoeff_succ]
    intro x _
    rw [smul_add, smul_dslope_zero, smul_dslope_zero, add_sub_add_comm]

theorem dcoeff_map [NormedAddCommGroup F] [NormedSpace K F] (hf : BDisc f A)
    (L : E →L[K] F) (n : ℕ) : dcoeff (fun x => L (f x)) n = L (dcoeff f n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h : dslope (fun x => L (f x)) 0 = fun x => L (dslope f 0 x) :=
      funext fun x => L.dslope_comp f _ x (fun _ => hf.differentiableAt small_zero)
    rw [dcoeff_succ, h, ih hf.dslope_zero, dcoeff_succ]

theorem dcoeff_sub (hf : BDisc f A) (hg : BDisc g B) (n : ℕ) :
    dcoeff (fun x => f x - g x) n = dcoeff f n - dcoeff g n := by
  simp only [sub_eq_add_neg, hf.dcoeff_add hg.neg, dcoeff_neg]

/-! ### Sharp truncation on discs -/

theorem norm_le_of_dcoeff_eq_zero (hf : BDisc f A) (h : ∀ i < n, dcoeff f i = 0)
    (hx : ‖x‖ < 1) : ‖f x‖ ≤ ‖x‖ ^ n * A := by
  have e : ∑ i ∈ Finset.range n, x ^ i • dcoeff f i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range.mp hi), smul_zero]
  simpa only [e, sub_zero] using hf.remainder_le n hx

theorem dcoeff_eq_zero_of_eventually (hf : BDisc f A)
    (h : ∀ᶠ x in 𝓝[≠] 0, ‖f x‖ ≤ ‖x‖ ^ n * C) :
    ∀ i < n, dcoeff f i = 0 := by
  induction n generalizing f with
  | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    have e : f 0 = 0 := by
      have hc : ContinuousAt (fun x : K => ‖x‖ ^ (n + 1) * C) 0 :=
        (continuousAt_id.norm.pow _).mul continuousAt_const
      have H := le_of_tendsto_of_tendsto
        (hf.continuousAt_zero.norm.tendsto.mono_left nhdsWithin_le_nhds)
        (hc.tendsto.mono_left nhdsWithin_le_nhds) h
      simpa using H
    intro i hi
    cases i with
    | zero => exact e
    | succ i =>
      rw [dcoeff_succ]
      refine ih hf.dslope_zero ?_ i (Nat.lt_of_succ_lt_succ hi)
      refine (h.and self_mem_nhdsWithin).mono fun x hx => ?_
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (show x ≠ 0 from hx.2))
      rw [← norm_smul, smul_dslope_zero, e, sub_zero, ← mul_assoc, ← pow_succ']
      exact hx.1

theorem dcoeff_eq_zero_of_le (hf : BDisc f A)
    (h : ∀ x, ‖x‖ < 1 → ‖f x‖ ≤ ‖x‖ ^ n * C) :
    ∀ i < n, dcoeff f i = 0 :=
  hf.dcoeff_eq_zero_of_eventually ((small_eventually.mono h).filter_mono nhdsWithin_le_nhds)

theorem dcoeff_eq_of_le (hf : BDisc f A) (hg : BDisc g B)
    (h : ∀ x, ‖x‖ < 1 → ‖f x - g x‖ ≤ ‖x‖ ^ n * C) :
    ∀ i < n, dcoeff f i = dcoeff g i := by
  intro i hi
  rw [← sub_eq_zero, ← hf.dcoeff_sub hg]
  exact (hf.sub hg).dcoeff_eq_zero_of_le h i hi

theorem norm_sub_le_of_dcoeff_eq (hf : BDisc f A) (hg : BDisc g A)
    (h : ∀ i < n, dcoeff f i = dcoeff g i) (hx : ‖x‖ < 1) :
    ‖f x - g x‖ ≤ ‖x‖ ^ n * A :=
  (hf.sub_same hg).norm_le_of_dcoeff_eq_zero
    (fun i hi => by rw [hf.dcoeff_sub hg]; exact sub_eq_zero.mpr (h i hi)) hx

theorem tendsto_trunc (hf : BDisc f A) (hx : ‖x‖ < 1) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, x ^ i • dcoeff f i) atTop (𝓝 (f x)) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx).mul_const A
  rw [zero_mul] at h
  exact squeeze_norm_sub h (fun n => hf.remainder_le n hx)

theorem eq_of_dcoeff_eq (hf : BDisc f A) (hg : BDisc g B)
    (h : ∀ i, dcoeff f i = dcoeff g i) (hx : ‖x‖ < 1) :
    f x = g x := by
  refine tendsto_nhds_unique (hf.tendsto_trunc hx) ?_
  simpa only [h] using hg.tendsto_trunc hx

/-! ### Polynomial discs -/

theorem dcoeff_sum {ι : Type*} {s : Finset ι} {p : ι → K → E}
    (h : ∀ i ∈ s, BDisc (p i) A) (n : ℕ) :
    dcoeff (fun x => ∑ i ∈ s, p i x) n = ∑ i ∈ s, dcoeff (p i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, dcoeff_zero_fn]
  | @insert i s hi ih =>
    have hip := h i (Finset.mem_insert_self ..)
    have hs := fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [hip.dcoeff_add (sum hip.nonneg hs), ih hs]

theorem dcoeff_monomial (m : ℕ) (v : E) (n : ℕ) :
    dcoeff (fun x : K => x ^ m • v) n = if n = m then v else 0 := by
  induction m generalizing n with
  | zero => simp only [pow_zero, one_smul, dcoeff_const]
  | succ m ih =>
    simp only [pow_succ', mul_smul]
    cases n with
    | zero => rw [dcoeff_zero, zero_smul, ite_eq_right (Nat.succ_ne_zero _).symm]
    | succ n =>
      rw [(monomial _ le_rfl).dcoeff_id_smul, ih]
      simp only [Nat.add_right_cancel_iff]

theorem dcoeff_poly (v : ℕ → E) (n m : ℕ) :
    dcoeff (fun x : K => ∑ i ∈ Finset.range n, x ^ i • v i) m =
      if m < n then v m else 0 := by
  obtain ⟨M, hM⟩ := ((Finset.range n).image (fun i => ‖v i‖)).exists_le
  rw [dcoeff_sum (p := fun i x => x ^ i • v i)
    (fun i hi => monomial i (hM _ (Finset.mem_image_of_mem _ hi)))]
  simp only [dcoeff_monomial, Finset.sum_ite_eq, Finset.mem_range]

theorem dtrunc (hf : BDisc f A) (n : ℕ) :
    BDisc (fun x : K => ∑ i ∈ Finset.range n, x ^ i • dcoeff f i) A :=
  sum hf.nonneg (f := fun i x => x ^ i • dcoeff f i) (fun i _ => monomial _ (hf.norm_dcoeff_le i))

/-! ### Coefficients and diagonal-polarization -/

theorem param_dslope {p : K → K → E}
    (h₁ : ∀ y, ‖y‖ < 1 → BDisc (fun x => p x y) A)
    (h₂ : ∀ x, ‖x‖ < 1 → BDisc (p x) A)
    (y : K) (hy : ‖y‖ < 1) : BDisc (fun x => dslope (p x) 0 y) A := by
  have step z (hz : ‖z‖ < 1) (ne : z ≠ 0) : BDisc (fun x => dslope (p x) 0 z) A := by
    have d := (((h₁ z hz).sub (h₁ _ small_zero)).const_smul z⁻¹).congr
      (g := fun x => dslope (p x) 0 z)
      (fun x _ => by rw [← smul_dslope_zero, inv_smul_smul₀ ne])
    exact ⟨d.tate, fun hx => (h₂ _ hx).dslope_zero.norm_le hz⟩
  rcases eq_or_ne y 0 with rfl | ne
  · refine of_pointwise_limit (F := fun z x => dslope (p x) 0 z) (l := 𝓝[≠] 0) ?_ ?_
    · exact ((small_eventually.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).mono
        (fun z hz => step z hz.1 hz.2)
    · exact fun x hx =>
        (h₂ x hx).dslope_zero.continuousAt_zero.tendsto.mono_left nhdsWithin_le_nhds
  · exact step y hy ne

theorem param_dcoeff {p : K → K → E}
    (h₁ : ∀ y, ‖y‖ < 1 → BDisc (fun x => p x y) A)
    (h₂ : ∀ x, ‖x‖ < 1 → BDisc (p x) A)
    (n : ℕ) : BDisc (fun x => dcoeff (p x) n) A := by
  induction n generalizing p with
  | zero => exact h₁ _ small_zero
  | succ n ih =>
    simp only [dcoeff_succ]
    exact ih (p := fun x => dslope (p x) 0) (param_dslope h₁ h₂)
      (fun x hx => (h₂ x hx).dslope_zero)

theorem diag_scale {p : K → K → E}
    (h₁ : ∀ y, ‖y‖ < 1 → BDisc (fun x => p x y) A)
    (h₂ : ∀ x, ‖x‖ < 1 → BDisc (p x) A)
    (ha : ‖a‖ ≤ 1) : BDisc (fun x => p x (a * x)) A :=
  diag (g := fun x y => p x (a * y))
    (fun y hy => h₁ _ (mul_comm y a ▸ norm_rescale hy ha))
    (fun x hx => (h₂ x hx).scale ha)

theorem dcoeff_diag_succ {p : K → K → E}
    (h₁ : ∀ y, ‖y‖ < 1 → BDisc (fun x => p x y) A)
    (h₂ : ∀ x, ‖x‖ < 1 → BDisc (p x) A)
    (ha : ‖a‖ ≤ 1) (n : ℕ) :
    dcoeff (fun x => p x (a * x)) (n + 1) =
      dcoeff (fun x => p x 0) (n + 1) + a • dcoeff (fun x => dslope (p x) 0 (a * x)) n := by
  rw [← sub_eq_iff_eq_add', ← (diag_scale h₁ h₂ ha).dcoeff_sub (h₁ _ small_zero)]
  have g := diag_scale (p := fun x => dslope (p x) 0) (param_dslope h₁ h₂)
    (fun x hx => (h₂ x hx).dslope_zero) ha
  rw [← dcoeff_const_smul, ← (g.const_smul a).dcoeff_id_smul]
  exact dcoeff_congr (fun x _ => by rw [smul_smul, mul_comm x, smul_dslope_zero]) _

theorem dcoeff_diag_poly [CompleteSpace K] {p : K → K → K}
    (h₁ : ∀ y, ‖y‖ < 1 → BDisc (fun x => p x y) A)
    (h₂ : ∀ x, ‖x‖ < 1 → BDisc (p x) A)
    (n : ℕ) :
    ∃ q : Polynomial K, q.natDegree ≤ n ∧
      ∀ a, ‖a‖ ≤ 1 → dcoeff (fun x => p x (a * x)) n = q.eval a := by
  induction n generalizing p with
  | zero =>
    refine ⟨Polynomial.C (p 0 0), by rw [Polynomial.natDegree_C], fun a _ => ?_⟩
    rw [dcoeff_zero, mul_zero, Polynomial.eval_C]
  | succ n ih =>
    obtain ⟨q, hq, e⟩ := ih (p := fun x => dslope (p x) 0) (param_dslope h₁ h₂)
      (fun x hx => (h₂ x hx).dslope_zero)
    refine ⟨Polynomial.C (dcoeff (fun x => p x 0) (n + 1)) + Polynomial.X * q, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans
        (max_le ?_ (Polynomial.natDegree_mul_le.trans ?_))
      · rw [Polynomial.natDegree_C]; exact Nat.zero_le _
      · rw [Polynomial.natDegree_X, add_comm]
        exact Nat.succ_le_succ hq
    · intro a ha
      rw [dcoeff_diag_succ h₁ h₂ ha, e a ha, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X]

/-- Fubini for separate discs, by slope recursion. -/
theorem dcoeff_comm {f : K → K → E} {A : ℝ}
    (h₁ : ∀ y, ‖y‖ < 1 → BDisc (fun x => f x y) A)
    (h₂ : ∀ x, ‖x‖ < 1 → BDisc (f x) A)
    (m n : ℕ) :
    dcoeff (fun x => dcoeff (f x) n) m =
      dcoeff (fun y => dcoeff (fun x => f x y) m) n := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    let g (x y : K) := dslope (fun z => f z y) 0 x
    have h₁' : ∀ y, ‖y‖ < 1 → BDisc (fun x => g x y) A :=
      fun _ hy => (h₁ _ hy).dslope_zero
    have h₂' : ∀ x, ‖x‖ < 1 → BDisc (g x) A :=
      param_dslope (p := fun y x => f x y) h₂ h₁
    refine ((param_dcoeff h₁ h₂ n).dcoeff_step (param_dcoeff h₁' h₂' n) ?_ m).trans (ih h₁' h₂')
    intro x hx
    rw [← (h₂ x hx).dcoeff_sub (h₂ 0 (by simp)), ← dcoeff_const_smul (g x)]
    exact dcoeff_congr (fun y _ => (smul_dslope_zero (fun z => f z y) x).symm) n

end BDisc

end AnalyticDisc

end

end OAI.Analysis.AsymptoticField
