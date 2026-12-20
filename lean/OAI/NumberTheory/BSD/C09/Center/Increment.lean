module

public import OAI.NumberTheory.BSD.C09.Center.Bounds
public import OAI.NumberTheory.BSD.C09.Width.Compare
import OAI.NumberTheory.RankCircuits.Cash

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C09.Numerics

open Filter Topology Function Real
open Sum
open scoped Quaternion Matrix Matrix.Norms.Frobenius

variable (N : Numerics)
variable {ι : Type} [Fintype ι]

theorem E_le_discrepancy_sq (p : WaveSum) :
    N.E p ≤ (N.discrepancy p 0)^2 := by
  unfold E discrepancy
  rw [sub_zero]
  cash only [N.a_pos, N.C_nonneg, p.err_nonneg, norm_nonneg p.q]

section Volume

variable [N.Basic] [N.Compare]

theorem vol_increment_single (B : WGraph ι) (k : ι → ℝ) (p : WaveSum)
    {i j : ι} (hne : i ≠ j) :
    N.vol B k - N.vol (B + Edges.single i j p) k ≤
      2 * (exp 1 * envelope k) * N.discrepancy p 0 := by
  classical
  have hb := envelope_pos k
  let C := B + Edges.single i j p
  change N.vol B k - N.vol C k ≤ _
  rcases le_or_gt (k j) 0 with hk|hk
  · rw [N.vol_eq_zero B hk, N.vol_eq_zero C hk, sub_self]
    exact mul_nonneg (by positivity) (N.discrepancy_nonneg ..)
  refine linear_opt (by positivity) (N.discrepancy_nonneg ..) ?_
  intro t ht
  rw [add_mul]
  rcases le_total 1 t with ht'|ht'
  · apply le_add_of_le_of_nonneg ?_ (by positivity)
    refine (sub_le_self _ (N.vol_nonneg ..)).trans ((N.vol_le_envelope ..).trans ?_)
    cash only [hb, ht', add_one_le_exp 1]
  have hcompare : N.vol B (k - Pi.single i (N.E p / t)) ≤ N.vol C (k + Pi.single j t) := by
    have hc := N.compare B p hne hk ht
    change _ ≤ N.vol C _ / _ at hc
    cash only [hc, ht, hk, N.vol_nonneg C (k + Pi.single j t)]
  have hl : N.vol B k - N.vol B (k - Pi.single i (N.E p / t)) ≤
      N.discrepancy p 0 ^ 2 / t * (exp 1 * envelope k) := by
    apply (N.vol_shrink B
      (Pi.single_nonneg.mpr (div_nonneg (N.E_nonneg p) ht.le)) le_rfl).trans
    simpa [Pi.single_apply, mul_comm (exp 1 * envelope k)] using
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (N.E_le_discrepancy_sq p) ht.le) (mul_nonneg (exp_pos 1).le hb.le)
  have hr := convex_forward (N.vol_convex C k j) (N.vol_nonneg ..) ht.le ht'
  rw [Pi.single_zero, add_zero] at hr
  have hup := N.vol_le_envelope C (k + Pi.single j 1)
  rw [envelope_add_single] at hup
  cash only [hl, hr, hcompare, hup, ht]

omit [Fintype ι] in
private theorem ext_forward {ord : ι → ℕ} (ho : Injective ord) {A B : WGraph ι}
    (h : ∀ i j, ord i < ord j → A i j = B i j) :
    A = B := by
  ext i j
  rcases lt_trichotomy (ord i) (ord j) with h'|h'|h'
  · exact h i j h'
  · rw [ho h', A.diag, B.diag]
  · rw [← A.rev, ← B.rev j i, h j i h']

private theorem decomposition {ord : ι → ℕ} (ho : Injective ord) (A : WGraph ι) :
    (∑ p : ι × ι, if ord p.1 < ord p.2 then Edges.single p.1 p.2 (A p.1 p.2) else 0) = A := by
  refine ext_forward ho fun i j hij => ?_
  rw [Edges.sum_apply, Finset.sum_eq_single (i,j)]
  · simp only [ite_eq_left hij, Edges.single_fwd (ne_of_apply_ne _ hij.ne)]
  · rintro ⟨x,y⟩ _ hne
    dsimp only
    split
    · refine Edges.single_other _ (fun ⟨h₁,h₂⟩ => ?_) (fun ⟨h₁,h₂⟩ => ?_)
      · exact hne (by rw [h₁,h₂])
      · subst x y; exact hij.not_gt ‹_›
    · rfl
  · simp

/-- Effect of adding any waves, at fixed effective widths. -/
theorem vol_increment (B A : WGraph ι) (k : ι → ℝ) :
    N.vol B k - N.vol (B + A) k ≤
      2 * (exp 1 * envelope k) * N.mismatch A 0 := by
  obtain ⟨ord, ho⟩ := Countable.exists_injective_nat ι
  rw [mismatch_zero, ← Fintype.sum_prod_type', Finset.mul_sum,
    ← neg_sub_neg (N.vol _ _) (N.vol _ _)]
  nth_rw 1 [← decomposition ho A]
  refine sum_error_bound (fun _ => True) (fun B => -N.vol B k) B _ _ trivial
    (fun _ _ _ => trivial) ?_
  rintro C ⟨i,j⟩ _
  rw [neg_sub_neg]
  dsimp only
  split
  next hij => exact N.vol_increment_single _ _ _ (ne_of_apply_ne _ hij.ne)
  rw [add_zero, sub_self]
  exact mul_nonneg (by have := envelope_pos k; positivity) (N.discrepancy_nonneg ..)

end Volume

section Loss

variable [N.Basic] (B : WGraph ι) (k : ι → ℝ) (p : ι → WaveSum)

private theorem aug_cost [DecidableEq ι] (i : ι) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    N.vol (B.aug p) (Sum.elim k (fun _ => t)) -
      N.vol (B.aug p) (Sum.elim k (fun _ => t) - Pi.single (inl i) s) ≤
      s * (t * (exp 1 * envelope k)) := by
  have h := convex_backward (N.vol_convex (B.aug p) (Sum.elim k (fun _ => t)) (inl i))
    (N.vol_nonneg ..) hs
  rw [Pi.single_zero, add_zero, Pi.single_neg, ← sub_eq_add_neg] at h
  apply h.trans
  have he : Sum.elim k (fun _ : Unit => t) + Pi.single (inl i) 1 =
      Sum.elim (k + Pi.single i 1) (fun _ => t) := by
    funext j
    cases j <;> simp [Pi.single_apply]
  rw [he, mul_comm (exp 1), ← envelope_add_single k i]
  exact mul_le_mul_of_nonneg_left ((N.vol_aug_le _ _ _ ht).trans
    (mul_le_mul_of_nonneg_left (N.vol_le_envelope ..) ht)) hs

omit [Fintype ι] in
private theorem aug_single [DecidableEq ι] (i : ι) (P : WaveSum) :
    B.aug p + Edges.single (inl i) (inr ()) P = B.aug (p + Pi.single i P) := by
  ext (j|_) (l|_) <;> simp [Edges.single_apply, Pi.single_apply]
  split <;> simp

variable [N.Compare]

private theorem loss_inc_ineq [DecidableEq ι] (i : ι) (P : WaveSum)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    N.loss B k (p + Pi.single i P) t ≤
      (1 + r) * (N.loss B k p t + (exp 1 * envelope k) * N.E P / r) := by
  apply (N.loss_mono B k _ (show t ≤ t + r*t from le_add_of_nonneg_right (by positivity))).trans
  have he : Sum.elim k (fun _ : Unit => t) + Pi.single (inr ()) (r*t) =
      Sum.elim k (fun _ => t + r*t) := by
    funext j
    cases j <;> simp
  have hc := N.compare (B.aug p) P (k := Sum.elim k (fun _ => t))
    (show inl i ≠ inr () by simp) ht (mul_pos hr ht)
  rw [aug_single, he, Sum.elim_inr] at hc
  have hs := N.aug_cost B k p i (div_nonneg (N.E_nonneg P) (mul_pos hr ht).le) ht.le
  unfold loss
  rw [show N.E P / (r*t) * (t * (exp 1 * envelope k)) =
      exp 1 * envelope k * N.E P / r by field_simp] at hs
  rw [div_le_div_iff₀ ht (by positivity), ← one_add_mul,
    ← mul_assoc, mul_le_mul_iff_left₀ ht] at hc
  rw [← one_add_mul]
  cash only [hc, hs, hr]

omit [N.Compare] in
theorem loss_nonpos {t : ℝ} (ht : t ≤ 0) : N.loss B k p t ≤ 0 :=
  (sub_le_self _ (N.vol_nonneg ..)).trans
    (mul_nonpos_of_nonpos_of_nonneg ht (N.vol_nonneg ..))

theorem loss_increment_single [DecidableEq ι] (i : ι) (P : WaveSum) (t : ℝ) :
    √(N.loss B k (p + Pi.single i P) t) - √(N.loss B k p t) ≤
      √(exp 1 * envelope k) * N.discrepancy P 0 := by
  rw [sub_le_iff_le_add']
  rcases le_or_gt t 0 with ht | ht
  · rw [sqrt_eq_zero_of_nonpos (N.loss_nonpos _ _ _ ht)]
    exact add_nonneg (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) (N.discrepancy_nonneg ..))
  have he : 0 ≤ exp 1 * envelope k := mul_nonneg (exp_pos _).le (envelope_pos _).le
  refine (sqrt_opt (N.loss_nonneg _ _ _ ht.le) (mul_nonneg he (N.E_nonneg P))
    (fun _ => N.loss_inc_ineq B k p i P ht)).trans ?_
  rw [sqrt_mul he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sqrt_le_iff.mpr ⟨N.discrepancy_nonneg .., N.E_le_discrepancy_sq P⟩) (sqrt_nonneg _))

/-- Probe-edge additions estimate, uniform in the probe width. -/
theorem loss_increment (q : ι → WaveSum) (t : ℝ) :
    √(N.loss B k (p + q) t) - √(N.loss B k p t) ≤
      √(exp 1 * envelope k) * ∑ i, N.discrepancy (q i) 0 := by
  classical
  rw [Finset.mul_sum]
  nth_rw 1 [← Finset.univ_sum_single q]
  exact sum_error_bound (fun _ => True) (fun x => √(N.loss B k x t))
    p _ _ trivial (fun _ _ _ => trivial) (fun x i _ => N.loss_increment_single B k x i _ t)

/-- Uniform loss bound from empty probe. -/
theorem loss_le (t : ℝ) :
    N.loss B k p t ≤ (exp 1 * envelope k) * (∑ i, N.discrepancy (p i) 0)^2 := by
  have h₀ : N.loss B k 0 t ≤ 0 := by
    rcases le_total t 0 with h|h
    · exact N.loss_nonpos _ _ _ h
    · exact (N.loss_zero_probe _ _ h).le
  have hi := N.loss_increment B k 0 p t
  rw [zero_add, sqrt_eq_zero_of_nonpos h₀, sub_zero, sqrt_le_iff] at hi
  simpa only [mul_pow (√_), sq_sqrt (mul_nonneg (exp_pos 1).le (envelope_pos k).le)] using hi.2

end Loss

section WidthDiag

variable [DecidableEq ι] (k d : ι → ℝ)

/-- Diagonal with prescribed effective widths. -/
@[expose] def widthDiag : QHerm ι := .diagonal (fun i => k i / N.a)

omit [Fintype ι] in section

@[simp] theorem width_widthDiag : N.width (N.widthDiag k) = k :=
  N.width_diagonal_div k

@[simp] theorem widthDiag_zero : N.widthDiag (0 : ι → ℝ) = 0 := by
  unfold widthDiag
  rw [← QHerm.diagonal_zero]
  congr
  ext; simp

theorem widthDiag_add : N.widthDiag (k + d) = N.widthDiag k + N.widthDiag d := by
  rw [widthDiag, widthDiag, widthDiag, ← QHerm.diagonal_add]
  congr 1
  ext; simp [add_div]

theorem widthDiag_sub : N.widthDiag (k - d) = N.widthDiag k - N.widthDiag d := by
  rw [widthDiag, widthDiag, widthDiag, ← QHerm.diagonal_sub]
  congr 1
  ext; simp [sub_div]

theorem widthDiag_a : N.widthDiag ((N.a : ℝ) • d) = .diagonal d := by
  unfold widthDiag
  congr 1
  ext; simp [mul_div_cancel_left₀ _ N.a_pos.ne']

theorem aug_widthDiag (t : ℝ) :
    N.aug (N.widthDiag k) 0 t = N.widthDiag (Sum.elim k (fun _ => t)) := by
  rw [widthDiag, aug_diagonal, widthDiag]
  congr 1
  ext (i|_) <;> rfl

end

theorem continuous_widthDiag : Continuous (N.widthDiag (ι := ι)) := by
  unfold widthDiag
  fun_prop

theorem V_widthDiag [N.CenterBasic] (B : WGraph ι) (k : ι → ℝ) :
    N.V B (N.widthDiag k) = N.vol B k := by
  simp only [widthDiag, N.V_diagonal, mul_div_cancel₀ _ N.a_pos.ne']

omit [Fintype ι] in section

variable {N} {α : Type} {l : Filter α} {ord : ι → ℕ}

theorem Centering.widthDiag (k : ι → ℝ) :
    N.Centering l ord 0 (fun _ => k) (N.widthDiag k) := by
  exact diagonal _ (by simp only [mul_div_cancel₀ _ N.a_pos.ne']; exact tendsto_const_nhds)

variable {A : α → WGraph ι} {k : α → ι → ℝ} {D : QHerm ι}

theorem Centering.add_widthDiag (h : N.Centering l ord A k D) (d : ι → ℝ) :
    N.Centering l ord A (fun n => k n + d) (D + N.widthDiag d) := by
  simpa using h.add (Centering.widthDiag d)

end
end WidthDiag

section LongProbe

omit [Fintype ι] in
theorem tendsto_discrepancy_longProbe (p : WaveSum) (x : QCol ι) (i : ι) :
    Tendsto (fun n => N.discrepancy (p + longProbe x n i) 0) atTop
      (𝓝 (N.discrepancy p (-star (x i ())))) := by
  simp only [← zero_sub]
  exact N.discrepancy_tendsto_add (by simp) (tendsto_err_longProbe x i) _ _

variable [N.CenterLimit] [N.CenterBasic] [DecidableEq ι]
variable (B : WGraph ι) (k : ι → ℝ) (p : ι → WaveSum) (x : QCol ι) (t : ℝ)

private theorem longProbe_cancel :
    Tendsto (fun n => N.loss B k (p + (longProbe x n + longProbe (-x) n)) t)
      atTop (𝓝 (N.loss B k p t)) := by
  have h₁ := (Centering.widthDiag (N := N) (ord := 0) k).plusProbe x t
  have h := h₁.add (Centering.zero.plusProbe (-x) 0)
  have e : Sum.elim k (fun _ : Unit => t) + Sum.elim (0 : ι → ℝ) (fun _ => 0) =
      Sum.elim k (fun _ => t) := by ext (i|_) <;> simp
  have g := N.V_tendsto (B.aug p) h
  simp only [Pi.zero_apply, ← Edges.aug_add, ← N.aug_add, add_zero,
    add_neg_cancel, N.aug_widthDiag, N.V_widthDiag, e] at g
  exact tendsto_const_nhds.sub g

/-- Upper comparison at each probe width: the uncentered loss is controlled
by the centered one at prescribed probe column, charging the discrepancy. -/
theorem sqrt_loss_le [N.Basic] [N.Compare] :
    √(N.loss B k p t) ≤ √(N.Rt B (N.widthDiag k) x t) +
      √(exp 1 * envelope k) * ∑ i, N.discrepancy (p i) (star (x i ())) := by
  have hc := N.loss_tendsto B ((Centering.widthDiag (N := N) (ord := 0) k).plusProbe x t)
  simp only [Pi.zero_apply, add_zero] at hc
  have he (i : ι) :
      Tendsto (fun n => N.discrepancy (p i + longProbe (-x) n i) 0) atTop
        (𝓝 (N.discrepancy (p i) (star (x i ())))) := by
    simpa using N.tendsto_discrepancy_longProbe (p i) (-x) i
  apply le_of_tendsto_of_tendsto' (N.longProbe_cancel B k p x t).sqrt
    (hc.sqrt.add ((tendsto_finsetSum _ (fun i _ => he i)).const_mul _))
  intro n
  rw [add_left_comm p, ← sub_le_iff_le_add']
  exact N.loss_increment B k (longProbe x n) (p + longProbe (-x) n) t

end LongProbe

variable [N.Basic] [N.Compare] [N.CenterLimit]
variable (B : WGraph ι) (D : QHerm ι) (x : QCol ι)

private theorem Rt_bound (t : ℝ) :
    N.Rt B D x t ≤ (∑ i, ‖x i ()‖) ^ 2 * N.a * exp 1 * N.M D := by
  obtain ⟨ord, A, h⟩ := N.exists_centering D
  have he : Tendsto (fun n => ∑ i, N.discrepancy (longProbe x n i) 0) atTop
      (𝓝 (√(N.a) * ∑ i, ‖x i ()‖)) := by
    rw [Finset.mul_sum]
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa [discrepancy_zero] using N.tendsto_discrepancy_longProbe 0 x i
  calc
    _ ≤ (exp 1 * N.M D) * (√(N.a) * ∑ i, ‖x i ()‖)^2 := by
      apply le_of_tendsto_of_tendsto' (N.loss_tendsto B (h.plusProbe x t))
        ((he.pow 2).const_mul _)
      exact fun n => N.loss_le _ _ _ t
    _ = _ := by rw [mul_pow (√_), sq_sqrt N.a_pos.le]; ring

private theorem Rt_bdd : BddAbove (Set.range (N.Rt B D x)) :=
  ⟨_, Set.forall_mem_range.mpr (N.Rt_bound B D x)⟩

variable [N.CenterBasic]

theorem centerLoss : N.CenterLoss where
  Rt_le B D x := le_ciSup (N.Rt_bdd B D x)
  Rt_tendsto B D x := tendsto_atTop_ciSup (N.Rt_mono B D x) (N.Rt_bdd ..)
  R_nonneg B D x := (N.Rt_nonneg B D x le_rfl).trans (le_ciSup (N.Rt_bdd ..) 0)
  R_eq_zero B D x i h := by
    have hz (t) : N.Rt B D x t = 0 := by
      rw [Rt, N.V_eq_zero _ h, N.V_eq_zero (i := inl i)]
      · simp
      · simpa using h
    simp [R, hz]
  R_lsc B :=
    lowerSemicontinuous_ciSup (f := fun t p => N.Rt B (Prod.fst p) p.2 t) (fun _ => N.Rt_bdd ..)
      (fun t => ((N.Rt_continuous B).comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).lowerSemicontinuous)
  R_le_M B D x := ciSup_le (N.Rt_bound B D x)
  loss_eventually_gt B h _ hs := by
    obtain ⟨t₀, ht₀⟩ := exists_lt_of_lt_ciSup hs
    refine ⟨t₀, ?_⟩
    filter_upwards [(N.loss_tendsto B (h.changeProbeWidth t₀)).eventually (lt_mem_nhds ht₀)]
      with n hn
    exact fun t ht => hn.trans_le (N.loss_mono _ _ _ ht)

end OAI.NumberTheory.BSD.C09.Numerics
