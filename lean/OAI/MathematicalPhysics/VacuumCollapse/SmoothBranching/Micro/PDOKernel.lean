module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierSupport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOMoll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Kernel estimates for the standard calculus

Cf. dyadic estimates in Rf. Frequency-localized operators have rapidly
decaying kernels at that scale; in particular a sharp sup norm estimate.

We take advantage of the standard algebra: each commutation with
a unit modulation multiplies the kernel by the difference of the
modulations and lowers the order by one. No seminorm bookkeeping
in summation by parts.

At the end, an inverse result for the same calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Ultra MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {I J : Type}

/-! ## Exact kernel of a finite-column operator -/

section
variable {T : FOp n I J} {s : Set (Λ n × I)}

namespace InSupp

theorem synth_sum_columns (h : InSupp s T) [Fintype s] (u x j) :
    vsynth (T u) x j =
      ∑ k : s, vsynth (T (unit k.val)) x j * u k.val := by
  have he : T u = ∑ k : s, u k.val • T (unit k.val) := by
    funext i
    rw [h.apply_eq_sum u i, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [he, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem kernel_sum (h : InSupp s T) [Fintype s] (x y j i) :
    physKernel T x y j i =
      ∑ k : s, vsynth (T (unit k.val)) x j *
        (unit i k.val.2 * osc (-k.val.1) y) := by
  change vsynth (T (inj i (oscTest y))) x j = _
  simpa only [inj_apply, oscTest, conj_osc] using h.synth_sum_columns (inj i (oscTest y)) x j

variable [Fintype I]

theorem kernel_mulVec (h : InSupp s T) [Fintype s] (x y v j) :
    (physKernel T x y *ᵥ v) j =
      ∑ k : s, vsynth (T (unit k.val)) x j *
        (osc (-k.val.1) y * v k.val.2) := by
  classical
  simp only [Matrix.mulVec, dotProduct, h.kernel_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [unit_apply, mul_assoc]

omit [Fintype I] in
theorem kernel_cont_right (h : InSupp s T) (hs : s.Finite) (x) :
    Continuous (physKernel T x) := by
  let := hs.fintype
  apply continuous_matrix
  intro j i
  simp only [h.kernel_sum]
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul (continuous_const.mul (continuous_osc _))

omit [Fintype I] in
theorem kernel_cont (h : InSupp s T) (hs : s.Finite)
    (hc : ∀ k ∈ s, Continuous (vsynth (T (unit k)))) :
    Continuous (Function.uncurry (physKernel T)) := by
  let := hs.fintype
  apply continuous_matrix
  intro j i
  simp only [Function.uncurry, h.kernel_sum]
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_apply j).comp ((hc k k.property).comp continuous_fst)).mul
      (continuous_const.mul ((continuous_osc _).comp continuous_snd))

variable [Fintype J] {f : V n → I → ℂ}

theorem kernel_vanalyze (h : InSupp s T) (hs : s.Finite) (hf : Continuous f) (x) :
    vsynth (T (vanalyze f)) x = ∫ y, physKernel T x y *ᵥ f y ∂tvol := by
  funext j
  let := hs.fintype
  refine Eq.trans (b := ∫ y, (physKernel T x y *ᵥ f y) j ∂tvol) ?_
    ((ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm
      (integrable_tvol ((h.kernel_cont_right hs x).matrix_mulVec hf)))
  have hi (i : I) : Integrable (fun y => f y i) tvol :=
    integrable_tvol ((continuous_apply i).comp hf)
  simp only [h.kernel_mulVec]
  rw [h.synth_sum_columns, integral_finsetSum]
  · simp only [vanalyze_apply, analyze_eq (hi _), integral_const_mul]
  · exact fun k _ => (integrable_osc_mul (hi _) _).const_mul _

theorem kernel_vanalyze_center (h : InSupp s T) (hs : s.Finite)
    (hf : Continuous f) (hp : TPer f) (x) :
    vsynth (T (vanalyze f)) x =
      ∫ y in Metric.closedBall 0 (1/2), physKernel T x (y+x) *ᵥ f (y+x) := by
  have hq : TPer (fun y => physKernel T x y *ᵥ f y) := by
    intro y k
    have e : oscTest (y + grid k) = oscTest y := by
      funext l; rw [oscTest, tper_osc]; rfl
    dsimp only
    rw [hp]
    unfold physKernel
    rw [e]
  rw [(hq.comp_add x).integral_closedBall, hq.integral_comp_add x]
  exact h.kernel_vanalyze hs hf x

end InSupp

end

variable {b : Budget}

/-! ## Modulations -/

namespace KernelMod

private def shift (a : Λ n) : FOp n I I :=
  reindexOp fun k => (k.1 - a, k.2)

private theorem shift_quant [Fintype I] [DecidableEq I] (a : Λ n) :
    (shift a : FOp n I I) = vmulOp (fun x => osc a x • 1) := by
  classical
  refine LinearMap.ext fun u => funext fun k => Eq.symm (produces_vmulOp _ k u _ ?_)
  change HasSum _ (u (k.1-a, k.2))
  simp only [manalyze_apply, Matrix.smul_apply, Matrix.one_apply]
  refine (hasSum_ite_eq' (k.1-a, k.2) _).congr_fun ?_
  rintro ⟨l, i⟩
  by_cases h : k.2 = i
  · subst i
    simp [analyze_osc, unit_apply, show k.1-l = a ↔ k.1-a = l by
      simp [sub_eq_iff_eq_add, add_comm]]
    split
    · subst l; rfl
    · rfl
  · simp [h, analyze_const]

private theorem shift_synth (a : Λ n) (u : FSeq n I) (i) (hu : Summable (pr i u)) (x) :
    vsynth (shift a u) x i = osc a x * vsynth u x i := by
  rw [vsynth_apply, vsynth_apply]
  let e := Equiv.subRight a
  have eqn : pr i (shift a u) = (pr i u) ∘ e := rfl
  rw [eqn]
  have hs := e.summable_iff.mpr hu
  have hf := (e.hasSum_iff.mpr (hasSum_synth hu x)).mul_left (osc a x)
  refine (hasSum_synth hs x).unique ?_
  refine hf.congr_fun fun k => ?_
  change osc k x * _ = osc a x * (osc (k-a) x * _)
  rw [← mul_assoc, ← osc_add, add_sub_cancel]
  rfl

private theorem shift_test (a : Λ n) (i : I) (y) :
    shift a (inj i (oscTest y)) = osc a y • inj i (oscTest y) := by
  funext k
  change inj i (oscTest y) (k.1-a, k.2) = _
  simp only [Pi.smul_apply, inj_apply, smul_eq_mul, oscTest, conj_osc, neg_sub]
  rw [mul_left_comm, ← osc_add, ← sub_eq_add_neg]

private def comm (T : FOp n I J) (a : Λ n) := (T ∘ₗ shift a) - (shift a ∘ₗ T)

private theorem kernel_comm {T : FOp n I J} (hc : ∀ u j, Summable (pr j (T u))) (a x y) :
    physKernel (comm T a) x y = (osc a y - osc a x) • physKernel T x y := by
  ext j i
  change vsynth ((T (shift a (inj i (oscTest y)))) - _) x j = _
  simp only [shift_test, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, Matrix.smul_apply]
  rw [LinearMap.comp_apply, shift_synth _ _ _ (hc ..), sub_smul]
  rfl

variable [Fintype I] [Fintype J]

private theorem shift_leading [DecidableEq I] (a : Λ n) :
    Leading b 0 (shift a : Hy (FOp n I I)) (fun z => osc a z.1 • 1) := by
  simp only [shift_quant]
  exact .vmul (((symb_position_fixed (tper_osc a) (contDiff_osc a)).smul .matrix_one).cong_order
    (zero_add _))

private theorem std_comm [QTAPI] {T : Hy (FOp n I J)} {m}
    (h : StdOp b m T) (a : Λ n) :
    StdOp b (m-1) (comm T a) := by
  classical
  simpa only [comm, add_zero] using h.comm_scalar (shift_leading a) (shift_leading a)

end KernelMod

variable {p : Hy ℝ}

/-- An internal set of frequencies localized to one scale. -/
def Annular (b : Budget) (p : Hy ℝ) (s : Hy (Set (Λ n))) :=
  ∀ k : Hy (Λ n), Ev (k ∈ s) → brk (freq k) ≐[b] p

/-- Input support on an annulus. -/
def AnnularIn (b : Budget) (p : Hy ℝ) (T : Hy (FOp n I J)) :=
  ∃ s : Hy (Set (Λ n)), Annular b p s ∧ Ev (InSupp (Prod.fst ⁻¹' s) T)

namespace Annular

variable {s t : Hy (Set (Λ n))}

theorem union (hs : Annular b p s) (ht : Annular b p t) : Annular b p (s ∪ t) := by
  intro k h
  by_cases hk : Ev (k ∈ s)
  · exact hs k hk
  · exact ht k ((h.and (ev_not.mpr hk)).mono fun h => h.1.resolve_left h.2)

private theorem translate_le (k : Hy (Λ n)) (a : Λ n) :
    brk (freq (k+a)) ≲[b] brk (freq k) := by
  have h := sob_peetre_budget (b := b) 1 (k+a) k
  simp only [add_sub_cancel_left, sob_apply, Real.rpow_one] at h
  exact h.trans (.mul_left (.const _) .rfl)

theorem translate (hs : Annular b p s) (a : Λ n) :
    Annular b p {k | k+a ∈ s} := by
  intro k hk
  have h := hs (k+a) hk
  exact ⟨by simpa using (translate_le (k+a) (-a)).trans h.1,
    h.2.trans (translate_le k a)⟩

theorem outer (hs : Annular b p s) (hp : Ev (1 ≤ p)) :
    ∃ R : Hy ℝ, R ≲[b] p ∧ Ev (1 ≤ R) ∧ Ev (s ⊆ freqBall n R) := by
  obtain ⟨C, hc, h₀, h⟩ := b.uniform (fun k => k ∈ s) (fun k => brk (freq k))
    (fun _ => p) fun k hk => (hs k hk).1
  refine ⟨p + C*p, ?_, ?_, ?_⟩
  · ugrow [hc]
  · filter_upwards [hp, h₀] with i hp hc
    exact hp.trans (le_add_of_nonneg_right (mul_nonneg hc.le (zero_le_one.trans hp)))
  · filter_upwards [hp, h] with i hp h k hk
    have hz := zero_le_one.trans hp
    specialize h k hk
    rw [abs_of_pos (brk_pos _), abs_of_nonneg hz] at h
    exact mem_freqBall.mpr ((norm_le_brk _).trans (h.trans (le_add_of_nonneg_left hz)))

theorem fiber_finset [Fintype I] (hs : Annular b p s) (hp : Ev (1 ≤ p)) :
    ∃ S : Hy (Finset (Λ n × I)), Nat.cast S.card ≲[b] p ^ n ∧
      Ev ((↑S : Set (Λ n × I)) = Prod.fst ⁻¹' s) := by
  classical
  obtain ⟨R, hR, h₁, h⟩ := hs.outer hp
  let B : Hy (Finset (Λ n × I)) := freqBall n R ×ˢ Finset.univ
  refine ⟨B.filter (fun k => k.1 ∈ s), ?_, ?_⟩
  · have hB : Nat.cast B.card ≲[b] p ^ n := by
      simp only [B, Finset.card_product, Nat.cast_mul]
      have hpow : (2*R)^n ≲[b] p^n := .pow (.mul_left (.const _) hR) n
      exact (.trans (.of_le (.of_forall (Nat.cast_nonneg _)) (h₁.mono card_freqBall_le'))
        hpow : _ ≲[b] _).mul_right (.const _)
    exact Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _)) (.of_forall
      (Nat.cast_le.mpr (Finset.card_filter_le ..)))) hB
  · exact h.mono fun h => Set.ext fun k => by
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true, Set.mem_preimage]
      exact and_iff_right_of_imp fun hk => h hk

end Annular

namespace AnnularIn

variable {T : Hy (FOp n I J)}

theorem comp {K : Type} (h : AnnularIn b p T) (S : Hy (FOp n J K)) :
    AnnularIn b p (S ∘ₗ T) :=
  let ⟨_, hs, h⟩ := h
  ⟨_, hs, h.mono fun h => h.comp S⟩

open KernelMod in
private theorem comm_loc (h : AnnularIn b p T) (a : Λ n) :
    AnnularIn b p (comm T a) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨_, hs.union (hs.translate a), h.mono fun h => ?_⟩
  refine InSupp.sub (.of_read fun _ _ e => h.read ?_)
    ((h.comp _).mono fun _ hk => Or.inl hk)
  intro k hk
  exact e (show (k.1-a,k.2) ∈ _ from Or.inr (show k.1-a+a ∈ s by rwa [sub_add_cancel]))

end AnnularIn

variable {m : ℝ}

/-! ## The rapid bound -/

private theorem col_bound {T : FOp n I J} {k : Λ n × I} {j : J} {C s : ℝ}
    (hs : s < -(n : ℝ))
    (h : ∀ l, ‖mat T (l,j) k‖ * sob (-s) (l-k.1) ≤ C)
    (x) :
    ‖vsynth (T (unit k)) x j‖ ≤ C * ∑' l : Λ n, sob s l := by
  have hb (l) : ‖pr j (T (unit k)) l‖ ≤ C * sob s (l-k.1) := by
    specialize h l
    rw [sob_neg, Wt.inv_apply, ← div_eq_mul_inv] at h
    exact (div_le_iff₀ ((sob s).pos _)).mp h
  have ht := ((Equiv.subRight k.1).hasSum_iff.mpr (summable_sob hs).hasSum).mul_left C
  have hm : Summable (pr j (T (unit k))) := .of_norm_bounded ht.summable hb
  exact (norm_synth_le hm x).trans (hasSum_le hb hm.norm.hasSum ht)

section

variable [Fintype I] [Fintype J] [QTAPI] {T : Hy (FOp n I J)}

theorem StdOp.column_synth (h : StdOp b m T)
    (k : Hy (Λ n × I)) (j : Hy J) (x : Hy (V n)) :
    ‖vsynth (T (unit k)) x j‖ ≲[b] vsob m k := by
  obtain ⟨s, hs⟩ := exists_lt (-(n : ℝ))
  obtain ⟨C, hc, _, hb⟩ := Testable.uniformOn_const (R := b.Bound) (fun _ => True)
    (fun l => ‖mat T (l,j) k‖ * sob (-s) (l-k.1)) _ fun l _ => h.mat_decay (l,j) k (-s)
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (hb.mono fun hb => col_bound hs (fun l => (le_abs_self _).trans (hb l trivial)) _))
    (hc.mul_right (.const _))

private theorem kernel_base (h : StdOp b m T) (hp : Ev (1 ≤ p))
    (hl : AnnularIn b p T) (x y : Hy (V n)) :
    ‖physKernel T x y‖ ≲[b] p ^ n * p ^ m := by
  obtain ⟨s, hs, hin⟩ := hl
  obtain ⟨S, hb, he⟩ := hs.fiber_finset (I := I) hp
  obtain ⟨C, hc, h₀, hu⟩ := Testable.uniformOn_const (R := b.Bound)
    (fun q : (Λ n × I) × J => q.1.1 ∈ s)
    (fun q => ‖vsynth (T (unit q.1)) x q.2‖) (p ^ m)
    fun q hq => (h.column_synth q.1 q.2 x).trans
      (rpow_same (hs q.1.1 hq) (.of_forall (brk_pos _)) (hp.mono (zero_lt_one.trans_le ·)) m).1
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hb.mul hc)
  classical
  filter_upwards [hin, he, h₀, hu] with i hi e hp h
  rw [← e] at hi
  refine (Matrix.norm_le_iff (by positivity)).mpr fun j i => ?_
  rw [hi.kernel_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : S, C := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hk := h (k,j) (show k.val ∈ Prod.fst ⁻¹' s by rw [← e]; exact k.property)
      rw [norm_mul, norm_mul, norm_osc, mul_one]
      exact (mul_le_of_le_one_right (norm_nonneg _) (by rw [unit_apply]; split <;> simp)).trans
        ((le_abs_self _).trans hk)
    _ = _ := by simp

end

open scoped Real

private theorem dist_char {x y : V n} (h : ‖x-y‖ ≤ 1/2) (i : Fin n) :
    ‖(x-y) i‖ ≤ ‖osc (Pi.single i 1) y - osc (Pi.single i 1) x‖ := by
  have he (a : Λ n) : osc a y - osc a x = -(osc a y * (osc a (x-y) - 1)) := by
    rw [mul_sub, mul_one, ← osc_at_add, add_sub_cancel, neg_sub]
  have hf : freq (Pi.single i 1) = Pi.single i (2*π) := by
    funext j
    simp only [freq_apply, Pi.single_apply]
    split <;> simp
  rw [he, norm_neg, norm_mul, norm_osc, one_mul, osc, hf, single_dotProduct,
    cis, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * π * _ / 2 = π * (x-y) i by ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh : |π * (x-y) i| ≤ π/2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (x-y) i).trans h) Real.pi_pos.le
  have hs := Real.mul_abs_le_abs_sin hh
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at hs
  linarith only [hs, abs_nonneg ((x-y) i)]

private theorem exists_char {x y : Hy (V n)} (h : Ev (‖x-y‖ ≤ 1/2)) :
    ∃ a : Λ n, Ev (‖x-y‖ ≤ ‖osc a y - osc a x‖) := by
  by_contra! hall
  have hn : Ev (0 < ‖x-y‖) := (ev_not.mpr (hall 0)).mono fun h =>
    lt_of_le_of_lt (norm_nonneg _) (not_le.mp h)
  have hh : Ev (∀ i : Fin n, ‖(x-y) i‖ < ‖x-y‖) := Filter.eventually_all.mpr
    fun i => (h.and (ev_not.mpr (hall (Pi.single i 1)))).mono fun h =>
      lt_of_le_of_lt (dist_char h.1 i) (not_le.mp h.2)
  obtain ⟨i, hp, hi⟩ := (hn.and hh).exists
  exact lt_irrefl _ ((pi_norm_lt_iff hp).mpr hi)

variable [Fintype I] [Fintype J] [QTAPI]
variable {T : Hy (FOp n I J)}

theorem StdOp.kernel_regular (h : StdOp b m T) (hp : Ev (1 ≤ p))
    (hl : AnnularIn b p T) :
    Ev (∀ u, Summable (T u)) := by
  obtain ⟨s, hs, hin⟩ := hl
  obtain ⟨S, _, he⟩ := hs.fiber_finset (I := I) hp
  filter_upwards [he, hin, (h.ord.bd ((n:ℝ)/2 + 1)).maps] with i e hi hm u
  rw [← e] at hi
  rw [← hi.proj u]
  exact (hm.ap ((FinSupp.proj_of_finite S.finite_toSet u).fits _)).summable_vsob (by linarith)

open KernelMod in
private theorem kernel_nat (h : StdOp b m T) (hp : Ev (1 ≤ p))
    (hl : AnnularIn b p T) (d : ℕ)
    {x y : Hy (V n)} (hd : Ev (‖x-y‖ ≤ 1/2)) :
    ‖physKernel T x y‖ * brk (p • (x-y)) ^ d ≲[b] p ^ n * p ^ m := by
  induction d generalizing T m with
  | zero => simpa using kernel_base h hp hl x y
  | succ d ih =>
    obtain ⟨a, ha⟩ := exists_char hd
    let N := (Fintype.card (Fin n) : ℝ)
    let B : Hy ℝ := brk (p • (x-y)) ^ d
    let C : Hy ℝ := ‖physKernel (comm T a) x y‖
    have hc : N * (p * (C * B)) ≲[b] p ^ n * p ^ m := by
      have hz := ih (std_comm h a) (AnnularIn.comm_loc hl a)
      refine .mul_left (.const _) (Budget.Bound.trans (.mul .rfl hz) (.of_abs_le ?_))
      filter_upwards [hp] with i hp
      have he : p * p ^ (m-1) = p ^ m := by
        nth_rw 1 [← Real.rpow_one p]
        rw [← Real.rpow_add (zero_lt_one.trans_le hp), add_sub_cancel]
      rw [mul_left_comm p, he]
    refine Budget.Bound.trans (.of_le (.of_forall
      (mul_nonneg (norm_nonneg _) (pow_nonneg (brk_nonneg _) _))) ?_) ((ih h hl).add hc)
    filter_upwards [hp, ha, h.kernel_regular hp hl] with i hp ha kr
    have hp' := zero_le_one.trans hp
    have hbr : brk (p • (x-y)) ≤ 1 + N * (p * ‖osc a y - osc a x‖) :=
      (brk_le _).trans (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp']
        gcongr)

    dsimp only [B, C]
    rw [kernel_comm (fun u j => summable_pr (kr u) j), norm_smul, pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hbr (mul_nonneg (norm_nonneg _)
      (pow_nonneg (brk_nonneg _) _))).trans (le_of_eq (by ring))

theorem StdOp.kernel_bound (h : StdOp b m T) (hp : Ev (1 ≤ p))
    (hl : AnnularIn b p T) (D : ℝ)
    {x y : Hy (V n)} (hd : Ev (‖x-y‖ ≤ 1/2)) :
    ‖physKernel T x y‖ * brk (p • (x-y)) ^ D ≲[b] p ^ (m+n) := by
  obtain ⟨d, hd'⟩ := exists_nat_gt D
  have z := kernel_nat h hp hl d hd
  simp only [← Real.rpow_natCast] at z
  refine Budget.Bound.trans (.mul .rfl (brk_pow_mono _ hd'.le)) (z.trans (.of_abs_le ?_))
  filter_upwards [hp] with i hp
  rw [Real.rpow_add (zero_lt_one.trans_le hp), mul_comm]

/-! ## Examples of annular support -/

section
omit [QTAPI]

variable {s : Hy (Set (Λ n))}

theorem Annular.finite (hs : Annular b p s) (hp : Ev (1 ≤ p)) :
    Ev s.Finite :=
  let ⟨_, _, _, ht⟩ := hs.outer hp
  ht.mono fun h => (Finset.finite_toSet _).subset h

theorem Annular.fiber_finite (hs : Annular b p s) (hp : Ev (1 ≤ p)) :
    Ev ((Prod.fst ⁻¹' s : Set (Λ n × I)).Finite) :=
  let ⟨_, _, he⟩ := hs.fiber_finset (I := I) hp
  he.mono fun h => h ▸ Finset.finite_toSet _

theorem Annular.radii (hs : Annular b p s) (hp : Ev (1 ≤ p)) :
    ∃ r R : Hy ℝ, p ≲[b] r ∧ R ≲[b] p ∧ Ev (1 ≤ r ∧ r ≤ R ∧
      ∀ k ∈ s, brk (freq k) ∈ Set.Icc r R) := by
  by_cases h : Ev s.Nonempty
  · have hf := (hs.finite hp).and h
    obtain ⟨k, hk⟩ := ev_exists.mp (hf.mono fun h =>
      s.exists_min_image (brk ∘ freq) h.1 h.2)
    obtain ⟨l, hl⟩ := ev_exists.mp (hf.mono fun h =>
      s.exists_max_image (brk ∘ freq) h.1 h.2)
    exact ⟨_, _, (hs k (hk.mono And.left)).2, (hs l (hl.mono And.left)).1,
      (hk.and hl).mono fun ⟨h,g⟩ => ⟨one_le_brk _, h.2 _ g.1,
        fun _ hk => ⟨h.2 _ hk, g.2 _ hk⟩⟩⟩
  · exact ⟨p, p, .rfl, .rfl, (hp.and (ev_not.mpr h)).mono fun h =>
      ⟨h.1, le_rfl, fun k hk => (h.2 ⟨k,hk⟩).elim⟩⟩

theorem Annular.of_bounds {r R : Hy ℝ}
    (h₀ : Ev (1 ≤ r)) (hr : p ≲[b] r) (hR : R ≲[b] p)
    (h : Ev (∀ k ∈ s, brk (freq k) ∈ Set.Icc (r/4) (3*R))) :
    Annular b p s := by
  intro k hk
  have hh := (h.and hk).mono fun h => h.1 _ h.2
  refine ⟨Budget.Bound.trans (.of_le (.of_forall (brk_nonneg _)) (hh.mono And.right))
    (.mul_left (.const _) hR), hr.trans ?_⟩
  refine Budget.Bound.trans (.of_le (h₀.mono (zero_le_one.trans ·))
    (hh.mono fun h => (div_le_iff₀' (by norm_num : (0:ℝ)<4)).mp h.1))
    (.mul_left (.const _) .rfl)

theorem Annular.lpBand_support (hp : Ev (1 ≤ p)) :
    Annular b p {k : Λ n | lpBandSym p (freq k) ≠ 0} := by
  refine .of_bounds hp .rfl .rfl (hp.mono fun hp _ hk => ?_)
  obtain ⟨h,g⟩ := lpBandSym_brk hp hk
  exact ⟨(show _ ≤ p/2 by linarith).trans h,g⟩

omit [Fintype I] in
theorem AnnularIn.band (hp : Ev (1 ≤ p)) :
    AnnularIn b p (lpBand p : Hy (FOp n I I)) :=
  ⟨_, .lpBand_support hp, .of_forall (inSupp_diagOp (fun _ h =>
    Complex.ofReal_eq_zero.mpr (not_not.mp h)))⟩

private def ringCut (r R : ℝ) (ξ : V n) : ℝ :=
  lpLowSym R ξ - if r < 2 then 0 else lpLowSym (r/4) ξ

private theorem ringCut_one {r R : ℝ}
    {ξ : V n} (h : brk ξ ∈ Set.Icc r R) : ringCut r R ξ = 1 := by
  rw [ringCut, lpLowSym_eq_one ((brk_pos _).trans_le h.2) ((eucl_le_brk ξ).trans h.2)]
  split
  · exact sub_zero _
  · rw [lpLowSym_eq_zero (by linarith) (by linarith [brk_le_one_add_eucl ξ, h.1]), sub_zero]

private theorem ringCut_supp {r R : ℝ} (hr : 1 ≤ r) (hR : r ≤ R)
    {ξ : V n} (h : ringCut r R ξ ≠ 0) :
    brk ξ ∈ Set.Icc (r/4) (3*R) := by
  have hr' : 0 < r/4 := by linarith
  have hR' : 0 < R := by linarith
  constructor
  · by_contra! hξ
    have he := eucl_le_brk ξ
    apply h
    rw [ringCut, lpLowSym_eq_one hR' (by linarith), lpLowSym_eq_one hr' (by linarith),
      ite_eq_right (by linarith [one_le_brk ξ]), sub_self]
  · by_contra! hξ
    have he := brk_le_one_add_eucl ξ
    apply h
    rw [ringCut, lpLowSym_eq_zero hR' (by linarith), lpLowSym_eq_zero hr' (by linarith),
      ite_self, sub_self]

private theorem ringCut_std {r R : Hy ℝ}
    (hr : Ev (1 ≤ r)) (hR : Ev (1 ≤ R)) :
    StdOp b 0 (diagOp (fun k => ringCut r R (freq k.1)) : Hy (FOp n I I)) := by
  have h : StdOp b 0 (lpLow R : Hy (FOp n I I)) :=
    .lpLow (.of_le (.of_forall zero_le_one) hR)
  by_cases hs : Ev (r < 2)
  · refine h.congr (hs.mono fun h => ?_)
    simp only [ringCut, ite_eq_left h, sub_zero]; rfl
  · have hb : 1 ≲[b] r/4 :=
      Budget.Bound.trans (.of_le (.of_forall zero_le_one) (hr.mono fun hr =>
        show 1 ≤ 4*(r/4) by linarith)) (.mul_left (.const _) .rfl)
    refine (h.sub (.lpLow hb)).congr ((ev_not.mpr hs).mono fun h =>
      LinearMap.ext fun u => funext fun k => ?_)
    rw [LinearMap.sub_apply, Pi.sub_apply, lpLow_apply, lpLow_apply,
      diagOp_apply, ringCut, ite_eq_right h, Complex.ofReal_sub, sub_mul]

theorem Annular.cutoff (hs : Annular b p s) (hp : Ev (1 ≤ p)) :
    ∃ P : Hy (FOp n I I), StdOp b 0 P ∧ AnnularIn b p P ∧
      Ev (∀ u, Supported (Prod.fst ⁻¹' s) u → P u = u) := by
  obtain ⟨r,R,hr,hR,h⟩ := hs.radii hp
  have h₀ := h.mono And.left
  have ha : Annular b p {k : Λ n | ringCut r R (freq k) ≠ 0} :=
    .of_bounds h₀ hr hR (h.mono fun h _ hk => ringCut_supp h.1 h.2.1 hk)
  refine ⟨_, ringCut_std h₀ (h.mono fun h => h.1.trans h.2.1),
    ⟨_, ha, .of_forall (inSupp_diagOp (fun _ hk =>
      Complex.ofReal_eq_zero.mpr (not_not.mp hk)))⟩, h.mono fun h u hu => funext fun k => ?_⟩
  rw [diagOp_apply]
  by_cases hk : k.1 ∈ s
  · rw [ringCut_one (h.2.2 _ hk), Complex.ofReal_one, one_mul]
  · rw [hu k hk, mul_zero]

end

theorem StdOp.kernel_center (h : StdOp b m T) (hp : Ev (1 ≤ p))
    (hl : AnnularIn b p T) (D : ℝ) (x : Hy (V n))
    {y : Hy (V n)} (hd : Ev (‖y‖ ≤ 1/2)) :
    ‖physKernel T x (y+x)‖ ≲[b] p ^ m * (p ^ n * brk (p • y) ^ (-D)) := by
  have e (x y : V n) : x-(y+x) = -y := by abel
  have hz := h.kernel_bound hp hl D (x := x) (y := y+x)
    (by simpa only [e, norm_neg] using hd)
  simp only [e, smul_neg, brk_neg] at hz
  have hg := hz.mul (show brk (p • y)^(-D) ≲[b] _ from .rfl)
  refine Budget.Bound.trans (.of_abs_le ?_) (hg.trans (.of_abs_le ?_))
  · exact .of_forall (by intro i; rw [mul_assoc, ← Real.rpow_add (brk_pos _), add_neg_cancel,
      Real.rpow_zero, mul_one])
  · filter_upwards [hp] with i hp
    rw [Real.rpow_add (zero_lt_one.trans_le hp), Real.rpow_natCast, mul_assoc]

variable {R : Hy ℝ → Hy ℝ → Prop} [rr : GRel R b] {A : Hy ℝ}

/-! ## The sup bound -/

section
omit [QTAPI]

theorem matrix_mulVec_budget (M : Hy (Matrix J I ℂ)) (v : Hy (I → ℂ)) :
    ‖M *ᵥ v‖ ≲[b] ‖M‖ * ‖v‖ := by
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (.mul_left (.const (Fintype.card I : ℝ)) .rfl)
  refine .of_forall ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_)
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    norm_mul_le_of_le (show ‖M j i‖ ≤ ‖M‖ from Matrix.norm_entry_le_entrywise_sup_norm M)
      (norm_le_pi_norm v i))

/-- Uniform integral estimate by a profile of bounded mass. -/
theorem setIntegral_budget
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [MeasurableSpace X] {μ : Hy (Measure X)}
    {f : Hy (X → E)} {g : Hy (X → ℝ)}
    {s : Hy (Set X)} (hs : Ev (MeasurableSet s))
    (hg : Ev (Integrable g μ ∧ ∀ x, 0 ≤ g x))
    (hm : (∫ x, g x ∂μ) ≲[b] 1)
    (h : ∀ x : Hy X, Ev (x ∈ s) → R ‖f x‖ (A * g x)) :
    R ‖∫ x in s, f x ∂μ‖ A := by
  obtain ⟨C,hc,h₀,hu⟩ := Testable.uniformOn_mul (fun x => x ∈ s)
    (fun x => ‖f x‖) g A h (hg.mono fun h x _ => h.2 x)
  have hp := GRel.mul_left hc hm
  simp only [mul_one] at hp
  refine GRel.pre (.of_le (.of_forall (norm_nonneg _)) ?_) hp
  filter_upwards [hs, hg, h₀, hu] with i hs hg hc h
  have hi := hg.1.const_mul C
  refine (norm_integral_le_of_norm_le hi.restrict
    ((ae_restrict_mem hs).mono fun x hx => h x hx)).trans ?_
  rw [← integral_const_mul]
  exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun x =>
    mul_nonneg hc (hg.2 x))

end

omit [QTAPI] in
include rr in
theorem kernel_integral_budget
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V n → E)}
    (hp : Ev (1 ≤ p)) {D : ℝ} (hD : (n : ℝ) < D)
    (h : ∀ y : Hy (V n), Ev (‖y‖ ≤ 1/2) →
      R ‖f y‖ (A * (p ^ n * brk (p • y) ^ (-D)))) :
    R ‖∫ y in Metric.closedBall 0 (1/2), f y‖ A := by
  refine setIntegral_budget (g := fun y => p ^ n * brk (p • y) ^ (-D))
    (.of_forall measurableSet_closedBall) ?_ ?_
    (fun y hy => h y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy))
  · filter_upwards [hp] with i hp
    have hz := zero_lt_one.trans_le hp
    have hi := integrable_brk_smul (I := Fin n) (s := -D) hz (by simpa)
    rw [Fintype.card_fin] at hi
    exact ⟨hi, fun _ =>
      mul_nonneg (pow_nonneg hz.le _) (Real.rpow_nonneg (brk_nonneg _) _)⟩
  · refine Budget.Bound.trans (.of_abs_le ?_) (.const (∫ y : V n, brk y ^(-D)))
    filter_upwards [hp] with i hp
    have e := integral_brk_smul (I := Fin n) (zero_lt_one.trans_le hp) (-D)
    rw [Fintype.card_fin] at e
    rw [e]

namespace StdOp

theorem sup_physical (h : StdOp b m T) (hp : Ev (1 ≤ p))
    (hl : AnnularIn b p T) {f : Hy (V n → I → ℂ)}
    (hc : Ev (Continuous f)) (ht : Ev (TPer f))
    (hf : ∀ x : Hy (V n), R ‖f x‖ A)
    (x : Hy (V n)) :
    R ‖vsynth (T (vanalyze f)) x‖ (p ^ m * A) := by
  have e : Ev (vsynth (T (vanalyze f)) x =
      ∫ y in Metric.closedBall 0 (1/2), physKernel T x (y+x) *ᵥ f (y+x)) := by
    obtain ⟨s,hs,hin⟩ := hl
    filter_upwards [hin, hs.fiber_finite (I := I) hp, hc, ht] with i hi hs hc ht
    exact hi.kernel_vanalyze_center hs hc ht _
  obtain ⟨D,hD⟩ := exists_gt (n : ℝ)
  refine GRel.pre (.of_abs_le (e.mono fun h => congrArg (fun z => |‖z‖|) h |>.le))
    (kernel_integral_budget hp hD (fun y hd => GRel.pre (matrix_mulVec_budget _ _) ?_))
  exact GRel.post (GRel.mul_right (h.kernel_center hp hl D x hd) (hf _))
    (.of_abs_le (.of_forall (by intro i; rw [mul_right_comm _ _ A])))

theorem sup_synth (h : StdOp b m T) (hp : Ev (1 ≤ p))
    (hl : AnnularIn b p T) {u : Hy (FSeq n I)}
    (hs : Ev (Summable u)) (hu : ∀ x : Hy (V n), R ‖vsynth u x‖ A)
    (x : Hy (V n)) :
    R ‖vsynth (T u) x‖ (p ^ m * A) := by
  refine GRel.pre (.of_abs_le ?_)
    (h.sup_physical hp hl (hs.mono continuous_vsynth) (.of_forall (tper_vsynth _)) hu x)
  filter_upwards [hs] with i h
  rw [vanalyze_vsynth (summable_pr h)]

theorem sup_band (h : StdOp b m T) (hp : Ev (1 ≤ p))
    {s : Hy (Set (Λ n))} (hs : Annular b p s) {u : Hy (FSeq n I)}
    (hl : Ev (Supported (Prod.fst ⁻¹' s) u))
    (hu : ∀ x : Hy (V n), R ‖vsynth u x‖ A)
    (x : Hy (V n)) :
    R ‖vsynth (T u) x‖ (p ^ m * A) := by
  have hsum : Ev (Summable u) :=
    ((hs.fiber_finite hp).and hl).mono fun h => (h.2.finSupp h.1).summable
  obtain ⟨P,hP,ha,he⟩ := hs.cutoff (I := I) hp
  refine GRel.pre (.of_abs_le ?_)
    (((h.comp hP).cong_order (add_zero _)).sup_synth hp (ha.comp _) hsum hu x)
  filter_upwards [he,hl] with i he h
  rw [LinearMap.comp_apply, he u h]

end StdOp

/-! ## Recovering order from operator bounds

If the operator has a better order, we recover any slightly worse
symbolic order. For a left quantization, the column at a lattice
frequency directly gives the Fourier series of the corresponding
symbol slice.
-/

variable {r e : ℝ}

omit [QTAPI] in
private theorem trade_decay (her : r < e) (x y : Hy (V n))
    (z : Hy ℝ) (h : z ≲[b] brk x ^ r)
    (hm : ∀ d : ℝ, z * brk y ^ d ≲[b] brk x ^ m)
    (D : ℝ) :
    z * brk y ^ D ≲[b] brk x ^ e := by
  rcases b.total (brk y ^ D) (brk x ^ (e-r)) with hD|hD
  · simpa only [← Real.rpow_add (brk_pos _), add_sub_cancel] using h.mul hD
  · obtain ⟨a,ha⟩ := exists_gt (max 0 ((m-e)/(e-r)))
    have he : m ≤ e + (e-r)*a := by
      have := (div_lt_iff₀' (sub_pos.mpr her)).mp ((le_max_right ..).trans_lt ha)
      linarith only [this]
    have hp := rpow_bound hD (.of_forall (Real.rpow_nonneg (brk_nonneg _) _))
      ((le_max_left ..).trans ha.le)
    simp only [← Real.rpow_mul (brk_nonneg _)] at hp
    have ht : z * brk y ^ D * brk y ^ (D*a) ≲[b] brk x ^ e * brk y ^ (D*a) := by
      simp only [mul_assoc, ← Real.rpow_add (brk_pos _)]
      refine (hm _).trans ((brk_pow_mono x he).trans ?_)
      simp only [Real.rpow_add (brk_pos _)]
      exact Budget.Bound.mul .rfl hp
    simpa only [mul_assoc, ← Real.rpow_add (brk_pos _),
      add_neg_cancel, add_neg_cancel_right, Real.rpow_zero, mul_one]
      using ht.mul (show brk y ^ (-(D*a)) ≲[b] _ from .rfl)

private theorem StdOp.mat_trade (h : StdOp b m T) (hr : OrdOp b r T)
    (her : r < e) (k : Hy (Λ n × J)) (q : Hy (Λ n × I)) (D : ℝ) :
    ‖mat T k q‖ * sob D (k.1-q.1) ≲[b] vsob e q := by
  have hu : ‖mat T k q‖ ≲[b] vsob r q := by
    simpa only [vsob_apply, sob_apply, Real.rpow_zero, zero_add, one_mul]
      using (hr.bd 0).mat_le k q
  exact trade_decay her _ _ _ hu (fun d => h.mat_decay k q d) D

omit [QTAPI] in
private theorem slice_decay {f : V n → Matrix J I ℂ} (hp : TPer f) (hc : Continuous f)
    {s c : ℝ} (hs : s < -(n:ℝ)) (h₀ : 0 ≤ c)
    (h : ∀ α j i, ‖manalyze f α j i‖ * sob (-s) α ≤ c) (x : V n) :
    ‖f x‖ ≤ c * ∑' α : Λ n, sob s α := by
  refine (Matrix.norm_le_iff
    (mul_nonneg h₀ (tsum_nonneg fun _ => ((sob s).pos _).le))).mpr fun j i => ?_
  let g (x) := f x j i
  have hb (α) : ‖analyze g α‖ ≤ c * sob s α := by
    have ht := h α j i
    rw [sob_neg, Wt.inv_apply, ← div_eq_mul_inv] at ht
    exact (div_le_iff₀ ((sob s).pos _)).mp ht
  have ht := (summable_sob hs).hasSum.mul_left c
  have ha : Summable (analyze g) := .of_norm_bounded ht.summable hb
  have gp : TPer g := fun x k => by simp only [g, hp x k]
  change ‖g x‖ ≤ _
  rw [← synth_analyze gp (hc.matrix_elem j i) ha]
  exact (norm_synth_le ha x).trans (hasSum_le hb ha.norm.hasSum ht)

variable {a : Hy (MSym n I J)}

theorem SymOn.left_lattice (ha : Symb b 1 0 m a)
    (hr : OrdOp b r (qt 0 a)) (her : r < e) (q : Hy (Λ n)) (x : Hy (V n)) :
    ‖a (x,freq q)‖ ≲[b] sob e q := by
  obtain ⟨s,hs⟩ := exists_lt (-(n:ℝ))
  have hd (α : Hy (Λ n)) (j : Hy J) (i : Hy I) :
      ‖xhat a α (freq q) j i‖ * sob (-s) α ≲[b] sob e q := by
    simpa only [mat_qt, qtCenter_zero, add_sub_cancel_right, vsob_apply, sob_apply] using
      (ha.std 0).mat_trade hr her (α+q,j) (q,i) (-s)
  obtain ⟨c,hc,h₀,h⟩ := Testable.uniformOn_const (R := b.Bound) (fun _ => True)
    (fun p : Λ n × J × I => ‖xhat a p.1 (freq q) p.2.1 p.2.2‖ * sob (-s) p.1)
    (sob e q) fun p _ => hd p.1 p.2.1 p.2.2
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (hc.mul_right (.const (∑' α : Λ n, sob s α)))
  filter_upwards [ha.per,ha.continuous,h₀,h] with t hp hf hc h
  exact slice_decay (hp _) (hf.comp (continuous_id.prodMk continuous_const)) hs hc
    (fun α j i => (le_abs_self _).trans (h (α,j,i) trivial)) _

section
omit [QTAPI]

private theorem brk_same_near {ξ η : Hy (V n)} (h : ‖ξ-η‖ ≲[b] 1) :
    brk ξ ≐[b] brk η := by
  have h₁ : brk ξ - brk η ≲[b] 1 :=
    Budget.Bound.trans (.of_abs_le (.of_forall ((abs_brk_sub_le _ _).trans (le_abs_self _))))
      (.mul_left (.const _) h)
  have hx : 1 ≲[b] brk ξ := .of_le (.of_forall zero_le_one) (.of_forall (one_le_brk _))
  have hy : 1 ≲[b] brk η := .of_le (.of_forall zero_le_one) (.of_forall (one_le_brk _))
  ugrow [h₁,hx,hy]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem seg_bound (g : PS n → E) (hg : ContDiff ℝ 1 g) (z v) :
    ∃ t ∈ Set.Icc (0:ℝ) 1,
      ‖g z - g (z+v)‖ ≤ ‖fderiv ℝ g (z+t • v) v‖ := by
  have hc := hg.continuous_fderiv one_ne_zero
  obtain ⟨t,ht,h⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one))
    (((hc.comp ((continuous_const (y := z)).add
      (continuous_id.smul (continuous_const (y := v))))).clm_apply
        (continuous_const (y := v))).norm.continuousOn)
  have hd (s : ℝ) : HasDerivAt (fun t => g (z+t • v)) (fderiv ℝ g (z+s • v) v) s :=
    (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s (by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add z)
  refine ⟨t,ht,?_⟩
  rw [norm_sub_rev]
  simpa using (convex_Icc (𝕜 := ℝ) 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) (fun _ hs => h hs)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)

theorem SymOn.freq_near {g : Hy (PS n → E)} {ρ δ : ℝ}
    (hg : Symb b ρ δ m g) (x ξ : Hy (V n))
    {v : Hy (V n)} (hv : ‖v‖ ≲[b] 1) :
    ‖g (x,ξ) - g (x,ξ+v)‖ ≲[b] brk ξ ^ (m-ρ) := by
  have hd : Symb b ρ δ (m-ρ) (fun z => fderiv ℝ g z (0,v)) := by
    simp only [fderiv_phase _ _ ((0,_) : PS n), Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      zero_add]
    refine SymOn.sum_apply (f := fun i => v i • pξ i g) fun i _ =>
      (hg.pξ i).const_smul_of_bound (Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (norm_le_pi_norm _ _))) hv)
  have hc : Ev (ContDiff ℝ 1 g) := by simpa using hg.cd (j := 1) le_top
  obtain ⟨t,h⟩ := ev_exists.mp (hc.mono fun h => seg_bound g h (x,ξ) (0,v))
  have ht : ‖t‖ ≲[b] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (h.mono fun h => by
      rw [Real.norm_eq_abs, abs_of_nonneg h.1.1]
      exact h.1.2)
  have he : ‖((x,ξ) + t • (0,v)).2 - ξ‖ ≲[b] 1 := by
    simpa [norm_smul] using ht.mul_left hv
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((hd.val ((x,ξ) + t • (0,v))).trans (brk_pow_same (brk_same_near he) _).1)
  filter_upwards [h] with i h
  simpa only [Prod.mk_add_mk, add_zero] using h.2

private theorem nearest (ξ : Hy (V n)) :
    ∃ q : Hy (Λ n), ‖freq q - ξ‖ ≲[b] 1 := by
  obtain ⟨q,h⟩ := ev_exists.mp (.of_forall (exists_norm_add_grid_le
    (-((2*π)⁻¹ • ξ))))
  refine ⟨q, Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.const (‖2*π‖*(1/2)))⟩
  filter_upwards [h] with i h
  have e : freq q - ξ = (2*π) • (-((2*π)⁻¹ • ξ) + grid q) := by
    rw [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ (by positivity), one_smul, ← freq_grid]
    abel
  rw [e,norm_smul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

end

private theorem recover_step (ha : Symb b 1 0 m a)
    (hr : OrdOp b r (qt 0 a)) (her : r < e) (hm : m-1 < e) :
    Symb b 1 0 e a := by
  obtain ⟨s,hs,hse⟩ := exists_between (max_lt her hm)
  refine ha.improve_order le_rfl (fun z _ => ?_) hse
  obtain ⟨q,hq⟩ := nearest (b := b) z.2
  have hp := ha.left_lattice hr ((le_max_left ..).trans_lt hs) q z.1
  have ht := (ha.freq_near z.1 z.2 hq).trans (brk_pow_mono _ ((le_max_right ..).trans hs.le))
  simp only [Prod.mk.eta, add_sub_cancel] at ht
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_norm_sub_add _ _)))
    (ht.add (hp.trans (brk_pow_same (brk_same_near hq) s).1))

theorem SymOn.of_ord_left (ha : Symb b 1 0 m a)
    (hr : OrdOp b r (qt 0 a)) (her : r < e) :
    Symb b 1 0 e a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * (m-e))
  induction k generalizing e with
  | zero =>
    rw [Nat.cast_zero] at hk
    exact ha.mono_order (by linarith)
  | succ k ih =>
    rw [Nat.cast_succ] at hk
    have h := ih (e := e+1/2) (by linarith) (by linarith)
    exact recover_step h hr her (by linarith)

theorem StdOp.of_ord (h : StdOp b m T) (hr : OrdOp b r T) (her : r < e) :
    StdOp b e T := by
  intro s
  obtain ⟨a,ha,hq⟩ := h (min r s)
  exact ⟨a, ha.of_ord_left
    (by simpa using hr.sub (hq.mono_order (min_le_left ..))) her,
    hq.mono_order (min_le_right ..)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
