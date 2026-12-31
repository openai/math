module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Corr
import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.TimeGroup.Test
import OAI.LieTheory.Langlands.IBP

/-!
# Smooth energy estimates on windows
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open LieTheory.Langlands

open TimeGroup ArithmeticIntersections

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

/-- Envelope for signals. -/
structure View {G : Type*} (T : ℝ) (f : TimeGroup G → ℝ) : Prop where
  pos : 0 < T
  nn : 0 ≤ f
  le : ∀ x, f x ≤ T
  inside : support f ⊆ window G T

variable {T : ℝ} {f g : TimeGroup G → ℝ}

omit [MeasurableSpace G] [BorelSpace G] in
lemma compact_window (T : ℝ) : IsCompact (window G T) := by
  have h : IsCompact (Icc (-T) T ×ˢ (univ : Set G)) := isCompact_Icc.prod isCompact_univ
  let F : ℝ × G → TimeGroup G := fun z => (Multiplicative.ofAdd z.1, z.2)
  have e : F '' (Icc (-T) T ×ˢ (univ : Set G)) = window G T := by
    ext ⟨x,y⟩
    have hx : ∀ a : ℝ, Multiplicative.ofAdd a = x ↔ a = x.toAdd := fun _ => Iff.rfl
    simp [F, window, abs_le, hx]
  exact e ▸ h.image (show Continuous F from by unfold F; fun_prop)

omit [MeasurableSpace G] [BorelSpace G] in
lemma View.tsupp (v : View T f) : tsupport f ⊆ window G T :=
  closure_minimal v.inside (compact_window T).isClosed

omit [Group G] [TopologicalSpace G] [IsCompactLie G] [MeasurableSpace G] [BorelSpace G] in
lemma View.mono (v : View T f) (hg : 0 ≤ g) (h : g ≤ f) : View T g :=
  ⟨v.pos, hg, fun x => (h x).trans (v.le x), fun _ hg' =>
    v.inside ((hg _).lt_of_ne' hg' |>.trans_le (h _)).ne'⟩

omit [Group G] [IsCompactLie G] [BorelSpace G] in
lemma exists_view (c : Profile G) : ∃ T, View T (c : TimeGroup G → ℝ) := by
  rcases c.bdd with ⟨C, hC⟩
  rcases c.hasCompactSupport.exists_bound_of_continuousOn
    (show Continuous (fun z : TimeGroup G => z.1.toAdd) from by fun_prop).continuousOn
    with ⟨M, hM⟩
  refine ⟨max 1 (max C M), lt_max_of_lt_left one_pos, c.nonneg,
    fun x => ?_, fun x hx => ?_⟩
  · simpa only [Profile.norm_apply] using (hC x).trans ((le_max_left C M).trans (le_max_right 1 _))
  · exact (hM x (subset_closure hx)).trans ((le_max_right C M).trans (le_max_right 1 _))

omit [Group G] [IsCompactLie G] in
lemma signal_view (c : Profile G) : ∃ T : ℝ, ∀ {a : Profile G}, a ≤ c →
    View T (a.signal : TimeGroup G → ℝ) := by
  rcases exists_view c.signal with ⟨T, v⟩
  refine ⟨T, fun {a} h => v.mono a.signal.nonneg (fun x => ?_)⟩
  rw [Profile.signal_apply, Profile.signal_apply]
  exact mul_le_mul_of_nonneg_left (h x) (Real.exp_pos _).le

def half (x : TimeGroup G) := Real.exp (x.1.toAdd / 2)

omit [MeasurableSpace G] [BorelSpace G] in
lemma smooth_half : Smooth (half (G := G)) :=
  (smooth_time (G := G)).postcomp (show ContDiff ℝ _ (fun t : ℝ => Real.exp (t/2)) from by fun_prop)


lemma signal_test {a : Profile G} (ha : Smooth a) : IsGroupTest a.signal := by
  refine ⟨?_, a.signal.hasCompactSupport⟩
  rw [funext a.signal_apply]
  exact smooth_half.mul ha

/-- Elementary integral bound on a window. -/
lemma band (T C : ℝ) (h : support f ⊆ window G T) (hc : 0 ≤ C)
    (hf : ∀ x ∈ window G T, f x ≤ C) :
    (∫ x, f x ∂kappa G) ≤ (kappa G).real (window G T) * C := by
  have w := compact_window (G := G) T
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by exact notMem_support.mp (mt (@h x) hx)), ← smul_eq_mul, ← setIntegral_const]
  by_cases hf' : IntegrableOn f (window G T) (kappa G)
  · exact setIntegral_mono_on hf' (integrableOn_const w.measure_lt_top.ne) w.measurableSet hf
  · rw [integral_undef hf']
    exact integral_nonneg fun _ => hc

variable (G) in
def normCap (T : ℝ) : ℝ := (kappa G).real (window G T) * T^2

lemma View.mean_sq (v : View T f) : (∫ x, f x^2 ∂kappa G) ≤ normCap G T := by
  exact band _ _ (fun x hx => v.inside (fun e => hx (by dsimp; simp [e])))
    (sq_nonneg _) (fun x _ => pow_le_pow_left₀ (v.nn x) (v.le x) _)


lemma View.pole_nn (v : View T f) : 0 ≤ poleCost f :=
  mul_nonneg (integral_nonneg fun x => mul_nonneg (v.nn x) (Real.exp_pos _).le)
    (integral_nonneg fun x => mul_nonneg (v.nn x) (Real.exp_pos _).le)

lemma View.pole (v : View T f) :
    poleCost f ≤ ((kappa G).real (window G T) * (T * Real.exp (T/2))) ^ 2 := by
  have h := v.pos.le
  rw [sq]
  unfold poleCost
  refine mul_le_mul ?_ ?_ (integral_nonneg fun x => mul_nonneg (v.nn x) (Real.exp_pos _).le)
    (by positivity)
  all_goals
    refine band _ _ (support_mul_subset_left _ _ |>.trans v.inside) (by positivity)
      (fun x hx => mul_le_mul (v.le x) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le h)
    change |x.1.toAdd| ≤ T at hx
    rcases abs_le.mp hx with ⟨_,_⟩; linarith

lemma View.jump (v : View T f) (hf : IsGroupTest f) (z : TimeGroup G) :
    _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.jump f z ≤ 2 * normCap G T := by
  have hn : 0 ≤ corr f f z := integral_nonneg fun _ => mul_nonneg (v.nn _) (v.nn _)
  rw [corr_jump hf, corr_one]
  linarith [v.mean_sq]

variable (G) in
def slack (T : ℝ) : ℝ :=
  ((kappa G).real (window G T) * (T * Real.exp (T/2))) ^ 2 +
    |jumpCoeff (2*T)| * normCap G T

/-- Dirichlet term. -/
def grad (F : Frame G) (f : TimeGroup G → ℝ) :=
  (∑ j, ∫ x, leftDeriv (F.V j) f x ^ 2 ∂kappa G) / 2


lemma fee {W : LieWave G} {E : (TimeGroup G → ℝ) → ℝ≥0∞} (he : HasWaveCost E W)
    (v : View T f) (hf : IsGroupTest f) :
    IntegrableOn (jump f) (window G (2*T)) W.Ω ∧
    |(E f).toReal - grad (frame W) f - (∫ z in window G (2*T), jump f z ∂W.Ω)/4| ≤ slack G T := by
  have hv : SpanLE f (2*T) := by
    intro x hx y hy
    have h : |x.1.toAdd| ≤ T := v.inside hx
    have k : |y.1.toAdd| ≤ T := v.inside hy
    rw [abs_le] at *; constructor <;> linarith
  rcases he.jump_eq (mul_pos (by norm_num) v.pos) hf hv with ⟨hi,h⟩
  refine ⟨hi, ?_⟩
  rw [h, diff_corr hf]
  unfold grad
  rw [show ∀ a b c : ℝ, a + b - -c/2 - c/2 - b = a from fun _ _ _ => by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg v.pole_nn]
    exact v.pole
  · rw [abs_mul, abs_of_nonneg (integral_nonneg (fun x => sq_nonneg (f x)))]
    exact mul_le_mul_of_nonneg_left v.mean_sq (abs_nonneg _)


lemma grad_signal (F : Frame G) {a : Profile G} (ha : Smooth a) :
    grad F a.signal = ∫ x, F.dir a x ∂kappa G := by
  have id (j) (x) : leftDeriv (F.V j) a.signal x ^ 2 =
      scale x * F.left j a x ^ 2 := by
    rw [show leftDeriv (F.V j) a.signal x = F.left j a.signal x
      from (F.left_eq (signal_test ha).smooth _ _).symm]
    simp [Frame.left, Frame.path, deriv_const_mul_field, mul_pow, scale, ← Real.exp_nat_mul,
      show 2 * (x.1.toAdd/2) = x.1.toAdd from by ring]
  unfold grad
  rw [← integral_finsetSum, ← integral_div]
  · simp [id, ← Finset.mul_sum, Frame.dir, div_mul_eq_mul_div]
  · intro j _
    simpa [sq] using corr_integrable (test_leftDeriv (F.V j) (signal_test ha))
      (test_leftDeriv (F.V j) (signal_test ha)) 1

lemma jump_speed (T : ℝ) (ht : 0 < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Profile G), View T a → Smooth a →
      ∀ (B : ℝ), 1 ≤ B → (∀ x, ‖leftD a x‖ ≤ B) →
      ∀ V, jump a.signal (LieAlg.exp V) ≤ (K * ‖V‖ ^ 2) * B^2 := by
  rcases (compact_window (G := G) T).exists_bound_of_continuousOn
    (smooth_half.leftD (m := 0) (by simp)).continuous.continuousOn with ⟨C, hC⟩
  let R := Real.exp (T/2) + |C| * T
  have hR : 0 < R := by unfold R; positivity

  refine ⟨(kappa G).real (window G T) * R^2, by positivity, ?_⟩
  intro a v ha B hB ha' V
  have h := jump_exp_le V (signal_test ha) 1
  rw [one_smul, one_pow, one_mul] at h
  refine h.trans ((band T ((R * ‖V‖ * B)^2) ?_ (sq_nonneg _) ?_).trans (by apply le_of_eq; ring))
  · have h : support a.signal ⊆ support a := by
      intro x hx e
      exact hx (by simp [e])
    refine fun x hx => v.tsupp (closure_mono h (tsupport_leftDeriv_subset V _
      (subset_closure (fun e => hx ?_))))
    dsimp; rw [e]; norm_num
  · intro x hx
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    have hu : ‖leftDeriv V half x‖ ≤ |C| * ‖V‖ :=
      ((leftD half x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((hC x hx).trans (le_abs_self _)) (norm_nonneg _))
    have hv : ‖leftDeriv V a x‖ ≤ B * ‖V‖ :=
      ((leftD a x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (ha' _) (norm_nonneg _))
    rw [show (a.signal : TimeGroup G → ℝ) = fun x => half x • a x from funext a.signal_apply,
        leftDeriv_smul (smooth_half.of_le (by simp)) (ha.of_le (by simp))]
    rw [← Real.norm_eq_abs]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, a.norm_apply]
    have hh : ‖half x‖ ≤ Real.exp (T/2) := by
      have hh : x.1.toAdd ≤ T := (le_abs_self _).trans hx
      unfold half
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      gcongr

    have hx' : a x ≤ T * B := (v.le _).trans (le_mul_of_one_le_right ht.le hB)
    refine (add_le_add (mul_le_mul hh hv (by positivity) (by positivity))
      (mul_le_mul hu hx' (a.nonneg _) (by positivity))).trans ?_
    unfold R; apply le_of_eq; ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
