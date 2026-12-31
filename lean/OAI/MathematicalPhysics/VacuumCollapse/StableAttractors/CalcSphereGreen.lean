module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereGreenDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereCasimir
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereEigen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereIBP
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Harm -- internal
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure -- internal
import Mathlib.Analysis.PSeries

-- internal

/-!
# Resolvent on the two-sphere

Lift to Spin to get a representation by averages of rotations. This
makes differentiation and estimates with parameters transparent. No
Sobolev theory needed for this inverse.

For `S = Δ + λ_l` (`angShift`), `P` (`angProj`), `G` (`angSolve`),
acting on C² data:

* `angProj_shift`, `angSolve_shift`: `P S = 0`, `G S = Id - P`.
  These follow by applying the specification on
  Spin with degree doubled, to the orbit map, by the Casimir formula.
* `shift_angProj`, `shift_angSolve`: `S P = 0`, `S G = Id - P`.
  Indeed kernel actions commute with the angular Laplacian, by
  orthogonality of each rotation.
* Thus P projects to eigenspace l (`angProj_eigen`, `IsAngEig.angProj_eq`).
  Also `cOn_angProj`, `cOn_angSolve` (regularity).

For existence, now work on Spin with arbitrary degree l. The
telescoping resolvent identity in `Kernel` lets us recover `f(1)`
minus a low-mode average of f by integration of `S f` against a
negative measure (negative of `tail`; see `tail_eq`). The remainder
is integration against a multiple of K_l, thus a finite sum of modes.
Leaving just its mode-l piece as the projection kernel, the lower
modes can themselves be recovered by integration against `S f`
(`correction` and integration by parts).
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open MeasureTheory Filter Topology

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞}

namespace Spin

section
open HasIntegral.Extensions

-- begin internal

open Harm
open scoped ENNReal

section Construction

variable {T : Measure (X 4)} {f : X 4 → E} {w : X 4 → ℝ}

/- Realize a continuous weight minus T as a Kernel. -/

private def μ (w : X 4 → ℝ) : Measure (X 4) :=
  (area 4).withDensity fun q => ENNReal.ofReal (w q)

private lemma support_μ (w) : ∀ᵐ q ∂(μ w), q ∈ shell 4 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_area _)

private lemma mass_μ (hw : ContinuousOn w (shell 4)) (hp : ∀ q ∈ shell 4, 0 ≤ w q) :
    μ w Set.univ = ENNReal.ofReal (∫ q, w q ∂(area 4)) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_area hw)
    ((ae_area 4).mono fun q h => hp q h), μ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

private lemma finite_μ (hw : ContinuousOn w (shell 4)) (hp : ∀ q ∈ shell 4, 0 ≤ w q) :
    IsFiniteMeasure (μ w) :=
  ⟨by rw [mass_μ hw hp]; exact ENNReal.ofReal_lt_top⟩

private lemma int_μ (hw : ContinuousOn w (shell 4)) (hp : ∀ q ∈ shell 4, 0 ≤ w q) (f : X 4 → E) :
    ∫ q, f q ∂(μ w) = ∫ q, w q • f q ∂(area 4) := by
  rw [μ, integral_withDensity_eq_integral_toReal_smul₀
    (integrable_area hw).aemeasurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae ((ae_area 4).mono fun q h => by simp only [ENNReal.toReal_ofReal (hp q h)])

omit [NormedSpace ℝ E] in
private lemma int_of_support [IsFiniteMeasure T] (ht : ∀ᵐ q ∂T, q ∈ shell 4)
    (hf : ContinuousOn f (shell 4)) : Integrable f T := by
  rw [← Measure.restrict_eq_self_of_ae_mem ht]
  exact hf.integrableOn_compact (isCompact_shell 4)

private lemma represent (hw : ContinuousOn w (shell 4))
    [IsFiniteMeasure T] (ht : ∀ᵐ q ∂T, q ∈ shell 4) :
    ∃ K : Kernel, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : X 4 → E), ContinuousOn f (shell 4) →
      K.eval f = (∫ q, w q • f q ∂(area 4)) - ∫ q, f q ∂T := by
  let a q := max (w q) 0
  let b q := a q - w q
  have ha : ContinuousOn a (shell 4) := hw.sup continuousOn_const
  have hb : ContinuousOn b (shell 4) := ha.sub hw
  have pa (q) (_ : q ∈ shell 4) : 0 ≤ a q := le_max_right _ _
  have pb (q) (_ : q ∈ shell 4) : 0 ≤ b q := sub_nonneg.mpr (le_max_left _ _)
  have := finite_μ hb pb
  refine ⟨⟨μ a, μ b + T, finite_μ ha pa, inferInstance, support_μ _,
    ae_add_measure_iff.mpr ⟨support_μ _, ht⟩⟩, ?_⟩
  intro E _ _ f hf
  unfold Kernel.eval
  dsimp only
  rw [integral_add_measure (int_of_support (support_μ b) hf) (int_of_support ht hf),
    int_μ ha pa, int_μ hb pb, ← sub_sub]
  rw [← integral_sub]
  · simp only [← sub_smul, b, sub_sub_cancel]
  · exact integrable_area (ha.smul hf)
  · exact integrable_area (hb.smul hf)

/- Tail measure. -/

variable (l : ℕ)

private lemma gap (n : ℕ) : ((n : ℝ) + 1)^2 ≤ angEig 4 (l+n+1) - angEig 4 l := by
  rw [angEig_sub, sq]
  push_cast
  rw [add_assoc, add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private def coeff (n : ℕ) : ℝ :=
  boost 4 l (l+n+1) / (angEig 4 (l+n+1) - angEig 4 l)

private lemma coeff_nonneg (n) : 0 ≤ coeff l n :=
  (div_pos (boost_pos (by decide) (by omega)) ((gap l n).trans_lt' (by positivity))).le

private lemma coeff_sum : Summable (coeff l) := by
  have s : Summable fun n : ℕ => 2 / ((n : ℝ) + 1)^2 := by
    simpa only [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one] using
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 2
  refine s.of_norm_bounded_eventually_nat ?_
  have h : Tendsto (fun n : ℕ => l+n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ _; omega) tendsto_id
  filter_upwards [((boost_limit 4 l).comp h).eventually (ge_mem_nhds one_lt_two)] with n hn
  rw [Real.norm_of_nonneg (coeff_nonneg l n)]
  exact div_le_div₀ (by norm_num) hn (by positivity) (gap l n)

private def term (n : ℕ) (q : X 4) : ℝ :=
  coeff l n * kernel (l+n+1) one q

private lemma term_nonneg (n q) (h : q ∈ shell 4) : 0 ≤ term l n q :=
  mul_nonneg (coeff_nonneg l n) (kernel_nonneg one_mem h _)

private lemma term_cont (n) : ContinuousOn (term l n) (shell 4) :=
  continuousOn_const.mul (kernel_c _ _).continuousOn

private def tail : Measure (X 4) :=
  Measure.sum fun n => μ (term l n)

private lemma tail_finite : IsFiniteMeasure (tail l) := by
  have e (n) : μ (term l n) Set.univ = ENNReal.ofReal (coeff l n) := by
    rw [mass_μ (term_cont l n) (term_nonneg l n)]
    unfold term
    rw [integral_const_mul, (kernel_int one_mem _).eq, mul_one]
  constructor
  rw [tail, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (coeff_nonneg l) (coeff_sum l)]
  exact ENNReal.ofReal_lt_top

private lemma tail_support : ∀ᵐ q ∂(tail l), q ∈ shell 4 :=
  Measure.ae_sum_iff.mpr fun _ => support_μ _

private lemma shift_cont (hf : COn 2 f (shell 4)) :
    ContinuousOn (angShift l f) (shell 4) :=
  (hf.angLap (l := 0) le_rfl).continuousOn.add (continuousOn_const.smul hf.continuousOn)

private lemma tail_eq [CompleteSpace E] (hf : COn 2 f (shell 4)) :
    ∫ q, angShift l f q ∂(tail l) = boost 4 l l • mean l f one - f one := by
  let t n := boost 4 l (l+n) • mean (l+n) f one
  have ht : Tendsto t atTop (𝓝 (f one)) :=
    (boosted_limit one_mem hf.continuousOn l).comp
      (tendsto_atTop_mono (fun n => Nat.le_add_left n l) tendsto_id)
  have := tail_finite l
  have hs := hasSum_integral_measure
    (int_of_support (T := tail l) (tail_support l) (shift_cont l hf))
  have e (n) : ∫ q, angShift l f q ∂(μ (term l n)) = t n - t (n+1) := by
    rw [int_μ (term_cont l n) (term_nonneg l n)]
    simp_rw [term, mul_smul]
    rw [integral_smul, ← neg_sub, ← neg_inj, neg_neg, ← neg_smul]
    exact telescoping (by decide) one_mem hf (Nat.le_add_right _ _)
  refine tendsto_nhds_unique hs.tendsto_sum_nat ((tendsto_const_nhds.sub ht).congr' ?_)
  filter_upwards with n
  simp_rw [e, Finset.sum_range_sub']
  rfl

/- Split off the resonant part of the residual kernel. -/

private lemma correction :
    ∃ p g : X 4 → ℝ, IsAngEig l p ∧ COn 2 g (shell 4) ∧
      ∀ q ∈ shell 4, angShift l g q = boost 4 l l * kernel l one q - p q := by
  obtain ⟨z, hz, ez⟩ := kernel_split (by decide) one_mem l
  obtain ⟨v, -, reg, solve⟩ := solve_low (n := l) (d := 4) (by decide)
    (fun i hi => hz i (by omega)) (boost 4 l l)
  refine ⟨fun q => boost 4 l l * z l q, _, (hz l (by omega)).smul _, reg, fun q h => ?_⟩
  rw [ez, Finset.sum_range_succ, mul_add, add_sub_cancel_right]
  exact solve q h

private lemma shift_pair (hw : COn 2 w (shell 4)) (hf : COn 2 f (shell 4)) :
    ∫ q, w q • angShift l f q ∂(area 4) = ∫ q, angShift l w q • f q ∂(area 4) := by
  have hf' := (hf.angLap (l := 0) le_rfl).continuousOn
  have hw' := (hw.angLap (l := 0) le_rfl).continuousOn
  simp only [angShift, smul_add, add_smul, smul_eq_mul, mul_smul,
    smul_comm (w _) (angEig _ _)]
  rw [integral_add, integral_add, integral_angLap_smul hw hf]
  · exact integrable_area (hw'.smul hf.continuousOn)
  · exact integrable_area (continuousOn_const.smul (hw.continuousOn.smul hf.continuousOn))
  · exact integrable_area (hw.continuousOn.smul hf')
  · exact integrable_area (continuousOn_const.smul (hw.continuousOn.smul hf.continuousOn))

end Construction

-- end internal

/-- The basic Green kernels exist on Spin. -/
theorem exists_green (l : ℕ) : ∃ p g, IsGreen l p g := /-impl-/ by
  obtain ⟨p, g, hp, hg, e⟩ := correction l
  obtain ⟨P, hP⟩ := represent (T := 0) hp.continuousOn (by simp)
  have := tail_finite l
  obtain ⟨G, hG⟩ := represent hg.continuousOn (tail_support l)
  refine ⟨P, G, ?_⟩
  intro E _ _ _ f hf
  constructor
  · rw [hP _ (shift_cont l hf), integral_zero_measure, sub_zero, shift_pair l hp.reg hf]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_area 4] with q h
    rw [angShift, hp.lap q h, neg_smul, neg_add_cancel, zero_smul]
  · have h : ∫ q, angShift l g q • f q ∂(area 4) =
        boost 4 l l • mean l f one - ∫ q, p q • f q ∂(area 4) := by
      refine (HasIntegral.congr (((mean_int _ _ hf.continuousOn).smul _).sub
        (integrable_area (hp.continuousOn.smul hf.continuousOn)).hasIntegral) ?_).eq
      filter_upwards [ae_area 4] with q hq
      rw [e q hq, sub_smul, mul_smul, Pi.smul_apply']
    rw [hG _ (shift_cont l hf), hP _ hf.continuousOn, integral_zero_measure, sub_zero,
      tail_eq l hf, shift_pair l hg hf, h]
    abel

end

theorem green_spec (l : ℕ) : IsGreen l (green l).1 (green l).2 := by
  obtain ⟨p, g, h⟩ := exists_green l
  exact Classical.epsilon_spec (p := fun k : Kernel × Kernel => IsGreen l k.1 k.2)
    ⟨(p, g), h⟩

namespace Kernel

variable (K : Kernel)

lemma eval_congr {f g : X 4 → E} (h : Set.EqOn f g (shell 4)) :
    K.eval f = K.eval g :=
  congrArg₂ (· - ·) (integral_congr_ae (K.ae_pos.mono fun _ hp => h hp))
    (integral_congr_ae (K.ae_neg.mono fun _ hp => h hp))

lemma eval_smul (c : ℝ) (f : X 4 → E) :
    K.eval (fun p => c • f p) = c • K.eval f := by
  simp only [eval, integral_smul, smul_sub]

lemma apply_congr {f g : X 3 → E} (h : Set.EqOn f g (shell 3)) :
    Set.EqOn (K.apply f) (K.apply g) (shell 3) :=
  fun _ hx => K.eval_congr fun _ hp => h (act_mem hp hx)

variable [CompleteSpace E]

section
variable [Axes F ι] [Finite ι] {f : F → X 4 → E} {x : F}

private lemma jets (h : ∀ p ∈ shell 4, CAt k (fun z => f z.1 z.2) (x, p)) :
    IntJet k K.pos f x ∧ IntJet k K.neg f x := /-impl-/
  ⟨intJet_compact_measure (isCompact_shell _) K.ae_pos h,
    intJet_compact_measure (isCompact_shell _) K.ae_neg h⟩

include ι in
lemma cAt_eval (h : ∀ p ∈ shell 4, CAt k (fun z => f z.1 z.2) (x, p)) :
    CAt k (fun x => K.eval (f x)) x :=
  (K.jets h).1.reg.sub (K.jets h).2.reg

lemma pd_eval (i : ι) (h : ∀ p ∈ shell 4, CAt 1 (fun z => f z.1 z.2) (x, p)) :
    pd i (fun x => K.eval (f x)) x = K.eval (fun p => pd i (fun y => f y p) x) := by
  obtain ⟨hp, hn⟩ := K.jets h
  unfold eval
  rw [pd_sub i hp.reg.diff1 hn.reg.diff1, (hp.has_pd le_rfl i).eq, (hn.has_pd le_rfl i).eq]

end

lemma shift_eval {d : ℕ} (l : ℕ) {f : X d → X 4 → E} {x : X d}
    (h : ∀ p ∈ shell 4, CAt 2 (fun z => f z.1 z.2) (x, p)) :
    angShift l (fun x => K.eval (f x)) x =
      K.eval (fun p => angShift l (fun y => f y p) x) := by
  obtain ⟨hp, hn⟩ := K.jets h
  have e {μ : Measure (X 4)} (ha : ∀ᵐ p ∂μ, p ∈ shell 4) (hj : IntJet 2 μ f x) :
      HasIntegral μ (fun p => angShift l (fun y => f y p) x)
        (angShift l (fun x => ∫ p, f x p ∂μ) x) :=
    (hj.has_angLap le_rfl (ha.mono fun p h' => (h p h').left)).add
      ((hj.has_pds [] (by simp)).smul _)
  unfold eval
  rw [(e K.ae_pos hp).eq, (e K.ae_neg hn).eq]
  unfold angShift
  rw [angLap_sub hp.reg hn.reg, smul_sub]
  abel

omit [CompleteSpace E] in
private lemma family {f : X 3 → E} (hf : COn k f (shell 3)) {x : X 3}
    (hx : x ∈ shell 3) (p) (hp : p ∈ shell 4) :
    CAt k (fun z => f (act z.2 z.1)) (x, p) :=
  (hf _ (act_mem hp hx)).chain (x := (x, p)) (f := fun z => act z.2 z.1) (by unfold CAt; fun_prop)

lemma cOn_apply {f : X 3 → E} (hf : COn k f (shell 3)) : COn k (K.apply f) (shell 3) := by
  intro x hx
  unfold Kernel.apply
  exact K.cAt_eval (f := fun y p => f (act p y)) (family hf hx)

lemma shift_apply (l : ℕ) {f : X 3 → E} (hf : COn 2 f (shell 3))
    {x : X 3} (hx : x ∈ shell 3) :
    angShift l (K.apply f) x = K.apply (angShift l f) x := by
  unfold Kernel.apply
  rw [K.shift_eval l (f := fun x p => f (act p x)) (family hf hx)]
  refine K.eval_congr fun p hp => ?_
  simp only [angShift]
  congr 1
  exact angLap_map (actL p) (len_act_of_mem hp) (hf _ (act_mem hp hx))

end Kernel

end Spin

open Spin

variable [CompleteSpace E] {f : X 3 → E} {x : X 3}

private lemma green_left (l : ℕ) (hf : COn 2 f (shell 3)) (hx : x ∈ shell 3) :
    angProj l (angShift l f) x = 0 ∧ angSolve l (angShift l f) x = f x - angProj l f x := by
  let F (p) := f (act p x)
  have hF : COn 2 F (shell 4) := fun p hp =>
    (hf _ (act_mem hp hx)).chain (x := p) (f := fun q => act q x) (by unfold CAt; fun_prop)
  have e (K : Kernel) :
      K.eval (angShift (2*l) F) = (4 : ℝ) • K.apply (angShift l f) x := by
    rw [Kernel.apply, ← K.eval_smul]
    refine K.eval_congr fun p hp => ?_
    simp only [angShift, F, angLap_act hp (hf _ (act_mem hp hx)), angEig_four,
      smul_add, smul_smul]
  obtain ⟨a, b⟩ := green_spec (2*l) F hF
  rw [e] at a b
  rw [show F one = f x by simp [F]] at b
  exact ⟨(smul_eq_zero.mp a).resolve_left (by norm_num), b⟩

lemma angProj_shift (l : ℕ) (hf : COn 2 f (shell 3)) (hx : x ∈ shell 3) :
    angProj l (angShift l f) x = 0 :=
  (green_left l hf hx).1

lemma angSolve_shift (l : ℕ) (hf : COn 2 f (shell 3)) (hx : x ∈ shell 3) :
    angSolve l (angShift l f) x = f x - angProj l f x :=
  (green_left l hf hx).2

lemma cOn_angProj (l : ℕ) (hf : COn k f (shell 3)) :
    COn k (angProj l f) (shell 3) :=
  (green (2*l)).1.cOn_apply hf

lemma cOn_angSolve (l : ℕ) (hf : COn k f (shell 3)) :
    COn k (angSolve l f) (shell 3) :=
  fun x hx => (CAt.const _).smul ((green (2*l)).2.cOn_apply hf x hx)

lemma shift_angProj (l : ℕ) (hf : COn 2 f (shell 3)) (hx : x ∈ shell 3) :
    angShift l (angProj l f) x = 0 :=
  ((green (2*l)).1.shift_apply l hf hx).trans (angProj_shift l hf hx)

lemma angProj_eigen (l : ℕ) (hf : COn 2 f (shell 3)) : IsAngEig l (angProj l f) := by
  refine ⟨cOn_angProj l hf, fun x hx => ?_⟩
  rw [neg_smul, eq_neg_iff_add_eq_zero]
  exact shift_angProj l hf hx

lemma shift_angSolve (l : ℕ) (hf : COn 2 f (shell 3)) (hx : x ∈ shell 3) :
    angShift l (angSolve l f) x = f x - angProj l f x := by
  rw [← angSolve_shift l hf hx]
  unfold angSolve
  rw [← Kernel.shift_apply _ _ hf hx, angShift, angShift,
    angLap_const_smul _ ((green _).2.cOn_apply hf x hx), smul_add,
    smul_comm (angEig _ _) (4 : ℝ)]

lemma IsAngEig.angProj_eq {l : ℕ} (hf : IsAngEig l f) (hx : x ∈ shell 3) :
    angProj l f x = f x := by
  rw [eq_comm, ← sub_eq_zero, ← angSolve_shift l hf.reg hx]
  have e : Set.EqOn (angShift l f) (fun _ => 0) (shell 3) := by
    intro x hx
    simp only [angShift, hf.lap x hx, neg_smul, neg_add_cancel]
  rw [angSolve, Kernel.apply_congr _ e hx]
  simp [Kernel.apply, Kernel.eval]

omit [CompleteSpace E] in
lemma angProj_congr (l : ℕ) {g : X 3 → E} (h : Set.EqOn f g (shell 3)) :
    Set.EqOn (angProj l f) (angProj l g) (shell 3) :=
  (green (2*l)).1.apply_congr h

omit [CompleteSpace E] in
lemma angSolve_congr (l : ℕ) {g : X 3 → E} (h : Set.EqOn f g (shell 3)) :
    Set.EqOn (angSolve l f) (angSolve l g) (shell 3) := by
  intro x hx
  rw [angSolve, angSolve, Kernel.apply_congr _ h hx]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
