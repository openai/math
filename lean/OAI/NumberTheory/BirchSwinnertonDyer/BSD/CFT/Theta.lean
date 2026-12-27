module
import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Tate's analytic continuation (abstract step)

We work on a commutative group with log-size. Assume a theta-inversion identity
and integration against powers almost as far to the right as we wish. We deduce
the functional equation by splitting into high and low log-size. In the nontrivial
character case the extra integrals drop out by translation. In the trivial character
case we expect positivity and use this to deduce compactness.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter MeasureTheory
open scoped ComplexConjugate ENNReal NNReal

/-- Haar conditions for a family of translations on a space whose measurable
structure need not be Borel. Invariance uses zero pushforward for a
translation that is not a.e. measurable for μ. -/
class TranslationHaar {G : Type} [TopologicalSpace G] [MeasurableSpace G]
    (L : G → G → G) (μ : Measure G) : Prop where
  finite : IsFiniteMeasureOnCompacts μ
  positive : μ.IsOpenPosMeasure
  invariant (g : G) : open scoped Classical in
    (if h : AEMeasurable (L g) μ then Measure.mapₗ (h.mk (L g)) μ else 0) = μ

namespace TranslationHaar
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] {L : G → G → G} {μ : Measure G}

lemma map_eq (h : TranslationHaar L μ) (g : G) : μ.map (L g) = μ := by
  have e := h.invariant g
  by_cases hm : AEMeasurable (L g) μ
  · simpa only [dite_eq_left hm, Measure.mapₗ_mk_apply_of_aemeasurable hm] using e
  · rw [dite_eq_right hm] at e
    rw [← e, Measure.map_zero]

/-- For measurable translations, the usual pushforward equalities suffice. -/
lemma of_measurable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (hm : ∀ g, Measurable (L g)) (hi : ∀ g, μ.map (L g) = μ) : TranslationHaar L μ where
  finite := inferInstance
  positive := inferInstance
  invariant g := by
    have h : AEMeasurable (L g) μ := (hm g).aemeasurable
    rw [dite_eq_left h, Measure.mapₗ_mk_apply_of_aemeasurable h, hi]

end TranslationHaar

variable {C : Type} [CommGroup C] [TopologicalSpace C] [MeasurableSpace C]

structure Theta (μ : Measure C) where
  L : C → ℝ
  A : ℝ
  χ : C →* ℂ
  f : C → ℂ
  δ : ℂ
  b : C
  ε : ℂ
  L_mul : ∀ x y, L (x*y) = L x + L y
  cont : Continuous L
  surj : Function.Surjective L
  centered : L b = -2*A
  order : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1
  trivial : χ = 1 → δ = 1
  positivity : δ ≠ 0 → δ = 1 ∧ ∀ x, ∃ a : ℝ, 0 ≤ a ∧ f x = χ x * (a:ℂ)
  inv : ∀ x, f x + χ x * δ =
    ε * Complex.exp (-((A + L x:ℝ):ℂ)) * conj (f (b/x) + χ (b/x) * δ)
  int : ∀ s : ℂ, 1 < s.re →
    Integrable (fun x => Complex.exp (s * ((A + L x:ℝ):ℂ)) * f x) μ
  nonzero : (∫ x, Complex.exp (2 * ((A + L x:ℝ):ℂ)) * f x ∂μ) ≠ 0

namespace Theta

variable {μ : Measure C} (T : Theta μ)

@[expose] def P (x : C) := T.A + T.L x
@[expose] def term (s : ℂ) (x : C) := Complex.exp (s * T.P x) * T.f x
@[expose] def value (s : ℂ) := ∫ x, T.term s x ∂μ

private lemma norm_χ (x : C) : ‖T.χ x‖ = 1 := by
  obtain ⟨n,hn,h⟩ := T.order
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne' |>.mp
  rw [← norm_pow,h,norm_one,one_pow]

private lemma P_invert (x : C) : T.P (T.b/x) = -T.P x := by
  have := T.L_mul (T.b/x) x
  rw [div_mul_cancel,T.centered] at this
  unfold P; linarith

private lemma positive_extra (h : T.δ ≠ 0) (x : C) :
    ∃ r : ℝ, 1 ≤ r ∧ T.f x + T.χ x * T.δ = T.χ x * (r:ℂ) := by
  obtain ⟨a,ha,he⟩ := (T.positivity h).2 x
  exact ⟨a+1,by linarith,by simp [he,(T.positivity h).1,mul_add]⟩

lemma norm_ε : ‖T.ε‖ = 1 := by
  obtain ⟨x,hx⟩ : ∃ x, T.f x + T.χ x * T.δ ≠ 0 := by
    by_cases h : T.δ = 0
    · by_contra! j
      simp only [h,mul_zero,add_zero] at j
      exact T.nonzero (by simp [j])
    · obtain ⟨r,hr,e⟩ := T.positive_extra h 1
      exact ⟨1, by rw [e,map_one,one_mul]; exact_mod_cast (show (0:ℝ)<r from lt_of_lt_of_le zero_lt_one hr).ne'⟩
  have n (x) : ‖T.f x + T.χ x * T.δ‖ =
      ‖T.ε‖ * Real.exp (-T.P x) * ‖T.f (T.b/x) + T.χ (T.b/x) * T.δ‖ := by
    rw [T.inv,norm_mul,norm_mul,Complex.norm_exp,Complex.neg_re,
      Complex.ofReal_re,RCLike.norm_conj]
    rfl
  have e := n x
  rw [n (T.b/x), T.P_invert, div_div_cancel, neg_neg, Real.exp_neg] at e
  field_simp at e
  nlinarith [norm_nonneg T.ε]

private lemma positive_triv (h : T.χ = 1) (x : C) :
    ∃ r : ℝ, 1 ≤ r ∧ T.f x + T.χ x * T.δ = (r:ℂ) := by
  have d : T.δ ≠ 0 := by rw [T.trivial h]; exact one_ne_zero
  simpa [h] using T.positive_extra d x

lemma ε_triv (h : T.χ = 1) : T.ε = 1 := by
  obtain ⟨x,hx⟩ := T.surj (-T.A)
  obtain ⟨r,hr,e⟩ := T.positive_triv h x
  obtain ⟨q,hq,j⟩ := T.positive_triv h (T.b/x)
  rw [T.inv,j,hx] at e
  simp at e
  have v := congrArg norm e
  rw [norm_mul,T.norm_ε,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg (by linarith)] at v
  subst q
  have nz : (r:ℂ) ≠ 0 := by exact_mod_cast (show (0:ℝ)<r by linarith).ne'
  exact mul_right_cancel₀ nz (e.trans (one_mul _).symm)

private lemma P_cont : Continuous T.P := continuous_const.add T.cont

private lemma norm_term (s : ℂ) (x : C) :
    ‖T.term s x‖ = Real.exp (s.re * T.P x) * ‖T.f x‖ := by simp [term,Complex.norm_exp]

private lemma norm_f_low (h : T.χ = 1) (x : C) (hx : T.P x ≤ -1) : 1 ≤ ‖T.f x‖ := by
  have e := congrArg norm (T.inv x)
  obtain ⟨r,hr,j⟩ := T.positive_triv h (T.b/x)
  rw [j,norm_mul,norm_mul,T.norm_ε,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,
    RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg (by linarith),one_mul] at e
  have l : 2 ≤ Real.exp (-(T.P x)) :=
    (Real.add_one_le_exp _).trans' (by linarith)
  have k : 2 ≤ ‖T.f x‖ + ‖T.χ x * T.δ‖ :=
    ((l.trans (le_mul_of_one_le_right (Real.exp_pos _).le hr)).trans_eq e.symm).trans (norm_add_le ..)
  rw [T.trivial h,mul_one,T.norm_χ] at k
  linarith

private lemma int_term {s : ℂ} (h : 1 < s.re) : Integrable (T.term s) μ := T.int _ h

private lemma low_finite (h : T.χ = 1) : μ (T.P ⁻¹' Set.Icc (-2) (-1)) < ∞ := by
  refine (measure_mono ?_).trans_lt
    ((T.int_term (s:=2) (by norm_num)).norm.measure_ge_lt_top (Real.exp_pos (-4)))
  rintro x ⟨hx,kx⟩
  rw [_root_.Set.mem_ofPred_eq,norm_term]
  refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le (T.norm_f_low h x kx))
  rw [Real.exp_le_exp]; norm_num; linarith

private lemma P_mul (x y) : T.P (x*y) = T.L x + T.P y := by
  rw [P,P,T.L_mul]
  ring

variable [BorelSpace C]

section
variable [IsTopologicalGroup C] [μ.IsHaarMeasure]

omit [BorelSpace C] [IsTopologicalGroup C] [μ.IsHaarMeasure] in
private lemma low_pos [TranslationHaar (· * ·) μ] :
    0 < μ (T.P ⁻¹' Set.Ioo (-2) (-1)) := by
  have := TranslationHaar.positive (L := (· * ·)) (μ := μ)
  obtain ⟨x,h⟩ := T.surj (-T.A-1.5)
  exact (isOpen_Ioo.preimage T.P_cont).measure_pos μ
    ⟨x, show T.P x ∈ Set.Ioo (-2) (-1) by rw [P,h]; constructor <;> linarith⟩

local instance : TranslationHaar (· * ·) μ :=
  TranslationHaar.of_measurable (fun g ↦ measurable_const_mul g) (map_mul_left_eq_self μ)

lemma compact_kernel [T2Space C] [SecondCountableTopology C] [LocallyCompactSpace C]
    (h : T.χ = 1) : IsCompact {x | T.L x = 0} := by
  let s := T.P ⁻¹' Set.Ioo (-2) (-1)
  have m : μ s / 2 < μ s := ENNReal.half_lt_self T.low_pos.ne'
    ((measure_mono (Set.preimage_mono Set.Ioo_subset_Icc_self)).trans_lt (T.low_finite h)).ne
  obtain ⟨K,hs,hk,hμ⟩ := (isOpen_Ioo.preimage T.P_cont).exists_lt_isCompact m
  refine ((hk.prod hk).image (continuous_div')).of_isClosed_subset
    (isClosed_eq T.cont continuous_const) fun x (hx : T.L x = 0) => ?_
  have : ¬ Disjoint ((fun y => x*y) ⁻¹' K) K := by
    intro hd
    have e : ((fun y => x*y) ⁻¹' K) ∪ K ⊆ s := by
      refine Set.union_subset ?_ hs
      intro y hy
      have : T.P (x*y) ∈ Set.Ioo (-2) (-1) := hs hy
      rw [T.P_mul,hx,zero_add] at this
      exact this
    have j := measure_mono (μ:=μ) e
    rw [measure_union hd hk.measurableSet, measure_preimage_mul] at j
    exact (ENNReal.add_lt_add hμ hμ).not_ge (by rwa [ENNReal.add_halves])
  obtain ⟨y,ha,hb⟩ := Set.not_disjoint_iff.mp this
  exact ⟨(x*y,y),⟨ha,hb⟩,mul_div_cancel_right _ _⟩

private lemma map_P (h : T.χ = 1) : ∃ c : ℝ≥0, μ.map T.P = c • volume ∧ 0 < c := by
  have m := T.P_cont.measurable
  have : (μ.map T.P).IsAddLeftInvariant := by
    constructor; intro r
    obtain ⟨x,hx⟩ := T.surj r
    subst r
    rw [Measure.map_map (by fun_prop) m,
      show (T.L x + ·) ∘ T.P = T.P ∘ (x * ·) from funext fun y => (T.P_mul x y).symm,
      ← Measure.map_map m (by fun_prop), measurePreserving_mul_left μ x |>.map_eq]
  have : (μ.map T.P).IsAddHaarMeasure := by
    refine Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _
      (Set.Icc (-2) (-1)) isCompact_Icc (by simp) ?_ ?_ <;>
        rw [Measure.map_apply m measurableSet_Icc]
    · exact (T.low_pos.trans_le (measure_mono (Set.preimage_mono Set.Ioo_subset_Icc_self))).ne'
    · exact (T.low_finite h).ne
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul_of_regular ..,
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ..⟩
end

private def cut (r : ℝ) : ℂ := if r < 0 then 0 else if 0 < r then 1 else 1/2

private lemma cut_meas : Measurable cut :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma cut_neg (r : ℝ) : conj (cut (-r)) = 1 - cut r := by
  unfold cut
  split_ifs <;> first | linarith | norm_num [map_ofNat]

private def high (s : ℂ) (x : C) := T.term s x * cut (T.P x)

def upper (s : ℂ) := ∫ x, T.high s x ∂μ
omit [BorelSpace C] in

private lemma high_bound (s : ℂ) (r : ℝ) (hr : s.re + 1 ≤ r) (x : C) :
    ‖T.high s x‖ ≤ ‖T.term r x‖ ∧
    ‖(T.P x : ℂ) * T.high s x‖ ≤ ‖T.term r x‖ := by
  by_cases h : T.P x < 0
  · simp [high,cut,h]
  replace h := not_lt.mp h
  have lead : Real.exp (T.P x) * ‖T.high s x‖ ≤ ‖T.term r x‖ := by
    calc _ ≤ Real.exp (T.P x) * ‖T.term s x‖ := by
          gcongr
          rw [high,norm_mul]
          refine mul_le_of_le_one_right (norm_nonneg _) ?_
          unfold cut; split_ifs <;> norm_num
         _ ≤ _ := by
          rw [norm_term,norm_term,Complex.ofReal_re,← mul_assoc,← Real.exp_add]
          gcongr
          nlinarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h]
  exact ⟨(le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp h)).trans lead,
    (mul_le_mul_of_nonneg_right (show T.P x ≤ Real.exp (T.P x) by linarith [Real.add_one_le_exp (T.P x)]) (norm_nonneg _)).trans lead⟩

private lemma int_high (s : ℂ) : Integrable (T.high s) μ := by
  let r := max (s.re+1) 2
  have i := T.int_term (s:=r) (by rw [Complex.ofReal_re]; exact lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  refine i.mono ?_ (.of_forall fun x => (T.high_bound _ _ (le_max_left _ _) x).1)
  have eq : T.high s = fun x =>
      Complex.exp ((s-r)*T.P x) * T.term r x * cut (T.P x) := by
    ext x
    rw [high,term,term, ← mul_assoc _ _ (T.f x), ← Complex.exp_add,
      sub_mul,sub_add_cancel]
  rw [eq]
  exact (((continuous_const.mul (Complex.continuous_ofReal.comp T.P_cont)).cexp).aestronglyMeasurable.mul
    i.aestronglyMeasurable).mul (cut_meas.comp T.P_cont.measurable).aestronglyMeasurable

lemma diff_upper : Differentiable ℂ T.upper := by
  intro s
  obtain ⟨r,hr⟩ := exists_gt (max (s.re+1) 1)
  have b := T.int_term (s:=r) (by rw [Complex.ofReal_re]; exact lt_of_le_of_lt (le_max_right _ _) hr)
  have n : {z : ℂ | z.re+1 < r} ∈ 𝓝 s := (Complex.continuous_re.add continuous_const).continuousAt
    (gt_mem_nhds (lt_of_le_of_lt (le_max_left _ _) hr))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := T.high)
    (F' := fun z x => T.P x * T.high z x) n
    (.of_forall fun z => (T.int_high z).aestronglyMeasurable)
    (T.int_high s)
    ((Complex.continuous_ofReal.comp T.P_cont).aestronglyMeasurable.mul (T.int_high s).aestronglyMeasurable)
    (.of_forall fun x z hz => (T.high_bound z r (le_of_lt hz) x).2) b.norm
    (.of_forall fun x z _ => ?_)).2.differentiableAt
  unfold high term
  convert! ((((hasDerivAt_id' z).mul_const _).cexp.mul_const _).mul_const _) using 1
  ring

omit [BorelSpace C] in
lemma bound_upper (a : ℝ) : ∃ K, ∀ s : ℂ, s.re ≤ a → ‖T.upper s‖ ≤ K := by
  obtain ⟨r,hr⟩ := exists_gt (max (a+1) 1)
  have b := T.int_term (s:=r) (by rw [Complex.ofReal_re]; exact lt_of_le_of_lt (le_max_right _ _) hr)
  refine ⟨_, fun s hs => norm_integral_le_of_norm_le b.norm (.of_forall fun x =>
    (T.high_bound s r ?_ x).1)⟩
  linarith [le_max_left (a+1) 1]

/-- Entire part. -/
@[expose] def entire (s : ℂ) :=
  T.upper s + T.ε * conj (T.upper (1-conj s))

lemma diff_entire : Differentiable ℂ T.entire := by
  let g := fun s => T.upper (1-s)
  have h : Differentiable ℂ g :=
    T.diff_upper.comp ((differentiable_const _).sub differentiable_id)
  intro s
  have j := (h (conj s)).conj_conj
  rw [starRingEnd_self_apply] at j
  exact (T.diff_upper s).add (j.const_mul _)

omit [BorelSpace C] in
lemma bound_entire : ∃ K, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖T.entire s‖ ≤ K := by
  obtain ⟨K,b⟩ := T.bound_upper 2
  refine ⟨K+K, fun s h k => (norm_add_le ..).trans (add_le_add (b s k) ?_)⟩
  rw [norm_mul,T.norm_ε,one_mul,RCLike.norm_conj]
  exact b _ (by simp; linarith)

omit [BorelSpace C] in
lemma entire_fe (s : ℂ) : T.ε * conj (T.entire (1-conj s)) = T.entire s := by
  unfold entire
  simp only [map_sub,map_one,map_add,map_mul,starRingEnd_self_apply,sub_sub_cancel]
  rw [mul_add, ← mul_assoc _ (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,T.norm_ε]
  simp; ring

private def low (s : ℂ) (r : ℝ) := Complex.exp (s*r) * (1-cut r)
private def residual (s : ℂ) (r : ℝ) :=
  T.ε * conj (T.χ T.b * T.δ) * low (s-1) r - T.δ * low s r

omit [BorelSpace C] in
private lemma split (s : ℂ) (x : C) :
    T.χ x * T.residual s (T.P x) =
      T.term s x - T.high s x - T.ε * conj (T.high (1-conj s) (T.b/x)) := by
  have e : conj (T.χ (T.b/x)) = conj (T.χ T.b) * T.χ x := by
    have a : T.b / x * x = T.b := div_mul_cancel ..
    calc
      _ = conj (T.χ (T.b/x)) * (conj (T.χ x) * T.χ x) := by
        rw [mul_comm _ (T.χ x), Complex.mul_conj, Complex.normSq_eq_norm_sq,T.norm_χ]
        simp
      _ = _ := by rw [← mul_assoc, ← map_mul, ← map_mul, a]
  unfold residual low high term
  rw [T.P_invert, Complex.ofReal_neg, map_mul (starRingEnd ℂ) _ (cut _),
    cut_neg,map_mul (starRingEnd ℂ) _ (T.f _), ← Complex.exp_conj,map_mul,map_mul,map_sub,
    map_one,starRingEnd_self_apply,map_neg,Complex.conj_ofReal]
  have p : T.f x =
      T.ε * Complex.exp (-(T.P x:ℂ)) * (conj (T.f (T.b/x)) + conj (T.χ T.b) * T.χ x * conj T.δ)
        - T.χ x * T.δ := by
    rw [eq_sub_iff_add_eq,T.inv,map_add,map_mul,e]
    rfl
  rw [p, show (1-s)* -(T.P x:ℂ) = (s-1)*T.P x by ring,
    sub_mul,one_mul,sub_eq_add_neg (s * _),Complex.exp_add]
  ring

section
variable [IsTopologicalGroup C] [LocallyCompactSpace C] [SecondCountableTopology C]
  [T2Space C] [μ.IsHaarMeasure]

private lemma remainder (s : ℂ) (h : 1 < s.re) :
    (∫ x, T.χ x * T.residual s (T.P x) ∂μ) = T.value s - T.entire s := by
  simp_rw [T.split]
  have i : Integrable (fun x => conj (T.high (1-conj s) (T.b/x))) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp ((T.int_high _).comp_div_left _)
  rw [integral_sub ((T.int_term h).sub' (T.int_high _)) (i.const_mul _),
    integral_sub (T.int_term h) (T.int_high _),
    integral_const_mul, integral_conj, integral_div_left_eq_self]
  unfold value entire upper
  ring

end

omit [BorelSpace C] in
private lemma separator (h : T.χ ≠ 1) : ∃ x, T.L x = 0 ∧ T.χ x ≠ 1 := by
  obtain ⟨n,hn,e⟩ := T.order
  have p (x : C) (m : ℕ) : T.L (x ^ m) = m * T.L x := by
    induction m with
    | zero =>
      have := T.L_mul 1 1
      rw [mul_one] at this
      rw [pow_zero,Nat.cast_zero,zero_mul]
      linarith
    | succ m ih => rw [pow_succ,T.L_mul,ih,Nat.cast_succ]; ring
  by_contra! a
  apply h
  ext x
  change T.χ x = 1
  obtain ⟨y,l⟩ := T.surj (-T.L x/n)
  have : T.χ (x*y^n) = 1 := a _ (by
    rw [T.L_mul,p,l,mul_div_cancel₀ _ (by positivity), add_neg_cancel])
  rwa [map_mul,map_pow,e,mul_one] at this

private lemma int_low (s : ℂ) (h : 0 < s.re) :
    Integrable (low s) volume ∧ ∫ x, low s x = s⁻¹ := by
  have e : (Set.Iic (0:ℝ)).indicator (fun x => Complex.exp (s*x)) =ᵐ[volume] low s := by
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
    unfold low cut
    rcases lt_or_gt_of_ne hx with h | h
    · simp [Set.indicator,h,h.le]
    · simp [Set.indicator,h,h.not_ge,not_lt.mpr h.le]
  refine ⟨((integrable_indicator_iff measurableSet_Iic).mpr
    (integrableOn_exp_mul_complex_Iic h 0)).congr e, ?_⟩
  rw [← integral_congr_ae e,integral_indicator measurableSet_Iic,integral_exp_mul_complex_Iic h]
  simp

variable [IsTopologicalGroup C] [LocallyCompactSpace C] [SecondCountableTopology C]
  [T2Space C] [μ.IsHaarMeasure]

lemma value_nontrivial (h : T.χ ≠ 1) (s : ℂ) (hs : 1 < s.re) : T.value s = T.entire s := by
  obtain ⟨x,l,c⟩ := T.separator h
  rw [← sub_eq_zero, ← remainder T s hs]
  let f (y : C) := T.χ y * T.residual s (T.P y)
  have e : (∫ y, f y ∂μ) = T.χ x * (∫ y, f y ∂μ) := by
    rw [← integral_const_mul]
    refine (integral_mul_left_eq_self f x).symm.trans ?_
    simp [f,T.P_mul,l,mul_assoc]
  nth_rw 1 [← one_mul (∫ y, f y ∂μ)] at e
  exact by_contra fun he => c (mul_right_cancel₀ he e.symm)

lemma value_trivial (h : T.χ = 1) : ∃ c : ℝ, 0 < c ∧
    ∀ s : ℂ, 1 < s.re → T.value s = T.entire s + c / (s * (s-1)) := by
  obtain ⟨c,map,p⟩ := T.map_P h
  refine ⟨c,p,fun s hs => ?_⟩
  rw [add_comm, ← sub_eq_iff_eq_add, ← remainder T s hs]
  have m (z) : Measurable (low z) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.mul
      (measurable_const.sub cut_meas)
  have a : 0 < (s-1).re := by simpa
  have b : 0 < s.re := by linarith
  simp only [residual,T.trivial h,T.ε_triv h,h,MonoidHom.one_apply,one_mul,map_one]
  rw [← integral_map (f:=fun r => low (s-1) r - low s r) T.P_cont.measurable.aemeasurable
        ((m _).sub (m _)).aestronglyMeasurable,
    map, integral_smul_nnreal_measure, integral_sub (int_low _ a).1 (int_low _ b).1,
    (int_low _ a).2, (int_low _ b).2]
  rw [NNReal.smul_def, Complex.real_smul]
  have : s - 1 ≠ 0 := fun e => by simp [e] at a
  have : s ≠ 0 := fun e => by simp [e] at b
  field_simp
  ring

end Theta
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
