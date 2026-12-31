module

public import OAI.NumberTheory.Langlands.LatticeModifications.Backend
public import OAI.NumberTheory.Langlands.GaussianDefs
import OAI.NumberTheory.Langlands.GaussianPair
import OAI.MeasureTheory.Langlands.PiDensity
import OAI.Probability.Langlands.Residual

/-!
# Gaussian backend estimate

First estimate the detector success probability under the tilted law,
a product of shifted unit Gaussians; use the oscillation detection bound for
each oscillating group. To untilt under the additional high score condition,
we argue by complementary event: by the residual Gaussian upper bound, we
can upper bound the mass of high score with detection failure by a known
factor times the tilted failure probability. The total high score mass is
very close to that factor (independently of the detection probability), so
the resulting detection lower bound has arbitrarily small relative error,
when the non-residual variance fraction is sufficiently small.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Backend

open MeasureTheory.Langlands Probability.Langlands

open _root_.MeasureTheory ProbabilityTheory Filter Real Set
open scoped NNReal ENNReal Topology

abbrev isotropic {J : Type*} [Fintype J] (c : J → ℝ) :=
  Measure.pi fun j => gaussianReal (c j) 1

section Detection

variable {I : Type*} [Fintype I] {g : ℕ} {n : I → ℕ}

def stitch (x : (Fin g → ℝ) × (∀ i, Fin (n i) → ℝ)) : Index g n → ℝ :=
  Sum.elim x.1 fun j => x.2 j.1 j.2

lemma stitch_mp (c : Index g n → ℝ) :
    MeasurePreserving stitch
      ((isotropic (fun j => c (.inl j))).prod
        (Measure.pi fun i => isotropic (fun l => c (.inr ⟨i,l⟩))))
      (isotropic c) := by
  have h : Measurable (stitch (g := g) (n := n)) := by
    refine Measurable.of_eval ?_
    rintro (j | j)
    · exact (measurable_pi_apply j).comp measurable_fst
    · change Measurable (fun x : (Fin g → ℝ) × (∀ i, Fin (n i) → ℝ) => x.2 j.1 j.2)
      fun_prop
  refine ⟨h, (Measure.pi_eq fun s hs => ?_).symm⟩
  have eq : stitch ⁻¹' (univ.pi s) =
      univ.pi (fun j => s (.inl j)) ×ˢ univ.pi (fun i => univ.pi (fun l => s (.inr ⟨i,l⟩))) := by
    ext
    simp [Sum.forall, Sigma.forall, stitch]
  rw [Measure.map_apply h (.univ_pi hs), eq, Measure.prod_prod]
  simp [isotropic, Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sigma]

lemma smooth {μ r z c : ℝ} (hμ : 0 < μ) (hr : r ≤ exp (-((2*μ)^2)/2)) (hc : |c-z| ≤ μ) :
    r * (μ / √(2*π)) ≤ (gaussianReal c 1).real {x | |x-z| < μ/2} := by
  let d := (√(2*π))⁻¹ * r
  have eq : {x : ℝ | |x-z| < μ/2} = Ioo (z-μ/2) (z+μ/2) := by
    ext; rw [mem_ofPred, abs_lt, mem_Ioo]; constructor <;> intro <;> constructor <;> linarith
  rw [eq, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero]
  refine le_trans (b := ∫ _x in Ioo (z-μ/2) (z+μ/2), d) ?_
    ((setIntegral_mono_on (integrable_const d) (integrable_gaussianPDFReal _ _).integrableOn
      measurableSet_Ioo ?_).trans (ENNReal.toReal_ofReal
        (integral_nonneg (gaussianPDFReal_nonneg _ _))).ge)
  · rw [setIntegral_const, volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    apply le_of_eq
    unfold d; ring
  intro x hx
  have hsq : (x-c)^2 ≤ (2*μ)^2 :=
    sq_le_sq' (by linarith [hx.1, le_abs_self (c-z)]) (by linarith [hx.2, neg_le_abs (c-z)])
  simp only [d, gaussianPDFReal_def, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (hr.trans (exp_le_exp.mpr (by linarith))) (by positivity)

lemma sign_mp {l : ℕ} {sg : Fin l → ℝ} (hs : ∀ j, |sg j| = 1) (b c : Fin l → ℝ) :
    MeasurePreserving (fun x j => sg j * (x j - b j))
      (isotropic c) (isotropic fun j => sg j * (c j - b j)) := by
  refine measurePreserving_pi _ _ (f := fun j x => sg j * (x - b j)) (fun j => ⟨by fun_prop, ?_⟩)
  rw [show (fun x => sg j * (x - b j)) = (fun x => sg j * x) ∘ (fun x => x - b j) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
    gaussianReal_map_const_mul, mul_one]
  congr 1
  ext
  change (sg j)^2 = 1
  rw [← sq_abs, hs, one_pow]

lemma detect (I : Type*) [Fintype I] (g : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∃ a > 0, ∀ e ≤ a, ∀ (n : I → ℕ) sg b z k (c : Index g n → ℝ),
      Fit μ sg b z k c e →
      (1-ε) * alpha I g μ ≤ (isotropic c).real (success μ sg b z k) := by
  have choose_r : ∀ᶠ r in 𝓝[<] (1 : ℝ), 1-ε < r^g * (r^3)^Fintype.card I := by
    have h : Continuous (fun r : ℝ => r^g * (r^3)^Fintype.card I) := by fun_prop
    exact h.continuousWithinAt.eventually (lt_mem_nhds (by simpa))
  obtain ⟨r, hrpow, hr, hr1⟩ := (choose_r.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have small : ∀ᶠ μ in 𝓝[>] (0 : ℝ), r < exp (-((2*μ)^2)/2) := by
    have h : Continuous (fun μ : ℝ => exp (-((2*μ)^2)/2)) := by fun_prop
    exact h.continuousWithinAt.eventually (lt_mem_nhds (by simpa))
  have t : Tendsto (fun μ => r * μ) (𝓝[>] (0:ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul r,
      mem_of_superset self_mem_nhdsWithin fun _ hm => mul_pos hr hm⟩
  filter_upwards [self_mem_nhdsWithin, small,
    t.eventually (MaxLike.detect (1-r) (sub_pos.mpr hr1))] with μ (hμ : 0 < μ) hsmall osc
  refine ⟨(1-r)*μ, mul_pos (by linarith) hμ, fun e he n sg b z k c fit => ?_⟩

  -- Factor detection success across all groups.
  let f (i) (x : Fin (n i) → ℝ) (l) := sg i l * (x l - b i l)
  let s i := (f i) ⁻¹' MaxLike.wins (k i)
  let t j := {x : ℝ | |x - z j| < μ/2}
  have eq : stitch ⁻¹' success μ sg b z k = univ.pi t ×ˢ univ.pi s := by
    ext; simp only [mem_preimage, success, mem_ofPred, mem_prod, mem_univ_pi]; rfl
  rw [← (stitch_mp c).measureReal_preimage (measurableSet_success ..).nullMeasurableSet, eq,
    measureReal_prod_prod]
  unfold isotropic
  simp only [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  calc
    _ ≤ (r^g * (r^3)^Fintype.card I) * alpha I g μ :=
      mul_le_mul_of_nonneg_right hrpow.le (by unfold alpha; positivity)
    _ = (∏ _j : Fin g, r * (μ / √(2*π))) * ∏ _i : I, r^3 * (2*μ^2) := by
      simp only [alpha, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      ring
    _ ≤ _ := by
      gcongr with j _ i _
      · exact smooth hμ hsmall.le ((fit.smooth j).trans (by nlinarith))
      · change _ ≤ (isotropic _).real (f i ⁻¹' MaxLike.wins (k i))
        unfold f
        rw [(sign_mp (fit.sign i) _ _).measureReal_preimage MaxLike.measurableSet_wins.nullMeasurableSet]
        refine le_trans ?_ (osc (n i) (k i) (Nat.le_of_lt_succ (k i).isLt) _ (fun l => ?_))
        · apply le_of_eq; ring
        · have h := fit.osc i l
          split_ifs at * <;> linarith

end Detection

lemma tail_nonneg (s : ℝ) {Q : ℝ} (h : 0 < Q) : 0 ≤ tail s Q := by unfold tail; positivity

def bell (Q : ℝ) := gaussianReal 0 (NNReal.mk (Q^2) (sq_nonneg Q))

lemma tail_lower (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Q : ℝ in atTop, (1-δ) * tail s Q ≤ (bell Q).real (Ici (Q^2+s)) := by
  let f (Q x : ℝ) := exp (-x - ((x+s)^2/2)/(Q^2))
  have t : Tendsto (fun Q => ∫ x in Ioi 0, f Q x) atTop (𝓝 1) := by
    rw [show (1:ℝ) = ∫ x in Ioi 0, exp (-x) by rw [integral_exp_neg_Ioi, neg_zero, exp_zero]]
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun Q => by unfold f; fun_prop)
      (.of_forall fun Q => .of_forall fun x => ?_) (integrableOn_exp_neg_Ioi _)
      (.of_forall fun x => ?_)
    · rw [norm_of_nonneg (exp_nonneg _)]
      exact exp_le_exp.mpr (sub_le_self _ (by positivity))
    · simpa using (tendsto_const_nhds (x := -x) |>.sub
        (tendsto_const_nhds (x := (x+s)^2/2) |>.div_atTop (tendsto_pow_atTop two_ne_zero))).rexp
  filter_upwards [t.eventually (lt_mem_nhds (show 1-δ < 1 by linarith)), eventually_gt_atTop 0]
    with Q h hQ
  refine (mul_le_mul_of_nonneg_right h.le (tail_nonneg s hQ)).trans (le_of_eq ?_)
  have eq : Ici (Q^2+s) = (fun x => x - (Q^2+s)) ⁻¹' Ici 0 := by ext; simp
  rw [eq, measureReal_def, ← Measure.map_apply (by fun_prop) measurableSet_Ici, bell,
    gaussianReal_map_sub_const, gaussianReal_apply_eq_integral _ (by rw [← NNReal.coe_ne_zero]; simp [hQ.ne']),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
    integral_Ici_eq_integral_Ioi, ← integral_mul_const]
  congr 1
  funext x
  rw [tail, ← mul_div_assoc, ← exp_add, gaussianPDFReal_def]
  unfold f
  rw [← exp_add, NNReal.coe_mk, sqrt_mul (by positivity) (Q^2), sqrt_sq hQ.le,
    div_eq_inv_mul, mul_comm Q (√_)]
  congr 2
  field_simp
  ring

section Tilt

variable {J : Type*} [Fintype J] {v c : J → ℝ} {L : J → Measure (ℝ × ℝ)}
    (pairs : ∀ j, GaussianPair (L j) (v j) 1 (c j))
    {R : ℝ≥0} {Q : ℝ} (sum : (R:ℝ) + ∑ j, v j = Q^2)

def score (x : J → ℝ × ℝ) : ℝ := ∑ j, (x j).1
def grade (x : J → ℝ × ℝ) (j : J) : ℝ := (x j).2

@[fun_prop]
lemma score_meas : Measurable (score (J := J)) := by unfold score; fun_prop
omit [Fintype J] in
@[fun_prop]
lemma grade_meas : Measurable (grade (J := J)) := by unfold grade; fun_prop

include pairs

omit [Fintype J] in
lemma mgf (t : ℝ) (j : J) :
    ∫ x, exp (t * x.1) ∂L j = exp (t^2 * v j / 2) := by simpa using (pairs j).mgf t 0

include sum in
lemma total :
    MeasurePreserving (fun x => x.1 + score x.2) ((gaussianReal 0 R).prod (Measure.pi L)) (bell Q) := by
  have hp (j) := (pairs j).prob
  refine ⟨by fun_prop, Gaussian.map_eq_of_mgf (by fun_prop) (fun t => ?_)⟩
  unfold ProbabilityTheory.mgf score
  simp only [mul_add, exp_add, Finset.mul_sum, exp_sum, NNReal.coe_mk]
  have h : ∫ x, exp (t*x) ∂gaussianReal 0 R = _ := congrFun mgf_id_gaussianReal t
  rw [integral_prod_mul (fun x => exp (t*x)) (fun x : J → ℝ × ℝ => ∏ j, exp (t * (x j).1)), h,
    integral_fintype_prod_eq_prod (fun (_ : J) (x : ℝ × ℝ) => exp (t * x.1))]
  simp only [mgf pairs, ← exp_sum, ← Finset.sum_div, ← Finset.mul_sum, ← exp_add, ← sum]
  congr 1
  ring

lemma tilt :
    ∃ ν, IsProbabilityMeasure ν ∧
      (Measure.pi L).withDensity (fun x => ENNReal.ofReal (exp (score x - (∑ j, v j)/2))) = ν ∧
      MeasurePreserving grade ν (isotropic c) := by
  let T j := (L j).tilted Prod.fst
  have h (j) : IsGaussian (T j) := by simpa [T] using (pairs j).isGaussian_tilted 1 0
  have hp (j) := (pairs j).prob
  refine ⟨Measure.pi T, inferInstance, ?_, measurePreserving_pi _ _ (f := fun _ => Prod.snd)
    (fun j => ⟨measurable_snd, by simpa [T] using (pairs j).tilted_map_snd 1 0⟩)⟩
  let f j (x : ℝ × ℝ) := ENNReal.ofReal (exp (x.1 - v j/2))
  have eq (x : J → ℝ × ℝ) :
      ENNReal.ofReal (exp (score x - (∑ j, v j)/2)) = ∏ j, f j (x j) := by
    rw [score, Finset.sum_div, ← Finset.sum_sub_distrib, exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => exp_nonneg _)]
  simp_rw [eq]
  refine PiDensity.withDensity_prod _ (fun j => by unfold f; fun_prop) (fun j => ?_)
  have m : ∫ x, exp x.1 ∂L j = exp (v j/2) := by simpa using mgf pairs 1 j
  simp only [T, Measure.tilted, m, ← exp_sub]
  rfl

include sum

lemma upper (hR : 0 < R) (hQ : 0 < Q) (s : ℝ) {A : Set (J → ℝ)} (hA : MeasurableSet A) :
    ((gaussianReal 0 R).prod (Measure.pi L)).real
      {x | Q^2+s ≤ x.1 + score x.2 ∧ grade x.2 ∈ A} ≤
    tail s Q * (Q / √R) * (isotropic c).real A := by
  have hp (j) := (pairs j).prob
  obtain ⟨ν, hν, dens, mp⟩ := tilt pairs
  have swap : MeasurePreserving Prod.swap ((Measure.pi L).prod (gaussianReal 0 R))
      ((gaussianReal 0 R).prod (Measure.pi L)) := ⟨measurable_swap, Measure.prod_swap⟩
  rw [← swap.measureReal_preimage _, ← mp.measureReal_preimage hA.nullMeasurableSet]
  swap
  · exact ((measurableSet_le measurable_const
      (measurable_fst.add (score_meas.comp measurable_snd))).inter
      (hA.preimage (grade_meas.comp measurable_snd))).nullMeasurableSet
  have eq : tail s Q * (Q / √R) =
      exp (R/2+(∑ j, v j)/2-(Q^2+s)) / √(2*π*R) := by
    rw [tail, ← exp_add, ← add_div, sum, show Q^2/2-(Q^2+s) = -s + -(Q^2)/2 by ring,
      sqrt_mul (by positivity) (R:ℝ)]
    field_simp
  rw [eq]
  simpa only [preimage, mem_ofPred, Prod.fst_swap, Prod.snd_swap, add_comm (score _)] using gaussianReal_residual_event hR score_meas dens
    (grade_meas hA) (Q^2+s)

lemma lower (hQ : 0 < Q) (s : ℝ) {A : Set (J → ℝ)} (hA : MeasurableSet A)
    {δ : ℝ} (hδ : 0 < δ) (hr : Q / (1+δ) ≤ √R)
    (hl : (1-δ) * tail s Q ≤ (bell Q).real (Ici (Q^2+s))) :
    ((isotropic c).real A - 2*δ) * tail s Q ≤
      ((gaussianReal 0 R).prod (Measure.pi L)).real
        {x | Q^2+s ≤ x.1 + score x.2 ∧ grade x.2 ∈ A} := by
  have hrpos := lt_of_lt_of_le (by positivity) hr
  have hR : 0 < R := NNReal.coe_pos.mp (sqrt_pos.mp hrpos)
  have hratio : Q / √R ≤ 1+δ := by
    rw [div_le_iff₀ (by positivity)] at hr
    rwa [div_le_iff₀ hrpos, mul_comm]
  let P := (gaussianReal 0 R).prod (Measure.pi L)
  let event (B : Set (J → ℝ)) :=
    {x : ℝ × (J → ℝ × ℝ) | Q^2+s ≤ x.1 + score x.2 ∧ grade x.2 ∈ B}
  have ht := tail_nonneg s hQ
  have ineq : (1-δ) * tail s Q ≤ P.real (event A) +
      tail s Q * (1+δ) * (isotropic c).real Aᶜ := by
    refine hl.trans (le_trans (b := P.real (event A ∪ event Aᶜ)) (le_of_eq ?_)
      ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_)))
    · rw [← (total pairs sum).measureReal_preimage measurableSet_Ici.nullMeasurableSet]
      refine congrArg P.real ?_
      ext; simp [event, ← and_or_left, em]
    · exact (upper pairs sum hR hQ s hA.compl).trans (by gcongr)
  rw [probReal_compl_eq_one_sub hA] at ineq
  change _ ≤ P.real (event A)
  linarith [show 0 ≤ tail s Q * δ * (isotropic c).real A by positivity]

end Tilt

public theorem estimate : Estimate GaussianPair := by
  intro I inst g ε hε
  filter_upwards [self_mem_nhdsWithin, detect I g (ε/2) (by positivity)]
    with μ (hμ : 0 < μ) ⟨a, ha, win⟩
  let δ := ε/4 * alpha I g μ
  have hδ : 0 < δ := by unfold δ alpha; positivity
  obtain ⟨e, he0, heμ, hea, heδ⟩ :
      ∃ e, 0 < e ∧ e < μ ∧ e ≤ a ∧ e ≤ 1-1/(1+δ)^2 := by
    have h : (0:ℝ) < 1-1/(1+δ)^2 := by
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    obtain ⟨_, he, he'⟩ := exists_between (lt_min hμ (lt_min ha h))
    rcases lt_min_iff.mp he' with ⟨h₁, h₂⟩
    exact ⟨_, he, h₁, le_min_iff.mp h₂.le⟩
  refine ⟨e, he0, heμ, fun s => ?_⟩
  filter_upwards [eventually_gt_atTop 0, tail_lower s hδ] with Q hQ hl
  intro n sg b z k R v c L pairs sum small fit
  have hr : Q / (1+δ) ≤ √R := by
    rw [le_sqrt (by positivity) (by positivity), div_pow, ← one_div_mul_eq_div]
    linarith [mul_le_mul_of_nonneg_right heδ (sq_nonneg Q)]
  have hp (j) := (pairs j).prob
  rw [prodOrZero_eq_prod]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (tail_nonneg s hQ))
    (lower pairs sum hQ s (measurableSet_success ..) hδ hr hl)
  unfold δ
  linarith [win e hea n sg b z k c fit]

end OAI.NumberTheory.Langlands.LatticeModifications.Backend
