module

public import OAI.NumberTheory.EllipticRank.Star.Screen.Tangent
import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Screen

open OAI.NumberTheory.RankCircuits ProbabilityTheory MeasureTheory Filter Topology
open scoped RealInnerProductSpace Classical

namespace Cube

local notation "γ" => gaussianReal 0 1

private lemma decay {r : ℝ} (hr : 0 < r) :
    r * ∫ x : ℝ, Real.exp (-(r*|x|)) ∂γ ≤ ∫ x : ℝ, Real.exp (-|x|) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  let f (x : ℝ) := gaussianPDFReal 0 1 x • Real.exp (-(r*|x|))
  have h := Measure.integral_comp_smul volume f r⁻¹
  simp only [Module.finrank_self, pow_one, inv_inv, abs_of_pos hr, smul_eq_mul] at h
  rw [← h]
  apply integral_mono_of_nonneg
  · exact .of_forall fun x => show 0 ≤ f _ by dsimp [f, gaussianPDFReal]; positivity
  · rw [← integrableOn_univ, ← (show Set.Iic (0:ℝ) ∪ Set.Ioi 0 = _ from Set.Iic_union_Ioi)]
    apply IntegrableOn.union
    · exact (integrableOn_exp_Iic 0).congr_fun (fun x hx => by simp [abs_of_nonpos (show x ≤ 0 from hx)])
        measurableSet_Iic
    · exact (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx => by simp [abs_of_pos (show 0 < x from hx)])
        measurableSet_Ioi
  · refine .of_forall fun x => ?_
    show f (r⁻¹*x) ≤ Real.exp (-|x|)
    dsimp [f]
    rw [abs_mul, abs_inv, abs_of_pos hr, mul_inv_cancel_left₀ hr.ne']
    apply mul_le_of_le_one_left (Real.exp_pos _).le
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    apply OAI.OrderedMultiplication.mul_le_one_of_nonneg_right
    · apply inv_le_one_of_one_le₀
      apply Real.one_le_sqrt.mpr
      linarith [Real.two_le_pi]
    · positivity
    · apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

attribute [local instance] loftDec

variable (ι : Type) [Fintype ι]

def corners (r : ℝ) : Finset (Box ι) := Finset.univ.image fun s : ι → Bool =>
  .toLp 2 (fun i => if s i then r else -r)
lemma corners_ne (r : ℝ) : (corners ι r).Nonempty :=
  Finset.univ_nonempty.image _

def gain (r a : ℝ) := gwidth (tent (corners ι r) a) - gwidth (floor (corners ι r))

variable {ι}

private lemma cost_le {r : ℝ} (hr : 0 ≤ r)
    (g : Loft ι) (M : ℝ) :
    (∀ x ∈ floor (corners ι r), ⟪x,g⟫ ≤ M) ↔ r * ∑ i : ι, |g (some i)| ≤ M := by
  simp only [floor, corners, Finset.forall_mem_image, Finset.mem_univ, forall_true_left,
    PiLp.inner_apply, Fintype.sum_option, height_pair, zero_mul, zero_add,
    pair_some, Real.inner_apply, Finset.mul_sum]
  constructor
  · intro h
    refine le_trans (le_of_eq ?_) (@h (fun i => decide (0 ≤ g (some i))))
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : 0 ≤ g (some i)
    · simp [e, abs_of_nonneg e]
    · simp [e, abs_of_neg (not_le.mp e)]
  · intro h s
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
    split
    · exact mul_le_mul_of_nonneg_left (le_abs_self _) hr
    · rw [neg_mul, ←mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) hr

private abbrev law (ι : Type) [Fintype ι] := Measure.pi (fun _ : Option ι => γ)

private lemma int_coord (i : Option ι) :
    Integrable (fun g => g i) (law ι) := by
  have h : Integrable id γ := (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  exact (measurePreserving_eval (fun _ => γ) i).integrable_comp_of_integrable h

private lemma int_sum :
    Integrable (fun g => ∑ i : ι, |g (some i)|) (law ι) :=
  integrable_finsetSum _ (fun i _ => (int_coord (some i)).abs)

private def bump (r a : ℝ) (g : Option ι → ℝ) :=
  max (a * g none - r * ∑ i : ι, |g (some i)|) 0

private lemma int_bump (r a : ℝ) : Integrable (bump r a) (law ι) :=
  (((int_coord none).const_mul _).sub (int_sum.const_mul _)).sup (integrable_const _)

local notation "τ" => Real.sqrt (2 * Real.pi)

private lemma width {s : Finset (Loft ι)} (hs : s.Nonempty)
    (f : Loft ι → ℝ) (cf : Continuous f)
    (hf : ∀ g M, (∀ x ∈ s, ⟪x,g⟫ ≤ M) ↔ f g ≤ M) :
    gwidth s = τ * ∫ g, f (.toLp 2 g) ∂law ι := by
  have e : (fun g => ⨆ x : s, ⟪(x.val),g⟫) = f := by
    funext g
    apply eq_of_forall_ge_iff
    intro M
    have := hs.to_subtype
    simpa only [ciSup_le_iff (Set.finite_range _).bddAbove, Subtype.forall] using hf g M
  rw [gwidth, e, ←map_pi_eq_stdGaussian,
    integral_map (by fun_prop) cf.aestronglyMeasurable]

private lemma formula {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    gain ι r a = τ * ∫ g, bump r a g ∂law ι := by
  let f (g : Loft ι) := r * ∑ i : ι, |g (some i)|
  have cf : Continuous f := by fun_prop
  have w : (floor (corners ι r)).Nonempty := (corners_ne ..).image _
  have top (g : Loft ι) (M : ℝ) :
      (∀ x ∈ tent (corners ι r) a, ⟪x,g⟫ ≤ M) ↔ max (a*g none) (f g) ≤ M := by
    rw [tent, Finset.forall_mem_insert, cost_le hr, max_le_iff]
    simp [f, PiLp.inner_apply, Fintype.sum_option, mul_comm]
  have int : Integrable (fun g => f (.toLp 2 g)) (law ι) := int_sum.const_mul r
  have wt : (tent (corners ι r) a).Nonempty := Finset.insert_nonempty ..
  rw [gain, width w f cf (cost_le hr), width wt _ _ top, ←mul_sub,
    ←integral_sub _ int]
  · congr 1
    simp [bump, f, ←max_sub_sub_right]
  · exact ((int_coord none).const_mul _).sup int
  · fun_prop

variable (ι)

private lemma scale {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    gain ι r a = a * gain ι (r/a) 1 := by
  rw [formula hr, formula (by positivity), mul_left_comm, ← integral_const_mul a]
  congr 1
  simp [bump, mul_max_of_nonneg _ _ ha.le, mul_sub, ←mul_assoc, mul_div_cancel₀ _ ha.ne']

private lemma gain_pos : 0 < gain ι 1 1 := by
  rw [formula zero_le_one]
  have : Measure.IsOpenPosMeasure γ :=
    (gaussianReal_absolutelyContinuous' _ one_ne_zero).isOpenPosMeasure
  apply mul_pos (by positivity)
  refine integral_pos_of_integrable_nonneg_nonzero (by unfold bump; fun_prop)
    (int_bump _ _) (fun _ => le_max_right ..)
    (x := fun i : Option ι => i.elim 1 (fun _ => 0)) ?_
  simp [bump]

private lemma bdd :
    BddAbove (Set.range fun r : Set.Ioi (0:ℝ) => r.val ^ Fintype.card ι * gain ι r 1) := by
  let C := ∫ x : ℝ, Real.exp x ∂γ
  let D := ∫ x : ℝ, Real.exp (-|x|)
  refine ⟨τ * (C * D^Fintype.card ι), ?_⟩
  rintro _ ⟨⟨r,hr⟩,rfl⟩
  change 0 < r at hr
  change r ^ Fintype.card ι * gain ι r 1 ≤ _
  rw [formula hr.le, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let F (i : Option ι) : ℝ → ℝ := i.elim Real.exp (fun _ x => Real.exp (-(r*|x|)))
  have int (i : Option ι) : Integrable (F i) γ := by
    cases i with
    | none =>
      simpa [F] using (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
    | some _ =>
      apply (integrable_const (1:ℝ)).mono'
      · simp [F]; fun_prop
      · filter_upwards with x
        simp [F]
        positivity
  have up : (∫ g, bump r 1 g ∂law ι) ≤ ∫ g, ∏ i, F i (g i) ∂law ι := by
    apply integral_mono (int_bump ..) (Integrable.fintype_prod_dep int)
    intro g
    simp only [F, Fintype.prod_option, Option.elim_some, Option.elim_none, ←Real.exp_sum,
      Finset.sum_neg_distrib, ←Finset.mul_sum, ←Real.exp_add, bump, one_mul, ← sub_eq_add_neg]
    exact max_le (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
      (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans ?_
  rw [integral_fintype_prod_eq_prod F, Fintype.prod_option]
  simp only [F, Option.elim_some, Option.elim_none, Finset.prod_const, Finset.card_univ]
  rw [mul_left_comm, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg (fun _ => (Real.exp_pos _).le))
  exact pow_le_pow_left₀ (by positivity) (decay hr) _

lemma amplification {D : ℝ} (hD : 0 < D) {I : Type} [Fintype I] (a : I → ℝ)
    (ha : ∀ i, 0 < a i)
    (bound : ∀ r : ℝ, gain ι r D ≤ ∑ i, gain ι r (a i)) :
    D ^ (Fintype.card ι + 1) ≤ ∑ i, a i ^ (Fintype.card ι + 1) := by
  let n := Fintype.card ι
  let F (r : Set.Ioi (0:ℝ)) := r.val ^ n * gain ι r 1
  let M := ⨆ r, F r
  have hM (r) : F r ≤ M := le_ciSup (bdd ι) r
  have pos : 0 < M :=
    lt_of_lt_of_le (by simpa [F] using gain_pos ι) (hM ⟨1,by simp⟩)
  have up {r : ℝ} (hr : 0 < r) (i : I) :
      r^n * gain ι r (a i) ≤ a i ^ (n+1) * M := by
    have := ha i
    rw [scale ι hr.le this]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (hM ⟨r/a i, div_pos hr this⟩) (by positivity))
    dsimp [F]; rw [div_pow, pow_succ]; field_simp
  apply le_of_mul_le_mul_right _ pos
  apply (le_div_iff₀' (pow_pos hD _)).mp
  apply ciSup_le
  rintro ⟨r,hr⟩
  apply (le_div_iff₀' (pow_pos hD _)).mpr
  have ht : 0 < r*D := mul_pos hr hD
  refine le_trans ?_ (show (r*D)^n * gain ι (r*D) D ≤ _ from
    (mul_le_mul_of_nonneg_left (bound _) (pow_nonneg ht.le n)).trans (by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => up ht i)))
  rw [scale ι ht.le hD, mul_div_cancel_right₀ _ hD.ne', mul_pow, pow_succ]
  dsimp [F,n]
  exact le_of_eq (by ring)
