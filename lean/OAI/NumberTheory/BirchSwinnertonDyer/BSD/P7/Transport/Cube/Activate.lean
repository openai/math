module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Lovasz
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Cube.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Cube

open Filter Finset MeasureTheory
open scoped Topology

/-- Rule for assigning labels β to sources α: using a d-dimensional
activation grid for parameters in M, a source, row ρ and cell stamp K
determine a label. In use K is countable and stamp measurable. -/
structure Schedule (M d α β ρ K : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M] [Fintype d] where
  grid : Grid M d
  stamp : M → K
  token : α → ρ → K → β

namespace Schedule

abbrev Phase (d α ρ : Type*) := (α → d → UnitAddCircle) × (α → ρ)

variable {M d α β ρ K : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [Fintype d]
    (s : Schedule M d α β ρ K)

def weight (p : Phase d α ρ) (x : α → M) (y : α) :=
  s.grid.bump (p.1 y) (x y)

def label (p : Phase d α ρ) (x : α → M) (y : α) :=
  s.token y (p.2 y) (s.stamp (s.grid.corner (p.1 y) (x y)))

variable [Fintype α] (A : Activation α β)

section Value

variable (p : Phase d α ρ) (x : α → M)

/-- Average over one threshold shared by all sources. -/
def value := lovasz (A.C (s.label p x)) (s.weight p x)

def marg := marginal (decreasing (s.weight p x)) (A.C (s.label p x))

omit [Fintype α] in
lemma weight_mem (y : α) : s.weight p x y ∈ Set.Icc 0 1 :=
  s.grid.bump_mem ..

lemma value_eq : s.value A p x = ∑ y, s.marg A p x y * s.weight p x y :=
  (A.sub _).lovasz_eq (s.weight_mem p x)

private lemma marg_nonneg (y : α) : 0 ≤ s.marg A p x y :=
  (A.sub _).marginal_nonneg _ _

private lemma marg_le (y : α) : s.marg A p x y ≤ A.cap y :=
  A.cap_bound _ _ _

private lemma value_bound : |s.value A p x| ≤ A.budget := by
  rw [value_eq]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_)
  have hm := s.marg_nonneg A p x y
  rw [abs_of_nonneg (mul_nonneg hm (s.weight_mem p x y).1)]
  exact (mul_le_of_le_one_right hm (s.weight_mem p x y).2).trans (s.marg_le ..)

lemma value_close :
    |s.value A p x - A.C (s.label p x) univ| ≤ ∑ y, A.cap y * (1 - s.weight p x y) := by
  have hm : ∑ y, s.marg A p x y = A.C (s.label p x) univ := (A.sub _).sum_marginal _
  rw [value_eq, ← hm, abs_sub_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_)
  have h := sub_nonneg.mpr (s.weight_mem p x y).2
  rw [← mul_one_sub, abs_of_nonneg (mul_nonneg (s.marg_nonneg A p x y) h)]
  exact mul_le_mul_of_nonneg_right (s.marg_le ..) h

private lemma value_lip (x' : α → M) :
    s.value A p x - s.value A p x' ≤ A.budget * s.grid.lip * dist x x' := by
  classical
  -- Keep marginals at x and test at x', ignoring sources that changed cells.
  let c (t : α → M) y := s.grid.corner (p.1 y) (t y)
  let J := univ.filter (fun y => c x' y = c x y)
  have h : ∑ y ∈ J, s.marg A p x y * s.weight p x' y ≤ s.value A p x' := by
    refine (A.sub _).le_lovasz _ (A.sub _) J ?_ (s.weight_mem p x')
    intro S hS
    refine A.congr S (fun y hy => ?_)
    exact congrArg (fun v => s.token y (p.2 y) (s.stamp v)) (mem_filter.mp (hS hy)).2.symm
  apply (sub_le_sub_left h _).trans
  unfold J
  rw [sum_filter, value_eq, ← sum_sub_distrib, Activation.budget, sum_mul, sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_ite_zero, ← mul_sub, mul_assoc]
  have hle : s.grid.lip * dist (x y) (x' y) ≤ s.grid.lip * dist x x' :=
    mul_le_mul_of_nonneg_left (dist_le_pi_dist x x' y) s.grid.lip_nonneg
  exact mul_le_mul_of_nonneg (s.marg_le ..) ((s.grid.cell_lip ..).trans hle)
    (s.marg_nonneg ..) (mul_nonneg s.grid.lip_nonneg dist_nonneg)

def Clean := (∀ y, s.weight p x y ≠ 0) ∧ Function.Injective (s.weight p x)

private lemma cell_formula (h : s.Clean p x) :
    s.value A p =ᶠ[𝓝 x] fun x' => ∑ y, s.marg A p x y * s.weight p x' y := by
  let k z := decreasing (s.weight p z)
  have cw (y : α) : Continuous fun z => s.weight p z y :=
    (s.grid.bump_lip _).continuous.comp (continuous_apply y)
  have hk (i j : α) : ∀ᶠ z in 𝓝 x, k x i < k x j → k z i < k z j := by
    by_cases he : k x i < k x j
    · have lt : s.weight p x j < s.weight p x i :=
        (decreasing_le he.le).lt_of_ne (fun eq => he.ne (congrArg _ (h.2 eq.symm)))
      filter_upwards [((cw j).continuousAt.eventually_lt (cw i).continuousAt lt)] with z hz _
      exact lt_of_not_ge (fun hr => hz.not_ge (decreasing_le hr))
    · exact .of_forall fun _ hz => (he hz).elim
  have hl : ∀ᶠ z in 𝓝 x, ∀ y, s.label p z y = s.label p x y := by
    refine eventually_all.mpr fun y => ?_
    filter_upwards [(continuous_apply y).continuousAt.eventually
      (s.grid.eventually_corner _ _ (h.1 y))] with z hz
    rw [label, label, hz]
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hk i)), hl] with z hk hl
  have hb (i : α) : before (k z) i = before (k x) i := by
    refine filter_congr fun j _ => ⟨fun hz => ?_, hk j i⟩
    exact (le_of_not_gt fun hx => hz.asymm (hk i j hx)).lt_of_ne
      (fun he => hz.ne (congrArg _ ((k x).injective he)))
  rw [value_eq]
  refine sum_congr rfl (fun i _ => ?_)
  unfold marg marginal
  rw [funext hl]
  rw [show decreasing (s.weight p z) = k z from rfl, hb]

private lemma smoothAt (h : s.Clean p x) : ContDiffAt ℝ 1 (s.value A p) x := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (s.cell_formula A p x h)
  refine ContDiffAt.sum (fun i _ => contDiffAt_const.mul ?_)
  exact (s.grid.smoothAt _ _ (h.1 i)).comp (f := fun z : α → M => z i) _ (by fun_prop)

lemma deriv (h : s.Clean p x) (v : α → M) :
    fderiv ℝ (s.value A p) x v =
      ∑ y, s.marg A p x y * fderiv ℝ (s.grid.bump (p.1 y)) (x y) (v y) := by
  let m := s.marg A p x
  let D i := fderiv ℝ (s.grid.bump (p.1 i)) (x i)
  let P (i : α) : (α → M) →L[ℝ] M := ContinuousLinearMap.proj i
  have hd : HasFDerivAt (fun z => ∑ i, s.marg A p x i * s.weight p z i)
      (∑ i, m i • (D i).comp (P i)) x := by
    refine HasFDerivAt.fun_sum (fun i _ => ?_)
    have hi : HasFDerivAt (s.grid.bump (p.1 i)) (D i) (P i x) :=
      ((s.grid.smoothAt _ _ (h.1 i)).differentiableAt (by simp)).hasFDerivAt
    exact (hi.comp x (P i).hasFDerivAt).const_smul (m i)
  rw [(s.cell_formula A p x h).fderiv_eq, hd.fderiv, _root_.sum_apply]
  rfl

end Value

variable [MeasurableSpace ρ]

private lemma meas [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]
    [MeasurableSingletonClass ρ] [Finite ρ]
    (hs : Measurable s.stamp) (x : α → M) : Measurable (fun p => s.value A p x) := by
  classical
  let g (r : Phase d α ρ × ℝ) (y : α) : ρ × K × Prop :=
    (r.1.2 y, s.stamp (s.grid.corner (r.1.1 y) (x y)), r.2 ≤ s.weight r.1 x y)
  have hg : Measurable g := by
    refine measurable_pi_iff.mpr fun y => Measurable.prodMk (by fun_prop)
      ((hs.comp (by fun_prop)).prodMk (_root_.measurableSet_setOfPred.mp (measurableSet_le measurable_snd ?_)))
    unfold weight
    fun_prop
  let f (v : α → ρ × K × Prop) :=
    A.C (fun y => s.token y (v y).1 (v y).2.1) (univ.filter fun y => (v y).2.2)
  simp only [value, lovasz, intervalIntegral.integral_of_le zero_le_one]
  refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
    (Measurable.stronglyMeasurable ?_))
  exact (measurable_of_countable f).comp hg

-- The joint row law is uniform on all tuples.
def uniform (S : Type*) [MeasurableSpace S] : Measure S :=
  (Measure.count (Set.univ : Set S))⁻¹ • Measure.count

instance {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite S] [Nonempty S] : IsProbabilityMeasure (uniform S) where
  measure_univ := by
    rw [uniform, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel]
    · simp
    · exact measure_ne_top _ _

instance {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [AddCommGroup S] [Finite S] : Measure.IsAddRightInvariant (uniform S) := by
  unfold uniform
  infer_instance

abbrev law (d α ρ : Type*) [Fintype d] [Fintype α] [MeasurableSpace ρ] : Measure (Phase d α ρ) :=
  volume.prod (uniform (α → ρ))

/-- Expected cost over grids and rows. -/
def smooth := average (law d α ρ) (s.value A)

variable [Finite ρ] [MeasurableSingletonClass ρ]

lemma period [AddCommGroup ρ] (c : α → M) (r : α → ρ)
    (h : ∀ (row : α → ρ) (J : α → M),
      A.C (fun y => s.token y (row y + r y) (s.stamp (J y + c y))) =
      A.C (fun y => s.token y (row y) (s.stamp (J y)))) :
    Function.Periodic (s.smooth A) c := by
  intro x
  let q : Phase d α ρ := (fun y => s.grid.shift (c y), r)
  unfold smooth average
  have : Measure.IsAddRightInvariant (volume : Measure (α → d → UnitAddCircle)) :=
    Measure.instIsAddRightInvariantForallVolumeOfMeasurableAddOfSigmaFinite
  have mp (q : Phase d α ρ) : MeasurePreserving (· + q) (law d α ρ) (law d α ρ) :=
    (measurePreserving_add_right _ q.1).prod (measurePreserving_add_right _ q.2)
  have : MeasurableAdd (Phase d α ρ) :=
    ⟨fun z => by simpa [add_comm z] using (mp z).measurable, fun z => (mp z).measurable⟩
  have : Measure.IsAddRightInvariant (law d α ρ) := ⟨fun z => (mp z).map_eq⟩
  rw [← integral_add_right_eq_self (fun p => s.value A p (x+c)) q]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have hw : s.weight (p+q) (x+c) = s.weight p x :=
    funext fun y => s.grid.bump_shift (p.1 y) (x y) (c y)
  have hl : s.label (p+q) (x+c) = fun y =>
      s.token y (p.2 y + r y) (s.stamp (s.grid.corner (p.1 y) (x y) + c y)) := by
    funext y; rw [← Grid.corner_shift]; rfl
  change s.value A (p+q) (x+c) = _
  rw [value, hw, hl, h]
  rfl

variable [Nonempty d] [Nonempty ρ]

private lemma clean_ae (x : α → M) : ∀ᵐ p ∂law d α ρ, s.Clean p x :=
  measurePreserving_fst.quasiMeasurePreserving.ae (s.grid.ae_clean x)

variable [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]

lemma regular (hs : Measurable s.stamp) : Regular (law d α ρ) (s.value A) where
  bound := ⟨_, s.value_bound A⟩
  lip := by
    refine ⟨⟨_, mul_nonneg A.budget_nonneg s.grid.lip_nonneg⟩, fun p =>
      LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨s.value_lip A p x y, by rw [dist_comm]; exact s.value_lip ..⟩
  meas := s.meas A hs
  smooth x := (s.clean_ae x).mono (fun p => s.smoothAt A p x)

lemma endpoint (hs : Measurable s.stamp) (x : α → M) (u e : ℝ)
    (h : ∀ p, |A.C (s.label p x) univ - u| ≤ e) :
    |s.smooth A x - u| ≤ A.budget * s.grid.deficit + e := by
  let μ := law d α ρ
  have hy (y : α) : MeasurePreserving (fun p : Phase d α ρ => p.1 y) μ volume :=
    (measurePreserving_eval (fun _ => volume) y).comp measurePreserving_fst
  let r y p := A.cap y * (1 - s.weight p x y)
  have ri y : Integrable (r y) μ := ((integrable_const _).sub
    ((hy y).integrable_comp_of_integrable (s.grid.bump_int (x y)))).const_mul _
  have c (t : ℝ) : ∫ _p, t ∂μ = t := by simp
  calc
    _ = |∫ p, s.value A p x - u ∂μ| := by
      rw [integral_sub ((s.regular A hs).integrable x) (integrable_const _), c]; rfl
    _ ≤ ∫ p, (∑ y, r y p) + e ∂μ :=
      norm_integral_le_of_norm_le (f := fun p => s.value A p x - u)
        ((integrable_finsetSum univ (fun y _ => ri y)).add (integrable_const e))
        (.of_forall fun p => (abs_sub_le _ _ _).trans (add_le_add (s.value_close A p x) (h p)))
    _ ≤ _ := by
      rw [integral_add (integrable_finsetSum _ (fun y _ => ri y)) (integrable_const _),
        integral_finsetSum _ (fun y _ => ri y), c, Activation.budget, sum_mul]
      refine add_le_add_left (sum_le_sum fun y _ => ?_) _
      unfold r weight
      rw [integral_const_mul, Grid.integral_preserving (hy y)
        (fun q => 1 - s.grid.bump q (x y)) (by fun_prop)]
      exact mul_le_mul_of_nonneg_left (s.grid.mean_deficit _) (A.cap_nonneg y)

variable [FiniteDimensional ℝ M]

lemma smooth_nice (hs : Measurable s.stamp) : Nice (s.smooth A) := (s.regular A hs).nice

lemma direction (hs : Measurable s.stamp) {Z : Type*} [Fintype Z] (L : Z → Activation α β)
    (f : α → Z → ℝ) (v : α → M) (w : Z → α → M) (B D : ℝ)
    (hv : ∀ y, v y = ∑ z, f y z • w z y) (hB : 0 ≤ B) (hw : ∀ z y, ‖w z y‖ ≤ B)
    (hd : ∀ (o : α → β) (k : α ↪ ℝ ×ₗ ℕ),
      ∑ y, ∑ z, |marginal k ((L z).C o) y - f y z * marginal k (A.C o) y| ≤ D)
    (x : α → M) :
    Compare (s.smooth A) (fun z => s.smooth (L z)) v w (D * (s.grid.lip * B)) x := by
  refine (s.regular A hs).compare (fun z => s.regular (L z) hs) ?_
  filter_upwards [s.clean_ae x] with p hp
  unfold Compare
  simp only [fun C => s.deriv C p x hp]
  rw [sum_comm, abs_sub_comm]
  have hdisc : ∑ y, ∑ z, |s.marg (L z) p x y - f y z * s.marg A p x y| ≤ D := hd _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hdisc (mul_nonneg s.grid.lip_nonneg hB))
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_)
  rw [hv, map_sum, mul_sum, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => ?_)
  rw [map_smul, smul_eq_mul, ← mul_assoc, mul_comm _ (f y z), ← sub_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ (s.grid.bump_lip _))
      (hw z y) (norm_nonneg _) s.grid.lip_nonneg)

end Schedule
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Cube
