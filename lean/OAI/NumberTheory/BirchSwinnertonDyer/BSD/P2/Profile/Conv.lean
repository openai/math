module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter Real
open scoped Topology

namespace BSD.P2.Profile

variable (p q r : Profile) {F : Level}

theorem integrable_convolve (z : TimeAxis) :
    Integrable (fun x ↦ p x * q (x⁻¹ * z)) := by
  obtain ⟨C,h⟩ := q.bounded
  exact p.integrable.mul_bdd
    ((show Measurable (fun x ↦ q (x⁻¹ * z)) from by fun_prop).aestronglyMeasurable)
    (ae_of_all _ (fun x ↦ h _))

private lemma bal_convolve' (z : TimeAxis) :
    exp (z.t/2) * (∫ x, p x * q (x⁻¹ * z)) = ∫ x, p.bal x * q.bal (x⁻¹ * z) := by
  rw [← integral_const_mul]
  congr 1
  ext x
  simp only [bal, TimeType.mul_t, TimeType.inv_t]
  rw [show (-x.t + z.t) / 2 = z.t/2 - x.t/2 by ring, exp_sub]
  field_simp

private lemma tail_convolve :
    Tail (fun z : TimeAxis ↦ ∫ x, p x * q (x⁻¹ * z)) := by
  obtain ⟨a, ha, C, hC⟩ := p.tail
  obtain ⟨b, hb, D, hD⟩ := q.tail
  obtain ⟨c, hc, h⟩ := exists_between (lt_min ha hb)
  have h0 : 0 ≤ c := by linarith
  have hC' := hC.nonneg
  have hD' := hD.nonneg
  have hc' := sub_pos.mpr (lt_min_iff.mp h).1
  refine ⟨c, hc, ∫ x : TimeAxis, C * D * exp (-(a-c)*|x.t|), fun z ↦ ?_⟩
  rw [bal_convolve', ← abs_of_pos (exp_pos (c * _)), ← abs_mul, ← integral_const_mul]
  rw [← norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_time_exp (G := GQ) hc').const_mul _) ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
  calc
    _ ≤ exp _ * ((C * exp (-a * |x.t|)) * (D * exp (-b * |(x⁻¹*z).t|))) := by
      gcongr
      · exact hC.abs_bal_le _
      · exact hD.abs_bal_le _
    _ = C * D * exp (c * |z.t| - a * |x.t| - b * |(x⁻¹*z).t|) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add, neg_mul, neg_mul]; ring
    _ ≤ _ := by
      have hz : |z.t| ≤ |x.t| + |(x⁻¹*z).t| := by
        simpa using abs_add_le x.t (x⁻¹*z).t
      gcongr
      linarith [mul_le_mul_of_nonneg_left hz h0,
        mul_le_mul_of_nonneg_right (lt_min_iff.mp h).2.le (abs_nonneg (x⁻¹*z).t)]

private lemma level_convolve (hq : q.AtLevel F) :
    Function.FactorsThrough (fun z ↦ ∫ x, p x * q (x⁻¹ * z)) F.resTime := by
  intro z w eqn
  dsimp
  congr 1
  funext x
  exact congrArg _ (hq (by rw [map_mul, map_mul, eqn]))

/-- Profile convolution. -/
def convolve : Profile where
  toFun z := ∫ x, p x * q (x⁻¹ * z)
  tail := tail_convolve p q
  level' := let ⟨_,h⟩ := q.level; ⟨_, level_convolve p q h⟩
  meas g := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    unfold Function.uncurry
    fun_prop

theorem convolve_apply (z : TimeAxis) :
    p.convolve q z = ∫ x, p x * q (x⁻¹ * z) := by rfl

theorem bal_convolve (z : TimeAxis) :
    (p.convolve q).bal z = ∫ x, p.bal x * q.bal (x⁻¹ * z) :=
  bal_convolve' p q z

theorem AtLevel.convolve {q} (hq : AtLevel q F) : (p.convolve q).AtLevel F :=
  level_convolve p q hq

theorem convolve_nonneg {p q : Profile} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ p.convolve q :=
  fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (hp _) (hq _)

theorem convolve_add :
    p.convolve (q + r) = p.convolve q + p.convolve r := by
  ext z
  simp only [convolve_apply, add_apply, mul_add]
  exact integral_add (integrable_convolve ..) (integrable_convolve ..)

theorem add_convolve :
    (p + q).convolve r = p.convolve r + q.convolve r := by
  ext z
  simp only [convolve_apply, add_apply, add_mul]
  exact integral_add (integrable_convolve ..) (integrable_convolve ..)

theorem convolve_U (a : TimeAxis) :
    p.convolve (q.U a) = (p.convolve q).U a := by
  ext z
  rw [← bal_eq_bal, bal_convolve, bal_U, bal_convolve]
  simp only [bal_U, mul_assoc]

theorem U_time_convolve (t : ℝ) :
    (p.U ⟨t,1⟩).convolve q = (p.convolve q).U ⟨t,1⟩ := by
  let a : TimeAxis := ⟨t,1⟩
  ext z
  rw [← bal_eq_bal, bal_convolve, bal_U, bal_convolve,
    ← integral_mul_right_eq_self (fun x ↦ (p.U a).bal x * q.bal (x⁻¹*z)) a]
  congr 1
  funext x
  rw [bal_U, mul_inv_cancel_right]
  congr 2
  exact TimeType.ext (by simp; ring) (by simp [a])

variable {p q}

/-- Time support in `[-R,R]`. -/
@[expose] def RadialSupp (p : Profile) (R : ℝ) : Prop :=
  ∀ z, p z ≠ 0 → |z.t| ≤ R

namespace RadialSupp

variable {R S : ℝ}

theorem mono (hp : p.RadialSupp R) (h : R ≤ S) : p.RadialSupp S :=
  fun _ hx ↦ (hp _ hx).trans h

theorem zero : RadialSupp 0 R := fun _ h ↦ (h rfl).elim

theorem smul (hp : p.RadialSupp R) (c : ℝ) : (c • p).RadialSupp R :=
  fun _ h ↦ hp _ (right_ne_zero_of_mul h)

theorem add (hp : p.RadialSupp R) (hq : q.RadialSupp R) :
    (p + q).RadialSupp R := by
  intro x hx
  by_cases h : p x = 0
  · rw [add_apply, h, zero_add] at hx
    exact hq _ hx
  · exact hp _ h

theorem convolve (hp : p.RadialSupp R) (hq : q.RadialSupp S) :
    (p.convolve q).RadialSupp (R + S) := by
  intro z
  contrapose!
  intro hz
  have eqn (x) : p x * q (x⁻¹*z) = 0 := by
    by_contra h
    have ht := add_le_add (hp x <| left_ne_zero_of_mul h) (hq _ <| right_ne_zero_of_mul h)
    apply not_le_of_gt hz
    refine le_trans ?_ ht
    simpa using abs_add_le x.t (x⁻¹*z).t
  simp_rw [convolve_apply, eqn, integral_zero]

end RadialSupp

theorem Compact.convolve (hp : p.Compact) (hq : q.Compact) : (p.convolve q).Compact :=
  ⟨_, RadialSupp.convolve hp.choose_spec hq.choose_spec⟩

private lemma variation_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℝ → α → ℝ} {g : α → ℝ}
    (hi : ∀ t, Integrable (f t) μ) (hg : Integrable g μ)
    (hv : ∀ x, VariationBound (f · x) univ (g x)) :
    VariationBound (fun t ↦ ∫ x, f t x ∂μ) univ (∫ x, g x ∂μ) := by
  refine .of_forall_sum_le (integral_nonneg fun x ↦ (hv x).nonneg) ?_
  intro n u hu hm
  let D i x := dist (f (u (i+1)) x) (f (u i) x)
  have hD : ∀ i ∈ Finset.range n, Integrable (D i) μ :=
    fun i _ ↦ ((hi (u (i+1))).sub (hi (u i))).norm
  calc
    _ ≤ ∑ i ∈ Finset.range n, ∫ x, D i x ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      rw [dist_eq_norm_sub, ← integral_sub (hi _) (hi _)]
      exact norm_integral_le_integral_norm _
    _ ≤ _ := by
      rw [← integral_finsetSum _ hD]
      exact integral_mono (integrable_finsetSum _ hD) hg fun x ↦ (hv x).sum_dist_le n hu hm

variable (p)

theorem HasVariation.convolve {C} (hq : q.HasVariation C) :
    (p.convolve q).HasVariation ((∫ x, |p.bal x|) * C) := by
  intro g
  simp_rw [bal_convolve]
  rw [← integral_mul_const]
  refine variation_integral ?_ (p.integrable_bal.abs.mul_const _) ?_
  · intro t
    apply p.integrable_bal.mul_bdd
    · apply Measurable.aestronglyMeasurable; fun_prop
    · exact ae_of_all _ fun _ ↦ hq.abs_bal_le _
  · intro x
    have hmono : Monotone (fun u ↦ -x.t + u) := monotone_const.add monotone_id
    exact ((hq (x.g⁻¹*g)).comp_mono hmono).const_mul _

theorem BV.convolve (hq : q.BV) : (p.convolve q).BV :=
  (hq.exists_hasVariation.choose_spec.convolve p).bv

theorem Phase.convolve {p} (hp : Phase F p) (hq : q.Phase F) :
    Phase F (p.convolve q) :=
  ⟨convolve_nonneg hp.nonneg hq.nonneg, hp.compact.convolve hq.compact,
    hq.level.convolve _, hq.bv.convolve _⟩

/-- The time slab of radius `R`. -/
@[expose] def slab (R : ℝ) : Set TimeAxis := {z | |z.t| ≤ R}

theorem measurableSet_slab (R : ℝ) : MeasurableSet (slab R) :=
  measurableSet_le (by fun_prop) measurable_const

theorem volume_slab_lt_top (R : ℝ) : volume (slab R) < ⊤ := by
  have eqn : slab R = TimeType.t ⁻¹' Icc (-R) R := by ext; simp [slab, abs_le]
  rw [eqn, TimeType.measurePreserving_t.measure_preimage measurableSet_Icc.nullMeasurableSet]
  exact measure_Icc_lt_top

theorem integrable_slab (R C : ℝ) :
    Integrable ((slab R).indicator (fun _ ↦ C)) :=
  (integrable_indicator_iff (measurableSet_slab R)).mpr
    (integrableOn_const (volume_slab_lt_top R).ne)

end BSD.P2.Profile

end OAI.NumberTheory.BirchSwinnertonDyer
