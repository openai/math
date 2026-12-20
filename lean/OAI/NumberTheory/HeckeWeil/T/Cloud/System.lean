module
public import OAI.NumberTheory.HeckeWeil.T.Cloud.Mean
public import OAI.NumberTheory.HeckeWeil.T.Cloud.Feasible
public import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Stationary arithmetic laws on the cloud
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open MeasureTheory
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {t : ℝ} (H : ExactPrice E K) (k : ∀ v : Place K, Coeff v) (ht : 0 < t)

lemma Coeff.emb_ne {v : Place K} (j : Coeff v) {X : Type} {T : X → K} (hn : T ≠ 0) :
    j.emb ∘ T ≠ 0 := fun e => hn (funext fun x => j.emb.injective (by simpa using congrFun e x))

lemma Coeff.integral_mass {v : Place K} (j : Coeff v) (hv : ¬v.IsInf) {X : Type} [Finite X]
    {T : X → K} (hi : ∀ x, IsIntegral ℤ (T x)) :
    (j.tariff ht).mass (j.emb ∘ T) ≤ 0 := by
  let := Fintype.ofFinite X
  let D := j.tariff ht
  rw [Tariff.mass_eq, D.c_nonarch hv, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
  refine Finset.sup_le fun x _ => ?_
  change D.charge ‖j.emb (T x)‖ ≤ 0
  rw [j.isom, ← D.charge_one]
  apply D.charge_mono (v.abv.nonneg _)
  cases v with
  | inf => exact (hv rfl).elim
  | fin w => exact w.abv_le_one ⟨_, hi x⟩

namespace Cloud

/-- Shift placement. -/
def action : Mean.Action E (Cloud H k ht) where
  τ a := {
    toFun := fun q v => ⟨(q v).val.shift a, (q v).property.shift a⟩
    continuous_toFun := continuous_pi fun v =>
      ((Book.continuous_shift a).comp
        (continuous_subtype_val.comp (continuous_apply v))).subtype_mk _ }
  zero _ := funext fun _ => Subtype.ext (Book.shift_zero _)
  add _ _ _ := funext fun _ => Subtype.ext (Book.shift_add ..)

/-- Positivity test: dominates a surplus sum up to finite place set. -/
def tested (f : C((Cloud H k ht), ℝ)) : Prop :=
  ∃ (s : Finset (Place K)), (∀ σ, Place.inf σ ∈ s) ∧
  ∃ (X : Type) (_ : Finite X) (L : Layout E X) (T : X → K), T ≠ 0 ∧
    (∀ x, IsIntegral ℤ (T x)) ∧ ∀ q, ∑ v ∈ s, surplus L T q v ≤ f q

variable {H k ht}
variable {X Y : Type} [Finite X] [Finite Y]

lemma surplus_nonpos (q : (Cloud H k ht)) (v : Place K) (hv : ¬ v.IsInf)
    (L : Layout E X) {T : X → K} (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) :
    surplus L T q v ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos v.weight_pos.le (sub_nonpos.mpr ?_)
  rw [← WithBot.coe_le_coe, (q v).property.rules.coe_real _ ((k v).emb_ne hn),
    ← Price.book_real, H.rules.coe_real _ hn]
  exact ((q v).property.fair.upper ..).trans
    (add_le_of_nonpos_right ((k v).integral_mass ht hv hi))

lemma enlarge (q : (Cloud H k ht)) {s u : Finset (Place K)} (hs : ∀ σ, Place.inf σ ∈ s) (e : s ⊆ u)
    (L : Layout E X) {T : X → K} (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) :
    ∑ v ∈ u, surplus L T q v ≤ ∑ v ∈ s, surplus L T q v := by
  rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum_of_subset_of_nonneg e fun v _ hv =>
    neg_nonneg.mpr (surplus_nonpos q v ?_ L hn hi)
  cases v with
  | inf => exact (hv (hs _)).elim
  | fin => simp [Place.IsInf]

lemma tested_pos {f : C((Cloud H k ht), ℝ)} (hf : 0 ≤ f) : tested H k ht f := by
  refine ⟨Finset.univ.image Place.inf, fun _ => by simp,
    Unit, inferInstance, Layout.subsingle E Unit, 1, one_ne_zero,
    fun _ => isIntegral_one, fun q => ?_⟩
  apply le_trans _ (hf q)
  change _ ≤ 0
  refine Finset.sum_nonpos fun v _ => ?_
  rw [surplus, show (k v).emb ∘ (1 : Unit → K) = 1 by ext; simp,
    ← Price.book_real, Book.real, Book.real, (q v).property.rules.times.one, H.rules.times.one,
    sub_self, mul_zero]

lemma surplus_prod (q : (Cloud H k ht)) (v : Place K) (L : Layout E X) (M : Layout E Y)
    {T : X → K} {U : Y → K} (hn : T ≠ 0) (hm : U ≠ 0) :
    surplus (L.prod M) (tmul T U) q v = surplus L T q v + surplus M U q v := by
  unfold surplus
  simp_rw [← Price.book_real]
  rw [show (k v).emb ∘ tmul T U = tmul ((k v).emb ∘ T) ((k v).emb ∘ U) by ext; simp,
    (q v).property.rules.real_tmul _ _ ((k v).emb_ne hn) ((k v).emb_ne hm),
    H.rules.real_tmul _ _ hn hm]
  ring

variable (H k ht) in
/-- Additive closure follows from tensor additivity. -/
def tests : AddSubmonoid C((Cloud H k ht), ℝ) where
  carrier := {f | tested H k ht f}
  zero_mem' := tested_pos le_rfl
  add_mem' := by
    rintro f g ⟨s, hs, X, _, L, T, hn, hi, hf⟩ ⟨u, hu, Y, _, M, U, hm, hj, hg⟩
    refine ⟨s ∪ u, fun _ => Finset.mem_union_left _ (hs _), X × Y, inferInstance, L.prod M,
      tmul T U, ?_, fun i => (hi i.1).mul (hj i.2), fun q => ?_⟩
    · obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
      obtain ⟨y, hy⟩ := Function.ne_iff.mp hm
      exact fun e => mul_ne_zero hx hy (congrFun e (x, y))
    · simp_rw [surplus_prod q _ L M hn hm, Finset.sum_add_distrib]
      exact add_le_add ((enlarge q hs Finset.subset_union_left L hn hi).trans (hf q))
        ((enlarge q hu Finset.subset_union_right M hm hj).trans (hg q))

lemma good (h : Anchor H) (hd : ∀ v : Place K, v.IsInf → DenseRange (k v).emb) :
    Mean.Good (action H k ht) (tests H k ht) where
  pos := tested_pos
  feasible := by
    rintro f ⟨s, hs, X, _, L, T, hn, hi, hf⟩
    obtain ⟨q, g⟩ := feasible (ht := ht) h hd L hn hi s hs
    exact ⟨q, g.trans (hf q)⟩
  stable := by
    rintro f ⟨s, hs, X, _, L, T, hn, hi, hf⟩ a
    refine ⟨s, hs, X, inferInstance, L.map (· + a), T, hn, hi, fun q => ?_⟩
    apply le_trans _ (hf ((action H k ht).τ a q))
    refine Finset.sum_le_sum fun v _ => le_of_eq ?_
    rw [surplus, surplus, Price.real, H.transl]
    rfl

lemma real_continuous (v : Place K) (L : Layout E X) (T) :
    Continuous (fun q : (Cloud H k ht) => (q v).val.real L T) :=
  continuous_real _ (continuous_subtype_val.comp (continuous_apply v))
    (fun q => (q v).property.rules) L T

lemma surplus_continuous (v : Place K) (L : Layout E X) (T) :
    Continuous (fun q : (Cloud H k ht) => surplus L T q v) :=
  continuous_const.mul ((real_continuous v L _).sub continuous_const)

variable [MeasurableSpace (Cloud H k ht)] [BorelSpace (Cloud H k ht)]

/-- Expected price minus exact. -/
def gain (μ : Measure (Cloud H k ht)) (L : Layout E X) (T : X → K) (v : Place K) : ℝ :=
  (∫ q, (q v).val.real L ((k v).emb ∘ T) ∂μ) - H.real L T

lemma integrable_real (μ : Measure (Cloud H k ht)) [IsFiniteMeasure μ]
    (v : Place K) (L : Layout E X) (T) :
    Integrable (fun q => (q v).val.real L T) μ :=
  (real_continuous v L T).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_surplus (μ : Measure (Cloud H k ht)) [IsProbabilityMeasure μ]
    (v : Place K) (L : Layout E X) (T : X → K) :
    ∫ q, surplus L T q v ∂μ = v.weight * gain μ L T v := by
  simp only [surplus]
  rw [integral_const_mul, integral_sub (integrable_real ..) (integrable_const _),
    integral_const, probReal_univ, one_smul, gain]

/-- Stationary cloud law with arithmetic inequality for integral tensors. -/
structure Climate (μ : Measure (Cloud H k ht)) : Prop where
  prob : IsProbabilityMeasure μ
  reg : μ.Regular
  stationary (e : E) : μ.map ((action H k ht).τ e) = μ
  integral {X : Type} [Finite X] (L : Layout E X) {T : X → K}
      (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
      (s : Finset (Place K)) (hs : ∀ σ, Place.inf σ ∈ s) :
    0 ≤ ∑ v ∈ s, v.weight * gain μ L T v

theorem exists_climate (h : Anchor H) (hd : ∀ v : Place K, v.IsInf → DenseRange (k v).emb) :
    ∃ μ : Measure (Cloud H k ht), Climate μ := by
  obtain ⟨μ, hp, hr, hs, htest⟩ := Mean.stationary (good (ht := ht) h hd)
  refine ⟨μ, hp, hr, hs, ?_⟩
  intro X _ L T hn hi s hs'
  simp_rw [← integral_surplus]
  rw [← integral_finsetSum s (fun v _ =>
    (surplus_continuous v L T).integrable_of_hasCompactSupport
      (μ := μ) (HasCompactSupport.of_compactSpace _))]
  exact htest ⟨_, continuous_finsetSum s (fun v _ => surplus_continuous v L T)⟩
    ⟨s, hs', X, inferInstance, L, T, hn, hi, fun _ => le_rfl⟩

end Cloud

end OAI.NumberTheory.HeckeWeil.T
