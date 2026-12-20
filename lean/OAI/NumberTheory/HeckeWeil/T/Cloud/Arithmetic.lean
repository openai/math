module
public import OAI.NumberTheory.HeckeWeil.T.Cloud.System

/-!
# Arithmetic on all tensors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (logBot scaleBot)
open MeasureTheory Filter
open scoped Classical

namespace Cloud

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {H : ExactPrice E K} {k : ∀ v : Place K, Coeff v}
variable {t : ℝ} {ht : 0 < t}
variable [MeasurableSpace (Cloud H k ht)] [BorelSpace (Cloud H k ht)]
variable {μ : Measure (Cloud H k ht)}

variable {X : Type} [Finite X]

lemma Climate.arithmetic_int (h : Climate μ) (L : Layout E X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) :
    ∃ s, 0 ≤ s ∧ HasSum (fun v : Place K => v.weight * gain μ L T v) s := by
  have := h.prob
  let D := Finset.univ.image (Place.inf (K := K))
  let f (A : Finset (Place K)) := ∑ v ∈ D ∪ A, v.weight * gain μ L T v
  have nn (A) : 0 ≤ f A :=
    h.integral L hn hi _ fun σ => Finset.mem_union_left _ (by simp [D])
  have g : Antitone f := by
    intro A B le
    unfold f
    rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset_union_right le)
      (fun v _ hv => neg_nonneg.mpr ?_)
    rw [← integral_surplus]
    have hv' : ¬v.IsInf := by
      cases v with
      | inf => exact (hv (by simp [D])).elim
      | fin => simp [Place.IsInf]
    exact integral_nonpos (fun q => surplus_nonpos q v hv' L hn hi)
  refine ⟨⨅ A, f A, le_ciInf nn, ?_⟩
  refine (tendsto_atTop_ciInf g ⟨0, Set.forall_mem_range.mpr nn⟩).congr' ?_
  filter_upwards [eventually_ge_atTop D] with A hA
  exact Finset.sum_congr (Finset.union_eq_right.mpr hA) (fun _ _ => rfl)

lemma Climate.gain_smul (h : Climate μ) (L : Layout E X) {T : X → K}
    (hn : T ≠ 0) {a : K} (ha : a ≠ 0) (v : Place K) :
    gain μ L (a • T) v = gain μ L T v + t * Real.log (v.abv a) := by
  have := h.prob
  have eh : H.real L (a • T) = H.real L T := by
    unfold Price.real
    rw [H.val_smul, Tariff.cold_scalar ha, zero_add]
  have scalar : ((k v).tariff ht).scalar ((k v).emb a) = ↑(t * Real.log (v.abv a)) := by
    change scaleBot t (logBot ‖(k v).emb a‖) = _
    rw [(k v).isom, logBot, ite_eq_right (v.abv.pos ha).ne']
    rfl
  have eq (q : Cloud H k ht) :
      (q v).val.real L ((k v).emb ∘ (a • T)) =
        t * Real.log (v.abv a) + (q v).val.real L ((k v).emb ∘ T) := by
    have r := (q v).property.rules
    apply WithBot.coe_injective
    rw [WithBot.coe_add, r.coe_real _ ((k v).emb_ne (smul_ne_zero ha hn)),
      r.coe_real _ ((k v).emb_ne hn),
      show (k v).emb ∘ (a • T) = (k v).emb a • ((k v).emb ∘ T) by ext; simp,
      r.val_smul, scalar]
  unfold gain
  simp_rw [eh, eq]
  rw [integral_add (integrable_const _) (integrable_real ..), integral_const, probReal_univ,
    one_smul]
  ring

open scoped NumberField

theorem Climate.arithmetic (h : Climate μ) (L : Layout E X) {T : X → K} (hn : T ≠ 0) :
    ∃ s, 0 ≤ s ∧ HasSum (fun v : Place K => v.weight * gain μ L T v) s := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) T
  let a := algebraMap (𝓞 K) K d.val
  have ha : a ≠ 0 := fun g => nonZeroDivisors.ne_zero d.property (Subtype.ext g)
  have hi (x) : IsIntegral ℤ ((a • T) x) := by
    obtain ⟨z, hz⟩ := hd x
    rw [Algebra.smul_def] at hz
    rw [Pi.smul_apply, smul_eq_mul, ← hz]
    exact z.property
  obtain ⟨s, h0, g⟩ := h.arithmetic_int L (smul_ne_zero ha hn) hi
  let f (v : Place K) := v.weight * Real.log (v.abv a)
  have hf : Function.HasFiniteSupport f :=
    (Place.hasFiniteMulSupport ha).subset (fun v hv (e : v.abv a = 1) => hv (by simp [f, e]))
  refine ⟨s, h0, g.congr' ?_⟩
  filter_upwards [eventually_ge_atTop hf.toFinset] with A hA
  have pf := Place.product_formula a
  change ∑ᶠ v, f v = 0 at pf
  rw [finsum_eq_sum_of_support_subset (f := f) (s := A)
    (fun _ hv => hA (hf.mem_toFinset.mpr hv))] at pf
  dsimp only [f] at pf
  simp only [h.gain_smul L hn ha, mul_add, mul_left_comm _ t,
    Finset.sum_add_distrib, ← Finset.mul_sum, pf, mul_zero, add_zero]

end Cloud

end OAI.NumberTheory.HeckeWeil.T
