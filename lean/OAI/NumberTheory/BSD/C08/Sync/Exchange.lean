module

public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Conditional pivot in an exchangeable array

We take the law `extra μ ω` of adjoining a new vertex 0, given `ω`
on the remaining vertices. We need to build statistics using this kernel
which are equivariant not only for permutations but also when restricting
to arbitrary infinite subarrays. Crucially, a.s., this conditional law
itself restricts to the corresponding conditional law given only the
infinite subarray (`Exchangeable.natural`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split.Sync
open MeasureTheory ProbabilityTheory Filter

abbrev Arr (K : Type*) := ℕ × ℕ → K

def restrict {K : Type*} (σ : ℕ ↪ ℕ) (ω : Arr K) : Arr K :=
  fun ij => ω (σ ij.1, σ ij.2)

variable {K : Type*} [MeasurableSpace K]

@[fun_prop] theorem measurable_restrict (σ : ℕ ↪ ℕ) :
    Measurable (restrict (K := K) σ) := by
  unfold restrict
  fun_prop

def succ : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

def lift (σ : ℕ ↪ ℕ) : ℕ ↪ ℕ where
  toFun n := Nat.casesOn n 0 fun i => (σ i).succ
  inj' := by
    rintro (_ | i) (_ | j)
    · exact id
    · intro h; cases h
    · intro h; cases h
    · exact fun h => congrArg _ (σ.injective (Nat.succ.inj h))

def Exchangeable (μ : Measure (Arr K)) : Prop :=
  ∀ σ : ℕ ↪ ℕ, MeasurePreserving (restrict σ) μ μ

variable [StandardBorelSpace K] [Nonempty K]
variable (μ : Measure (Arr K)) [IsProbabilityMeasure μ]

def extra : Kernel (Arr K) (Arr K) :=
  condDistrib id (restrict succ) μ

instance : IsMarkovKernel (extra μ) := by unfold extra; infer_instance

namespace Exchangeable
variable {μ} (h : Exchangeable μ)
include h

theorem stationary : extra μ ∘ₘ μ = μ := by
  have q := condDistrib_comp_map (μ := μ) (measurable_restrict succ).aemeasurable aemeasurable_id
  rw [(h succ).map_eq, Measure.map_id] at q
  exact q

theorem extra_ae {p : Arr K → Prop} (hp : ∀ᵐ ω ∂μ, p ω) :
    ∀ᵐ ω ∂μ, ∀ᵐ v ∂extra μ ω, p v := by
  apply Measure.ae_ae_of_ae_comp
  rwa [h.stationary]

theorem joint : μ ⊗ₘ extra μ = μ.map (fun v => (restrict succ v, v)) := by
  have e := compProd_map_condDistrib (μ := μ) (X := restrict succ)
    (mβ := inferInstance) (measurable_restrict succ).aemeasurable aemeasurable_id
  rw [(h succ).map_eq] at e
  exact e

theorem above : ∀ᵐ ω ∂μ, ∀ᵐ v ∂extra μ ω, restrict succ v = ω := by
  apply Measure.ae_ae_of_ae_compProd (p := fun x => restrict succ x.2 = x.1)
  rw [h.joint, ae_map_iff]
  · exact ae_of_all _ fun _ => rfl
  · exact ((measurable_restrict _).prodMk measurable_id).aemeasurable
  · exact measurableSet_eq_fun ((measurable_restrict _).comp measurable_snd) measurable_fst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_extra {F : Arr K → E} (hF : Integrable F μ) :
    ∫ ω, (∫ v, F v ∂extra μ ω) ∂μ = ∫ v, F v ∂μ := by
  have hi : Integrable (fun x => F x.2) (μ ⊗ₘ extra μ) := by
    rw [h.joint]
    exact hF.comp_snd_map_prodMk (measurable_restrict succ).aemeasurable
  refine (Measure.integral_compProd hi).symm.trans ?_
  rw [h.joint] at hi ⊢
  exact integral_map (by fun_prop) hi.1

omit [StandardBorelSpace K] [Nonempty K] [IsProbabilityMeasure μ] in
theorem integral_restrict (σ : ℕ ↪ ℕ) {F : Arr K → E}
    (hF : StronglyMeasurable F) :
    ∫ ω, F (restrict σ ω) ∂μ = ∫ ω, F ω ∂μ := by
  have e := integral_map (μ := μ) (measurable_restrict σ).aemeasurable
    hF.aestronglyMeasurable
  rw [(h σ).map_eq] at e
  exact e.symm

omit h
variable {s : Set (Arr K)}
private def p (μ : Measure (Arr K)) [IsProbabilityMeasure μ] (s : Set (Arr K)) (ω : Arr K) :=
  (extra μ ω).real s

private theorem meas_p (ms : MeasurableSet s) : Measurable (p μ s) :=
  ((extra μ).measurable_coe ms).ennreal_toReal

private theorem bounded_p (ω : Arr K) : ‖p μ s ω‖ ≤ 1 := by
  rw [p, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private theorem int_p (ms : MeasurableSet s) : Integrable (p μ s) μ :=
  Integrable.of_bound (meas_p ms).aestronglyMeasurable 1 (ae_of_all _ bounded_p)

include h

private theorem test_p (ms : MeasurableSet s) {g : Arr K → ℝ} (hg : Integrable g μ) :
    ∫ ω, p μ s ω * g ω ∂μ = ∫ v, s.indicator (fun v => g (restrict succ v)) v ∂μ := by
  have ig : Integrable (fun v => g (restrict succ v)) μ :=
    (h succ).integrable_comp_of_integrable hg
  rw [← h.integral_extra (ig.indicator ms)]
  refine integral_congr_ae ?_
  filter_upwards [h.above] with ω ha
  calc _ = ∫ v, s.indicator (fun _ => g ω) v ∂extra μ ω := by
           rw [integral_indicator ms, setIntegral_const]; rfl
       _ = _ := by
          apply integral_congr_ae
          filter_upwards [ha] with v hv
          simp [Set.indicator, hv]

private theorem cross (σ : ℕ ↪ ℕ) (ms : MeasurableSet s) :
    ∫ ω, p μ (restrict (lift σ) ⁻¹' s) ω * p μ s (restrict σ ω) ∂μ
    = ∫ ω, p μ s ω * p μ s ω ∂μ := by
  have mt := ms.preimage (measurable_restrict (lift σ))
  have ig : Integrable (fun ω => p μ s (restrict σ ω)) μ :=
    (h σ).integrable_comp_of_integrable (int_p ms)
  rw [h.test_p mt ig, h.test_p ms (int_p ms)]
  refine Eq.trans ?_ (h.integral_restrict (lift σ) ?_)
  · apply integral_congr_ae
    apply ae_of_all
    intro v
    simp [Set.indicator]
    rfl
  · exact (((meas_p ms).comp (measurable_restrict succ)).indicator ms).stronglyMeasurable

private def energy (μ : Measure (Arr K)) [IsProbabilityMeasure μ] (s : Set (Arr K)) :=
  ∫ ω, p μ s ω * p μ s ω ∂μ

/-- Energy difference is a square. -/
private theorem energy_le (σ : ℕ ↪ ℕ) (ms : MeasurableSet s) :
    let t := restrict (lift σ) ⁻¹' s
    energy μ s ≤ energy μ t ∧
    (energy μ t ≤ energy μ s → ∀ᵐ ω ∂μ, p μ t ω = p μ s (restrict σ ω)) := by
  intro t
  let a := p μ t
  let b ω := p μ s (restrict σ ω)
  have mt : MeasurableSet t := ms.preimage (measurable_restrict _)
  have ia : Integrable a μ := int_p mt
  have ib : Integrable b μ := (h σ).integrable_comp_of_integrable (int_p ms)
  have aa : Integrable (fun ω => a ω * a ω) μ :=
    ia.bdd_mul ia.1 (ae_of_all _ bounded_p)
  have ab : Integrable (fun ω => a ω * b ω) μ :=
    ib.bdd_mul ia.1 (ae_of_all _ bounded_p)
  have bb : Integrable (fun ω => b ω * b ω) μ :=
    ib.bdd_mul ib.1 (ae_of_all _ fun _ => bounded_p _)
  let d ω := (a ω - b ω)^2
  have formula : d = fun ω => a ω * a ω - a ω * b ω - a ω * b ω + b ω * b ω := by
    funext ω; dsimp [d]; ring
  have ed : ∫ ω, d ω ∂μ = energy μ t - energy μ s := by
    have hab : ∫ ω, a ω * b ω ∂μ = energy μ s := h.cross σ ms
    have hbb : ∫ ω, b ω * b ω ∂μ = energy μ s :=
      h.integral_restrict σ ((meas_p ms).mul (meas_p ms)).stronglyMeasurable
    rw [formula, integral_add, integral_sub, integral_sub aa ab, hab, hbb, sub_add_cancel]
    · rfl
    · exact aa.sub ab
    · exact ab
    · exact (aa.sub ab).sub ab
    · exact bb
  have nn (ω) : 0 ≤ d ω := sq_nonneg _
  have le := sub_nonneg.mp (ed ▸ integral_nonneg (μ := μ) nn)
  refine ⟨le, fun hr => ?_⟩
  have di : Integrable d μ := formula.symm ▸ (((aa.sub ab).sub ab).add bb)
  have dz := (integral_eq_zero_iff_of_nonneg nn di).mp
    (ed.trans (sub_eq_zero.mpr (le_antisymm hr le)))
  filter_upwards [dz] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

omit h
open MeasurableSpace in
private theorem ae_ext {X Y : Type*} [MeasurableSpace X] [m : MeasurableSpace Y]
    [CountablyGenerated Y] (ν : Measure X) (f g : X → Measure Y)
    (fi : ∀ x, IsFiniteMeasure (f x))
    (he : ∀ s, MeasurableSet s → ∀ᵐ x ∂ν, f x s = g x s) :
    ∀ᵐ x ∂ν, f x = g x := by
  let A := generateSetAlgebra (countableGeneratingSet Y)
  have hA : generateFrom A = m :=
    generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet
  have cA : A.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have piA : IsPiSystem A := by
    intro s hs t ht _
    exact isSetAlgebra_generateSetAlgebra.inter_mem hs ht
  have e : ∀ᵐ x ∂ν, ∀ s ∈ A, f x s = g x s := by
    rw [ae_ball_iff cA]
    intro s hs
    apply he
    rw [← hA]
    exact measurableSet_generateFrom hs
  filter_upwards [e, he _ MeasurableSet.univ] with x hx hu
  exact ext_of_generate_finite A hA.symm piA hx hu

omit [MeasurableSpace K] [StandardBorelSpace K] [Nonempty K] in
private theorem lift_partial_inverse (σ : ℕ ↪ ℕ) (I : Finset (ℕ × ℕ)) :
    ∃ τ : ℕ ↪ ℕ, ∀ ω : ℕ × ℕ → K,
      I.restrict (restrict (lift σ) (restrict (lift τ) ω)) = I.restrict ω := by
  let J := (I.image Prod.fst ∪ I.image Prod.snd)
  let S := J.image Nat.pred
  obtain ⟨π, hp⟩ := Equiv.Perm.exists_extending_pair
    (σ ∘ Subtype.val) (Subtype.val : S → ℕ)
    (σ.injective.comp Subtype.val_injective) Subtype.val_injective
  let τ := π.toEmbedding
  have q (n) (hn : n ∈ J) : lift τ (lift σ n) = n := by
    cases n with
    | zero => rfl
    | succ n =>
      have hn' : n ∈ S := Finset.mem_image_of_mem Nat.pred hn
      exact congrArg Nat.succ (hp ⟨n, hn'⟩)
  refine ⟨τ, fun ω => ?_⟩
  funext ij
  change ω (lift τ (lift σ ij.val.1), lift τ (lift σ ij.val.2)) = ω ij.val
  rw [q, q]
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ij.property)
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ij.property)

include h

private theorem natural_restrict (σ : ℕ ↪ ℕ) (I : Finset (ℕ × ℕ)) :
    ∀ᵐ ω ∂μ, (extra μ (restrict σ ω)).map I.restrict =
      ((extra μ ω).map (restrict (lift σ))).map I.restrict := by
  apply ae_ext μ
  · intro; infer_instance
  intro s ms
  obtain ⟨τ, ht⟩ := lift_partial_inverse (K := K) σ I
  let u : Set (Arr K) := I.restrict ⁻¹' s
  have mi : Measurable (I.restrict : Arr K → _) := I.measurable_restrict
  have um : MeasurableSet u := ms.preimage mi
  let v := restrict (lift σ) ⁻¹' u
  have hv : energy μ v ≤ energy μ u := by
    have ee : restrict (lift τ) ⁻¹' v = u := by
      ext ω
      change I.restrict (restrict (lift σ) (restrict (lift τ) ω)) ∈ s ↔ _
      rw [ht]
      rfl
    have e : energy μ v ≤ energy μ (restrict (lift τ) ⁻¹' v) :=
      (h.energy_le τ (um.preimage (measurable_restrict _))).1
    rwa [ee] at e
  filter_upwards [(h.energy_le σ um).2 hv] with ω e
  rw [Measure.map_apply mi ms, Measure.map_apply mi ms,
    Measure.map_apply (measurable_restrict _) um]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact e.symm

/-- Conditional law of the extension restricts naturally to every infinite
subarray. We only assert this a.s. for a fixed embedding, not simultaneously
for all embeddings.

Proof: probabilities of corresponding cylinder events satisfy a
second-moment monotonicity under restriction, with equality only when the
conditional probabilities agree. Equality follows from the reverse
inequality: for a cylinder we can choose another embedding undoing
the reindexing where needed.
-/
theorem natural (σ : ℕ ↪ ℕ) :
    ∀ᵐ ω ∂μ, extra μ (restrict σ ω) = (extra μ ω).map (restrict (lift σ)) := by
  filter_upwards [ae_all_iff.mpr (h.natural_restrict σ)] with ω e
  exact IsProjectiveLimit.unique
    (P := fun I => (extra μ (restrict σ ω)).map I.restrict)
    (fun _ => rfl) (fun I => (e I).symm)

end Exchangeable
end OAI.NumberTheory.BSD.C08.Split.Sync
