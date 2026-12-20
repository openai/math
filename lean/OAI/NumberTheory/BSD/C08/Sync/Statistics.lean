module

public import OAI.NumberTheory.BSD.C08.Sync.Exchange
import Mathlib.Probability.ConditionalProbability

/-!
# Equivariant statistics and pivot kernels

Here equivariance is a.s. with respect to restriction to any infinite
subarray. The extra-vertex kernel allows building new equivariant
statistics by averaging over a pivot vertex. So does the kernel
conditioned on the pivot being "good".
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split.Sync
open MeasureTheory ProbabilityTheory Filter

variable {K E : Type*} [MeasurableSpace K]
variable (μ : Measure (Arr K))

/-- Equivariant vertex flags (an equivariant way to select the good vertices). -/
structure Flags (U : Arr K → Set ℕ) : Prop where
  meas (i : ℕ) : MeasurableSet {ω | i ∈ U ω}
  natural (σ : ℕ ↪ ℕ) : ∀ᵐ ω ∂μ, ∀ i, i ∈ U (restrict σ ω) ↔ σ i ∈ U ω

/-- An equivariant two-vertex statistic. -/
structure Statistic [MeasurableSpace E] (S : Arr K → ℕ → ℕ → E) : Prop where
  meas (i j : ℕ) : Measurable fun ω => S ω i j
  natural (σ : ℕ ↪ ℕ) : ∀ᵐ ω ∂μ, ∀ i j, S (restrict σ ω) i j = S ω (σ i) (σ j)

/-- Kernel giving a new vertex 0. -/
structure Pivot (ν : Kernel (Arr K) (Arr K)) : Prop where
  above : ∀ᵐ ω ∂μ, ∀ᵐ v ∂ν ω, restrict succ v = ω
  transfer {p : Arr K → Prop} (h : ∀ᵐ v ∂μ, p v) :
    ∀ᵐ ω ∂μ, ∀ᵐ v ∂ν ω, p v
  natural (σ : ℕ ↪ ℕ) : ∀ᵐ ω ∂μ, ν (restrict σ ω) = (ν ω).map (restrict (lift σ))

variable {μ} {ν : Kernel (Arr K) (Arr K)}
  {U : Arr K → Set ℕ} {S : Arr K → ℕ → ℕ → E}

namespace Pivot
variable (g : Pivot μ ν)
include g

theorem flags (h : Flags μ U) :
    ∀ᵐ ω ∂μ, ∀ᵐ v ∂ν ω, ∀ i, i ∈ U ω ↔ succ i ∈ U v := by
  filter_upwards [g.above, g.transfer (h.natural succ)] with ω h₁ h₂
  filter_upwards [h₁, h₂] with v hv e
  rwa [hv] at e

variable [MeasurableSpace E]

theorem statistic (h : Statistic μ S) :
    ∀ᵐ ω ∂μ, ∀ᵐ v ∂ν ω, ∀ i j, S ω i j = S v (succ i) (succ j) := by
  filter_upwards [g.above, g.transfer (h.natural succ)] with ω h₁ h₂
  filter_upwards [h₁, h₂] with v hv e
  rwa [hv] at e

theorem average [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
    (f : Arr K → ℕ → ℕ → E)
    (hm : ∀ i j, StronglyMeasurable fun v => f v i j)
    (hn : ∀ σ, ∀ᵐ v ∂μ, ∀ i j, f (restrict (lift σ) v) i j = f v (σ i) (σ j)) :
    Statistic μ (fun ω i j => ∫ v, f v i j ∂ν ω) where
  meas i j := (hm i j).integral_kernel.measurable
  natural σ := by
    filter_upwards [g.natural σ, g.transfer (hn σ)] with ω hω hv i j
    rw [hω, integral_map (measurable_restrict _).aemeasurable (hm i j).aestronglyMeasurable]
    exact integral_congr_ae (hv.mono fun _ e => e i j)
end Pivot

theorem Flags.meas_nonempty (h : Flags μ U) :
    MeasurableSet {ω | (U ω).Nonempty} :=
  MeasurableSet.iUnion (h.meas)
    |>.congr (by ext; simp [Set.Nonempty])

/-- If there is a good vertex, one can already be found in any fixed
infinite list of distinct vertices. -/
theorem Flags.hits [IsProbabilityMeasure μ] (h : Flags μ U)
    (ex : Exchangeable μ) (σ : ℕ ↪ ℕ) :
    ∀ᵐ ω ∂μ, (U ω).Nonempty → ∃ i, σ i ∈ U ω := by
  let s := {ω | (U ω).Nonempty}
  let t := restrict σ ⁻¹' s
  have sub : t ≤ᵐ[μ] s := by
    filter_upwards [h.natural σ] with ω e
    rintro ⟨i, hi⟩
    exact ⟨_, (e i).mp hi⟩
  have eq := ae_eq_of_ae_subset_of_measure_ge sub
    ((ex σ).measure_preimage h.meas_nonempty.nullMeasurableSet).ge
    (h.meas_nonempty.preimage (measurable_restrict _)).nullMeasurableSet
    (measure_ne_top _ _)
  filter_upwards [eq.symm.le, h.natural σ] with ω le e hu
  obtain ⟨i, hi⟩ := le hu
  exact ⟨_, (e i).mp hi⟩

section condition
variable {X : Type*} [MeasurableSpace X] {s : Set X}

open Classical in
private def accept (s : Set X) (ρ : Measure X) : Measure X :=
  if ρ s = 0 then ρ else cond ρ s

private theorem accept_prob (ρ : Measure X) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (accept s ρ) := by
  unfold accept
  split
  · infer_instance
  · exact cond_isProbabilityMeasure ‹_›

private theorem accept_le (s : Set X) (ρ : Measure X) :
    ae (accept s ρ) ≤ ae ρ := by
  unfold accept
  split
  · exact le_rfl
  · exact cond_absolutelyContinuous.ae_le

open Classical in
private theorem accept_meas (ms : MeasurableSet s) : Measurable (accept s) := by
  have main : Measurable fun ρ : Measure X => cond ρ s := by
    apply Measure.measurable_of_measurable_coe
    intro t mt
    simp_rw [cond_apply' mt]
    exact (Measure.measurable_coe ms).inv.mul (Measure.measurable_coe (ms.inter mt))
  exact Measurable.ite (measurableSet_eq_fun (Measure.measurable_coe ms) measurable_const)
    measurable_id main

private theorem accept_map (ρ : Measure X) {f : X → X} (mf : Measurable f)
    (ms : MeasurableSet s) (hs : f ⁻¹' s =ᵐ[ρ] s) :
    accept s (ρ.map f) = (accept s ρ).map f := by
  have p : ρ.map f s = ρ s := (Measure.map_apply mf ms).trans (measure_congr hs)
  unfold accept
  rw [p]
  split
  · rfl
  ext t mt
  rw [Measure.map_apply mf mt, cond_apply' mt, p, Measure.map_apply mf (ms.inter mt),
    cond_apply' (mt.preimage mf), Set.preimage_inter]
  exact congrArg _ (measure_congr (hs.inter (EventuallyEq.refl ..)))

end condition

variable [StandardBorelSpace K] [Nonempty K] [IsProbabilityMeasure μ]

theorem Exchangeable.pivot (ex : Exchangeable μ) : Pivot μ (extra μ) :=
  ⟨ex.above, ex.extra_ae, ex.natural⟩

namespace Flags
variable (h : Flags μ U) (ex : Exchangeable μ)
include h ex

private theorem good_invariant (σ : ℕ ↪ ℕ) :
    let s := {ω | 0 ∈ U ω}
    ∀ᵐ ω ∂μ, restrict (lift σ) ⁻¹' s =ᵐ[extra μ ω] s := by
  intro s
  filter_upwards [ex.extra_ae (h.natural (lift σ))] with ω hω
  exact hω.mono fun v e => propext (e 0)

/-- Positivity of the conditional probability that a new vertex is good,
when already hosting a good vertex. -/
private theorem positive :
    ∀ᵐ ω ∂μ, (U ω).Nonempty → extra μ ω {v | 0 ∈ U v} ≠ 0 := by
  let s := {v | 0 ∈ U v}
  have ms : MeasurableSet s := h.meas 0
  let p ω := extra μ ω s
  have mp : Measurable p := (extra μ).measurable_coe ms
  have invariant (σ : ℕ ↪ ℕ) : ∀ᵐ ω ∂μ, p (restrict σ ω) = p ω := by
    filter_upwards [ex.natural σ, h.good_invariant ex σ] with ω hn hg
    unfold p
    rw [hn, Measure.map_apply (measurable_restrict _) ms]
    exact measure_congr hg
  have new : ∀ᵐ v ∂μ, v ∈ s → p (restrict succ v) ≠ 0 := by
    have me := measurableSet_eq_fun (mp.comp (measurable_restrict succ))
      (measurable_const (a := 0))
    rw [← ex.stationary]
    apply (Measure.ae_comp_iff (ms.imp me.compl)).mpr
    filter_upwards [ex.above] with ω hω
    by_cases ho : p ω = 0
    · have q : ∀ᵐ v ∂extra μ ω, v ∉ s := ae_iff.mpr (by simpa using ho)
      exact q.mono fun v hv hm => (hv hm).elim
    · exact hω.mono fun v hv _ => show p (restrict succ v) ≠ 0 from hv.symm ▸ ho
  have zero : ∀ᵐ ω ∂μ, ω ∈ s → p ω ≠ 0 := by
    filter_upwards [invariant succ, new] with ω e n
    rwa [e] at n
  have at_i (i : ℕ) : ∀ᵐ ω ∂μ, i ∈ U ω → p ω ≠ 0 := by
    let σ := (Equiv.swap 0 i).toEmbedding
    have e : σ 0 = i := Equiv.swap_apply_left ..
    filter_upwards [(ex σ).quasiMeasurePreserving.ae zero, h.natural σ, invariant σ]
      with ω q hn ep hi
    rw [← ep]
    exact q ((hn 0).mpr (e.symm ▸ hi))
  filter_upwards [ae_all_iff.mpr at_i] with ω q
  rintro ⟨i, hi⟩
  exact q i hi

/-- A pivot that is good whenever we already have a good vertex.
We sample from the extra-vertex kernel, conditioning on the new vertex
being good (falling back to the unconditioned kernel if this has
probability zero). -/
theorem good_pivot : ∃ ν : Kernel (Arr K) (Arr K),
    Pivot μ ν ∧ IsMarkovKernel ν ∧
      (∀ᵐ ω ∂μ, ∀ᵐ v ∂ν ω, (U ω).Nonempty → 0 ∈ U v) := by
  let s := {v | 0 ∈ U v}
  have ms : MeasurableSet s := h.meas 0
  let ν : Kernel (Arr K) (Arr K) :=
    ⟨fun ω => accept s (extra μ ω), (accept_meas ms).comp (extra μ).measurable⟩
  have le (ω) : ae (ν ω) ≤ ae (extra μ ω) := accept_le ..
  refine ⟨ν, ⟨?_, ?_, ?_⟩, ⟨fun ω => accept_prob _⟩, ?_⟩
  · exact ex.above.mono fun ω q => le ω q
  · exact fun hp => (ex.extra_ae hp).mono fun ω q => le ω q
  · intro σ
    filter_upwards [ex.natural σ, h.good_invariant ex σ] with ω hn hg
    exact (congrArg (accept s) hn).trans (accept_map _ (measurable_restrict _) ms hg)
  · filter_upwards [h.positive ex] with ω pos
    by_cases hu : (U ω).Nonempty
    · have eq : ν ω = cond (extra μ ω) s := ite_eq_right (pos hu)
      rw [eq]
      exact (ae_cond_mem ms).mono fun _ hv _ => hv
    · exact ae_of_all _ fun _ hm => (hu hm).elim

end Flags
end OAI.NumberTheory.BSD.C08.Split.Sync
