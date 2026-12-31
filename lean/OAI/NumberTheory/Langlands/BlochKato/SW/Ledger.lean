module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Patches
public import OAI.NumberTheory.Langlands.UFrame.SpotMean

/-!
# Ledger integration

`Tight` ordinary fields support all billing operations (including
multiplication by a continuous function of pitch). Their deck value is
the ultralimit of the total integrals. The `along` method implements
the weighting for velocities.

For exceptional pair phases we use `Calm` fields and spot mean directly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory TimeGroup Filter
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1}

lemma Wave.leg_real (W : Wave B) (p i) :
    (W.leg p i).real Set.univ = logPrime p * logPrime p := by
  rw [Wave.leg, legMeasure, measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod]
  simp [(logPrime_pos p).le]

lemma Calm.leg {W : Wave B} {p} {f : ∀ i, W.Ray p i → ℝ} (hf : Calm f) :
    Tendsto (fun i => ∫ z, f i z ∂W.leg p i) W.U.f (𝓝 (W.U.mean (W.leg p) f)) := by
  apply hf.tame.tendsto_mean
  exact ⟨(logPrime p * logPrime p).toNNReal, .of_forall fun i => by
    rw [← W.leg_real p i]; simp [measureReal_def]⟩

namespace Deck

open Analysis.Langlands

section
variable (D : Deck) (C : Reel K) (k : ℕ)

def mass (a : Patch) :=
  match a with
  | .rel => D.span - -D.span
  | .axis _ p => logPrime p

lemma zone_measure (a : Patch) :
    a.μ C k (D.zone a) ≤ ENNReal.ofReal (D.mass a) := by
  cases a
  · let a := Patch.rel
    have h : MeasurePreserving a.y (a.μ C k) volume :=
      preserving_toAdd.comp measurePreserving_fst
    refine le_trans (measure_mono (t := a.y ⁻¹' Set.Icc (-D.span) D.span)
      (fun z hz => abs_le.mp hz.2)) ?_
    exact le_of_eq ((h.measure_preimage measurableSet_Icc.nullMeasurableSet).trans
      Real.volume_Icc)
  · exact le_trans (measure_mono (Set.subset_univ _)) (le_of_eq (phaseMeasure_univ ..))

lemma finite_zone (a : Patch) : IsFiniteMeasure ((a.μ C k).restrict (D.zone a)) :=
  ⟨(Measure.restrict_apply_univ _).trans_lt
    ((D.zone_measure ..).trans_lt ENNReal.ofReal_lt_top)⟩

lemma total_eq (f : (a : Patch) → a.X C k → ℝ) :
    D.total f = (∫ z, f .rel z ∂kappa (C.G k)) +
      ∑ i, ∑ p ∈ D.primes, ∫ z, f (.axis i p) z ∂phaseMeasure (C.G k) p := by
  rw [total, patches, Finset.sum_insert (by simp), Finset.sum_biUnion]
  · congr 1
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_image (by simp [Set.InjOn]))
  · intro i _ j _ ne
    simp [Finset.disjoint_left, ne.symm]

variable {C k} {f g : (a : Patch) → a.X C k → ℝ}

lemma total_single {a} (ha : a ∈ D.patches) (h : ∀ b, b ≠ a → f b = 0) :
    D.total f = ∫ z, f a z ∂a.μ C k :=
  Finset.sum_eq_single_of_mem a ha (fun b _ ne => by simp [h b ne])

lemma total_axis (f : (a : Patch) → a.X C k → ℝ) (i : Bool) :
    D.total (fun a z => a.fee i (a.y z) * f a z) =
      (∫ z, (if i then Age.u z else 1) * f .rel z ∂kappa (C.G k)) +
      ∑ p ∈ D.primes, ∫ z, f (.axis i p) z ∂phaseMeasure (C.G k) p := by
  rw [total_eq, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · congr 1
    simp [Patch.fee]
  · intro j _ ne; simp [Patch.fee, ne]

lemma total_mono (hf : ∀ a, Integrable (f a) (a.μ C k))
    (hg : ∀ a, Integrable (g a) (a.μ C k)) (h : ∀ a z, f a z ≤ g a z) :
    D.total f ≤ D.total g :=
  Finset.sum_le_sum fun _ _ => integral_mono (hf _) (hg _) (h _)

lemma total_nonneg (hf : ∀ a z, 0 ≤ f a z) : 0 ≤ D.total f :=
  Finset.sum_nonneg fun _ _ => integral_nonneg (hf _)

lemma total_add (hf : ∀ a, Integrable (f a) (a.μ C k))
    (hg : ∀ a, Integrable (g a) (a.μ C k)) :
    D.total (fun a z => f a z + g a z) = D.total f + D.total g := by
  simp [total, integral_add (hf _) (hg _), Finset.sum_add_distrib]

lemma total_mul (t : ℝ) (f : (a : Patch) → a.X C k → ℝ) :
    D.total (fun a z => t * f a z) = t * D.total f := by
  simp [total, integral_const_mul, Finset.mul_sum]

lemma total_sum {ι : Type*} (s : Finset ι) {f : ι → (a : Patch) → a.X C k → ℝ}
    (h : ∀ j ∈ s, ∀ a, Integrable (f j a) (a.μ C k)) :
    D.total (fun a z => ∑ j ∈ s, f j a z) = ∑ j ∈ s, D.total (f j) := by
  unfold total
  simp_rw [integral_finsetSum s (fun j hj => h j hj _)]
  rw [Finset.sum_comm]

end

variable {D : Deck} {W : Wave B}

namespace Tight

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] [Zero E] [Zero F]
  {f : W.Air E}

lemma zero : D.Tight (0 : W.Air E) := ⟨fun _ => .const _, fun _ _ _ _ => rfl⟩

lemma congr (hf : D.Tight f) {g : W.Air E} (e : ∀ a i z, f a i z = g a i z) :
    D.Tight g := by
  simpa [show f = g by funext; exact e _ _ _] using hf

lemma zone_indicator (hf : D.Tight f) (a i) :
    (D.zone a).indicator (f a i) = f a i :=
  Set.indicator_eq_self.2 (fun z hz => Classical.byContradiction fun h => hz (hf.off _ _ z h))

lemma comp (hf : D.Tight f) {r : E → F} (hr : Continuous r) (z : r 0 = 0) :
    D.Tight (fun a i x => r (f a i x)) :=
  ⟨fun _ => (hf.calm _).comp hr,
    fun _ _ _ hx => (congrArg r (hf.off _ _ _ hx)).trans z⟩

lemma pair (hf : D.Tight f) {g : W.Air F} (hg : D.Tight g) :
    D.Tight (fun a i x => (f a i x, g a i x)) :=
  ⟨fun _ => (hf.calm _).pair (hg.calm _),
    fun _ _ _ hx => Prod.ext (hf.off _ _ _ hx) (hg.off _ _ _ hx)⟩

lemma indicator (hf : D.Tight f) {s : ∀ a i, Set (W.X a i)}
    (hs : ∀ a i, MeasurableSet (s a i)) :
    D.Tight (fun a i => (s a i).indicator (f a i)) :=
  ⟨fun _ => (hf.calm _).indicator (hs _),
    fun a i z hz => by by_cases z ∈ s a i <;> simp [*, hf.off a i z hz]⟩

lemma zonePitch : D.Tight (W:=W) (fun a _ => (D.zone a).indicator a.y) := by
  refine ⟨fun a => Calm.of_bound (fun _ => (a.measurable_y.indicator
    (D.measurable_zone a)).stronglyMeasurable) D.span ?_,
    fun _ _ _ hz => Set.indicator_of_notMem hz _⟩
  intro i z
  by_cases h : z ∈ D.zone a
  · rw [Set.indicator_of_mem h]
    exact h.2
  · simp [h, D.span_nonneg]

lemma liftPitch (hf : D.Tight f) {r : Patch → ℝ → E → F}
    (hr : ∀ a, Continuous fun p : ℝ × E => r a p.1 p.2)
    (z : ∀ a y, r a y 0 = 0) :
    D.Tight (fun a i x => r a (a.y x) (f a i x)) := by
  refine ⟨fun a => (((zonePitch (D:=D) (W:=W)).calm a).comp₂ (hf.calm a) (hr a)).congr
    (fun i x => ?_), fun _ _ _ hx => by rw [hf.off _ _ _ hx, z]⟩
  by_cases h : x ∈ D.zone a
  · rw [Set.indicator_of_mem h]
  · rw [hf.off _ _ _ h, z, z]

lemma indicator_pitch {s : ∀ a i, Set (W.X a i)} (hs : ∀ a i, MeasurableSet (s a i))
    (hz : ∀ a i, s a i ⊆ D.zone a) {r : ℝ → E} (hr : Continuous r) :
    D.Tight (fun a i => (s a i).indicator (fun x => r (a.y x))) := by
  refine ⟨fun a => ((((zonePitch (D:=D) (W:=W)).calm a).comp hr).indicator (hs a)).congr
    (fun i x => ?_), fun a i x hx => Set.indicator_of_notMem (fun h => hx (hz a i h)) _⟩
  by_cases h : x ∈ s a i
  · simp [h, hz _ _ h]
  · simp [h]

end

section
variable {E : Type} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
  {f g : W.Air E}

lemma add (hf : D.Tight f) (hg : D.Tight g) :
    D.Tight (fun a i z => f a i z + g a i z) :=
  (hf.pair hg).comp continuous_add (add_zero _)

lemma sum {ι : Type*} (s : Finset ι) {f : ι → W.Air E}
    (h : ∀ j ∈ s, D.Tight (f j)) :
    D.Tight (fun a i z => ∑ j ∈ s, f j a i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (zero (D:=D) (W:=W) (E:=E)).congr fun _ _ _ => (Finset.sum_empty).symm
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))

end

lemma integrable {E : Type} [NormedAddCommGroup E] {f : W.Air E}
    (hf : D.Tight f) (a i) :
    Integrable (f a i) (W.μ a i) := by
  have := D.finite_zone B.C (W.k i) a
  have h := (integrable_indicator_iff (D.measurable_zone a)).mpr
    ((hf.calm a).integrable i (μ:= (W.μ a i).restrict (D.zone a)))
  simpa [hf.zone_indicator] using h

variable {f g : W.Air ℝ}

lemma mul_left (hf : D.Tight f) (c : ℝ) :
    D.Tight (fun a i z => c * f a i z) :=
  hf.comp (continuous_const.mul continuous_id') (mul_zero c)

lemma along (hf : D.Tight f) (j) : D.Tight (SW.along j f) :=
  hf.liftPitch (r := fun a y c => a.fee j y * c)
    (fun _ => by fun_prop) (fun _ _ => mul_zero _)

lemma value (hf : D.Tight f) : Tendsto (D.due f) W.U.f (𝓝 (D.value f)) := by
  let m a i := (W.μ a i).restrict (D.zone a)
  have hm (a) : W.U.Thick (m a) :=
    ⟨(D.mass a).toNNReal, .of_forall fun i =>
      (Measure.restrict_apply_univ _).trans_le (D.zone_measure ..)⟩
  have h : Tendsto (D.due f) W.U.f
      (𝓝 (∑ a ∈ D.patches, W.U.mean (m a) (f a))) := by
    refine tendsto_finsetSum _ fun a _ => ((hf.calm a).tame.tendsto_mean (hm a)).congr
      (fun i => ?_)
    dsimp only [m]
    rw [← integral_indicator (D.measurable_zone a), hf.zone_indicator]
  rwa [Deck.value, h.limUnder_eq]

lemma value_nonneg (hf : D.Tight f) (h : ∀ a i z, 0 ≤ f a i z) : 0 ≤ D.value f :=
  ge_of_tendsto' hf.value fun _ => D.total_nonneg fun _ => h _ _

lemma value_mono (hf : D.Tight f) (hg : D.Tight g) (h : ∀ a i z, f a i z ≤ g a i z) :
    D.value f ≤ D.value g :=
  le_of_tendsto_of_tendsto' hf.value hg.value fun _ =>
    D.total_mono (fun a => hf.integrable a _) (fun a => hg.integrable a _) (fun _ => h _ _)

lemma value_add (hf : D.Tight f) (hg : D.Tight g) :
    D.value (fun a i z => f a i z + g a i z) = D.value f + D.value g :=
  ((hf.value.add hg.value).congr (fun _ =>
    (D.total_add (fun a => hf.integrable a _) (fun a => hg.integrable a _)).symm)).limUnder_eq

lemma value_mul (hf : D.Tight f) (t : ℝ) :
    D.value (fun a i z => t * f a i z) = t * D.value f :=
  ((hf.value.const_mul t).congr (fun _ => (D.total_mul _ _).symm)).limUnder_eq

lemma value_sum {ι : Type*} (s : Finset ι) {f : ι → W.Air ℝ}
    (h : ∀ j ∈ s, D.Tight (f j)) :
    D.value (fun a i z => ∑ j ∈ s, f j a i z) = ∑ j ∈ s, D.value (f j) :=
  ((tendsto_finsetSum s fun j hj => (h j hj).value).congr (fun _ =>
    (D.total_sum s (fun j hj a => (h j hj).integrable a _)).symm)).limUnder_eq

end Tight
end Deck

end OAI.NumberTheory.Langlands.BlochKato.SW
