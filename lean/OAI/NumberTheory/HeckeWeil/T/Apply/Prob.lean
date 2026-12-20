module
public import OAI.NumberTheory.HeckeWeil.T.Cloud.Support
public import OAI.NumberTheory.HeckeWeil.T.Volume.Law
public import OAI.NumberTheory.HeckeWeil.T.System

/-!
# Linear laws from Radon measures
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open MeasureTheory Filter Topology
open scoped Classical

namespace Positive

variable {X : Type*}

/-- Bounded functions. -/
def space (X : Type*) : Submodule ℝ (X → ℝ) where
  carrier := {f | Bounded f}
  zero_mem' := Bounded.const 0
  add_mem' := Bounded.add
  smul_mem' c _ h := (Bounded.const c).mul h

variable [MeasurableSpace X] (μ : Measure X)

/-- Integral before extension. -/
def start : (space X) →ₗ.[ℝ] ℝ where
  domain := {
    carrier := {f | Integrable f.val μ}
    zero_mem' := integrable_zero ..
    add_mem' := fun hf hg => Integrable.add hf hg
    smul_mem' := fun c _ hf => Integrable.smul c hf }
  toFun := {
    toFun f := ∫ x, f.val.val x ∂μ
    map_add' f g := integral_add f.property g.property
    map_smul' c _ := integral_smul c _ }

/-- Positive cone. -/
def cone : PointedCone ℝ (space X) where
  carrier := {f | ∀ᵐ x ∂μ, 0 ≤ f.val x}
  zero_mem' := by rw [Set.mem_ofPred]; exact .of_forall (fun _ => le_refl 0)
  add_mem' := by
    simp only [Set.mem_ofPred]
    exact fun hf hg => (hf.and hg).mono fun _ h => add_nonneg h.1 h.2
  smul_mem' := by
    simp only [Set.mem_ofPred]
    exact fun c _ hf => hf.mono fun _ h => mul_nonneg c.property h

lemma extension [IsFiniteMeasure μ] :
    ∃ a : (X → ℝ) →ₗ[ℝ] ℝ,
      (∀ f, Bounded f → Integrable f μ → a f = ∫ x, f x ∂μ) ∧
      (∀ f, Bounded f → (∀ᵐ x ∂μ, 0 ≤ f x) → 0 ≤ a f) := by
  obtain ⟨g, hg, nn⟩ := riesz_extension (cone μ) (start μ)
    (fun _ h => integral_nonneg_of_ae h) (by
      intro f
      obtain ⟨M, hM⟩ := f.property
      refine ⟨⟨⟨_, Bounded.const M⟩, integrable_const M⟩, ?_⟩
      change ∀ᵐ x ∂μ, 0 ≤ M + f.val x
      exact .of_forall (fun x => by linarith [(abs_le.mp (hM x)).1]))
  obtain ⟨a, rfl⟩ := g.exists_extend
  exact ⟨a, fun f b h => hg ⟨⟨f, b⟩, h⟩, fun f b h => nn ⟨f, b⟩ h⟩

variable [IsFiniteMeasure μ]

lemma integrable {f : X → ℝ} (b : Bounded f) (h : AEStronglyMeasurable f μ) :
    Integrable f μ := by
  obtain ⟨M, hM⟩ := b
  exact Integrable.of_bound h M (.of_forall (fun x => by simpa using hM x))

/-- A choice of average. -/
def avg := (extension μ).choose

lemma avg_eq {f : X → ℝ} (b : Bounded f) (h : AEStronglyMeasurable f μ) :
    avg μ f = ∫ x, f x ∂μ := by
  exact (extension μ).choose_spec.1 _ b (integrable μ b h)

lemma mono {f g : X → ℝ} (bf : Bounded f) (bg : Bounded g)
    (h : ∀ᵐ x ∂μ, f x ≤ g x) : avg μ f ≤ avg μ g := by
  rw [← sub_nonneg, ← map_sub]
  exact (extension μ).choose_spec.2 _ (bg.sub bf) (h.mono (fun _ hx => sub_nonneg.mpr hx))

lemma dct {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (b : ∃ M, ∀ n x, |f n x| ≤ M) (t : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => avg μ (f n)) atTop (𝓝 (avg μ g)) := by
  obtain ⟨M, b⟩ := b
  have bg : Bounded g := ⟨M, fun x => le_of_tendsto' (t x).abs (fun n => b n x)⟩
  rw [avg_eq μ bg (aestronglyMeasurable_of_tendsto_ae _ hf (.of_forall t))]
  simp_rw [show ∀ n, avg μ (f n) = ∫ x, f n x ∂μ from fun n => avg_eq μ ⟨M, b n⟩ (hf n)]
  exact tendsto_integral_of_dominated_convergence _ hf (integrable_const M)
    (fun n => .of_forall (fun x => by simpa using b n x)) (.of_forall t)

end Positive

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

lemma Price.Cyl.measurable {f : Price E C → ℝ} (h : Price.Cyl f) : Measurable f := by
  apply Measurable.mono h _ le_rfl
  have co : Continuous (Price.coords (E := E) (C := C)) := continuous_induced_dom
  exact Measurable.comap_le (Measurable.of_eval
    (fun i => ((continuous_apply i).comp co).measurable))

namespace Law

variable (μ : Measure (Price E C)) [IsProbabilityMeasure μ] [μ.Regular]

/-- Law extending integration. -/
def prob : Law E C where
  support := μ.support
  nonempty := Filter.nonempty_of_mem (support_ae μ)
  avg := Positive.avg μ
  const c := by rw [Positive.avg_eq μ (.const _) aestronglyMeasurable_const]; simp
  mono bf bg h := Positive.mono μ bf bg (mem_of_superset (support_ae μ) h)
  dct hc := Positive.dct μ (fun n => (hc n).measurable.aestronglyMeasurable)

lemma prob_cont {f : Price E C → ℝ} (hf : Continuous f) :
    (prob μ).avg f = ∫ P, f P ∂μ := by
  refine Positive.avg_eq μ ?_ hf.aestronglyMeasurable
  obtain ⟨M, hM⟩ := (isCompact_range hf.abs).bddAbove
  exact ⟨M, fun x => hM ⟨x, rfl⟩⟩

lemma prob_inv {τ : Price E C → Price E C} (ht : Continuous τ) (eq : μ.map τ = μ)
    {f : Price E C → ℝ} (hf : Continuous f) :
    (prob μ).avg (f ∘ τ) = (prob μ).avg f := by
  rw [prob_cont μ (hf.comp ht), prob_cont μ hf]
  simp only [Function.comp_def]
  rw [← integral_map ht.measurable.aemeasurable hf.aestronglyMeasurable, eq]

end Law

lemma Law.matches_prob (μ : Measure (Price Site C)) [IsProbabilityMeasure μ] [μ.Regular] :
    MatchesMeasure (Law.prob μ) μ where
  support := rfl
  avg _ b h := Positive.avg_eq μ b h.aestronglyMeasurable
  score hv _ hs T :=
    have b := Price.bounded_sc C hv hs T
    ⟨b, Positive.integrable μ b (Price.continuous_scReal C hv hs T).aestronglyMeasurable⟩
  vol {R} _ {g} hg r := by
    have b := Price.vol_bnd (C := C) r hg
    refine ⟨b, Positive.integrable μ b ?_⟩
    exact aestronglyMeasurable_of_tendsto_ae _
      (fun n : ℕ => (Price.continuous_net r g n).aestronglyMeasurable)
      (.of_forall fun P => (P.net_lim r hg).comp tendsto_natCast_atTop_atTop)

end OAI.NumberTheory.HeckeWeil.T
