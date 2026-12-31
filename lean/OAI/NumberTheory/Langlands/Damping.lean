module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Damping and character differences

API for identifying punctured wave measures from a "symbol" on unitary
characters. Always include the time test in the symbol. Differences
at 1 of the symbol are meant to express integrals of functions with
enough vanishing; higher differences mean more vanishing and hence
more permissive measures.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Damping
open MeasureTheory

def Costs {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) (z : ℂ) : Prop :=
  Integrable f μ ∧ ∫ x, f x ∂μ = z

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}

lemma Costs.congr {f g : X → ℂ} {z} (h : Costs μ f z) (e : f =ᵐ[μ] g) :
    Costs μ g z :=
  ⟨h.1.congr e,(integral_congr_ae e).symm.trans h.2⟩

lemma Costs.sub {f g : X → ℂ} {z w} (h : Costs μ f z) (k : Costs μ g w) :
    Costs μ (f - g) (z - w) :=
  ⟨h.1.sub k.1, (integral_sub h.1 k.1).trans <| congrArg₂ (· - ·) h.2 k.2⟩

lemma costs_map {p : X → Y} (hp : Measurable p) {f : Y → ℂ} (hf : Measurable f)
    (z) : Costs (μ.map p) f z ↔ Costs μ (f ∘ p) z := by
  unfold Costs
  rw [integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable,
    integral_map hp.aemeasurable hf.aestronglyMeasurable]
  rfl

end

variable {X Y : Type*} [TopologicalSpace X] [Monoid X]
  [TopologicalSpace Y] [Monoid Y]

def probe (g : X → ℂ) (χ : X →ₜ* Circle) (n : ℕ) (ψ : X →ₜ* Circle) (x : X) : ℂ :=
  g x * ψ x * ((χ x : ℂ) - 1) ^ n

def diff (D : (X →ₜ* Circle) → ℂ) (χ : X →ₜ* Circle) : ℕ → (X →ₜ* Circle) → ℂ
  | 0 => D
  | n+1 => fun ψ => diff D χ n (ψ * χ) - diff D χ n ψ

lemma probe_succ (g : X → ℂ) (χ : X →ₜ* Circle) (n : ℕ) (ψ : X →ₜ* Circle) :
    probe g χ (n+1) ψ = probe g χ n (ψ * χ) - probe g χ n ψ := by
  funext x
  change _ = g x * ↑(ψ x * χ x) * _ - _
  simp [probe, pow_succ]; ring

lemma continuous_probe {g : X → ℂ} (hg : Continuous g)
    (χ : X →ₜ* Circle) (n) (ψ : X →ₜ* Circle) :
    Continuous (probe g χ n ψ) := by unfold probe; fun_prop

lemma diff_comp (D : (X →ₜ* Circle) → ℂ) (p : X →ₜ* Y)
    (χ : Y →ₜ* Circle) (n) (ψ : Y →ₜ* Circle) :
    diff (fun η => D (η.comp p)) χ n ψ = diff D (χ.comp p) n (ψ.comp p) := by
  induction n generalizing ψ with
  | zero => rfl
  | succ n ih =>
    simp only [diff,ih]
    rfl

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- Ratio between symbol differences and integrals: all integrals in
the probe formula exist and equal the corresponding differences. -/
def Symbol (μ : Measure X) (g : X → ℂ) (D : (X →ₜ* Circle) → ℂ) (n : ℕ) : Prop :=
  ∀ χ ψ, Costs μ (probe g χ n ψ) (diff D χ n ψ)

namespace Symbol

variable {μ : Measure X} {g : X → ℂ} {D : (X →ₜ* Circle) → ℂ} {n : ℕ}

lemma higher (h : Symbol μ g D n) {m : ℕ} (l : n ≤ m) : Symbol μ g D m := by
  induction m, l using Nat.le_induction with
  | base => exact h
  | succ m l ih =>
    intro χ ψ
    rw [probe_succ,diff]
    exact (ih χ _).sub (ih χ _)

/-- Single-difference anchor gives all first differences. -/
lemma one (h : ∀ χ, Costs μ (fun x => g x * ((χ x : ℂ) - 1)) (D χ - D 1)) :
    Symbol μ g D 1 := by
  intro χ ψ
  have k := (h (ψ*χ)).sub (h ψ)
  rw [sub_sub_sub_cancel_right] at k
  refine k.congr (ae_of_all _ fun x => ?_)
  change g x * (↑(ψ x * χ x) - 1) - _ = _
  simp [probe]
  ring

lemma map [BorelSpace X] [BorelSpace Y] (p : X →ₜ* Y)
    {g : Y → ℂ} (hg : Continuous g)
    (h : Symbol μ (g ∘ p) D n) :
    Symbol (μ.map p) g (fun χ => D (χ.comp p)) n := by
  intro χ ψ
  rw [costs_map (map_continuous p).measurable (continuous_probe hg χ n ψ).measurable,diff_comp]
  exact h (χ.comp p) (ψ.comp p)

open Filter

/-- Combine symbols modulo a constant (local finiteness for each probe). -/
lemma sum {ι : Type*} [Countable ι] {m : ι → Measure X}
    {d : ι → (X →ₜ* Circle) → ℂ} (hn : n ≠ 0) (h : ∀ i, Symbol (m i) g (d i) n)
    (loc : ∀ χ ψ, ∀ᶠ i in cofinite, probe g χ n ψ =ᵐ[m i] 0)
    (c : ℂ) (hd : ∀ ψ, HasSum (fun i => d i ψ) (D ψ - c)) :
    Symbol (Measure.sum m) g D n := by
  intro χ ψ
  have int : Integrable (probe g χ n ψ) (Measure.sum m) := by
    apply integrable_sum_measure fun i => (h i χ ψ).1
    apply summable_of_hasFiniteSupport
    change ∀ᶠ i in cofinite, ∫ x, ‖probe g χ n ψ x‖ ∂m i = 0
    filter_upwards [loc χ ψ] with i e
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [e] with x he
    simp [he]
  have total (k : ℕ) (hk : k ≠ 0) (η) : HasSum (fun i => diff (d i) χ k η) (diff D χ k η) := by
    induction k generalizing η with
    | zero => exact (hk rfl).elim
    | succ k ih =>
      by_cases hk : k = 0
      · subst k
        simpa [diff] using (hd (η * χ)).sub (hd η)
      · exact (ih hk (η * χ)).sub (ih hk η)
  refine ⟨int, ?_⟩
  rw [integral_sum_measure int, ← (total n hn ψ).tsum_eq]
  exact tsum_congr fun i => (h i χ ψ).2

lemma puncture (hn : n ≠ 0) (h : Symbol μ g D n) :
    Symbol (μ.restrict {1}ᶜ) g D n := by
  intro χ ψ
  refine ⟨(h χ ψ).1.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (h χ ψ).2
  · simp [probe, hn]

end Symbol

omit [MeasurableSpace X] in
/-- Computing a symbol's differences via a distribution.
Avoids binomial expansion. -/
lemma diff_probe (g : X → ℂ)
    (P : (X → ℂ) → Prop) (L : (X → ℂ) → ℂ)
    (sub : ∀ {f h}, P f → P h → P (f - h) ∧ L (f - h) = L f - L h)
    (mem : ∀ ψ : X →ₜ* Circle, P (fun x => g x * ψ x))
    (χ : X →ₜ* Circle) (n) (ψ : X →ₜ* Circle) :
    P (probe g χ n ψ) ∧
    diff (fun η => L (fun x => g x * η x)) χ n ψ = L (probe g χ n ψ) := by
  induction n generalizing ψ with
  | zero =>
    simp only [diff]
    unfold probe
    simp [mem]
  | succ n ih =>
    rw [probe_succ]
    simp only [diff,(ih (ψ*χ)).2,(ih ψ).2]
    exact (sub (ih _).1 (ih _).1).imp id Eq.symm

open Filter Topology

/-- On increasing regions, a scalar-renormalized integral tends to
the distribution value. -/
def Cutoff (μ : Measure X) (s : ℕ → Set X) (g : X → ℂ)
    (D : (X →ₜ* Circle) → ℂ) : Prop :=
  (∀ k (χ : X →ₜ* Circle), IntegrableOn (fun x => g x * χ x) (s k) μ) ∧
    ∃ c : ℕ → ℂ, ∀ χ : X →ₜ* Circle, Tendsto (fun k => (∫ x in s k, g x * (χ x : ℂ) ∂μ) - c k)
      atTop (𝓝 (D χ))

namespace Cutoff
variable {μ : Measure X} {s : ℕ → Set X} {g : X → ℂ} {D : (X →ₜ* Circle) → ℂ}

lemma int (h : Cutoff μ s g D) k χ n ψ :
    IntegrableOn (probe g χ n ψ) (s k) μ := by
  induction n generalizing ψ with
  | zero =>
    unfold probe
    simpa using h.1 k ψ
  | succ n ih =>
    rw [probe_succ]
    exact (ih _).sub (ih _)

lemma tendsto (h : Cutoff μ s g D) χ {n : ℕ} (hn : n ≠ 0) ψ :
    Tendsto (fun k => ∫ x in s k, probe g χ n ψ x ∂μ) atTop (𝓝 (diff D χ n ψ)) := by
  induction n generalizing ψ with
  | zero => exact (hn rfl).elim
  | succ n ih =>
    simp_rw [probe_succ, diff, integral_sub' (h.int ..) (h.int ..)]
    by_cases en : n = 0
    · subst n
      obtain ⟨c, hc⟩ := h.2
      simpa [probe,diff] using (hc (ψ*χ)).sub (hc ψ)
    · exact (ih en _).sub (ih en _)

open scoped ComplexConjugate

omit [MeasurableSpace X] in
private lemma nonpos (w : X → ℝ) (χ : X →ₜ* Circle) (x : X) :
    probe (fun a => w a) χ 2 χ⁻¹ x = -((w x * ‖(χ x : ℂ) - 1‖ ^ 2 : ℝ) : ℂ) := by
  unfold probe
  have :
      (↑((χ x)⁻¹) : ℂ) * ((χ x : ℂ) - 1) = -conj ((χ x : ℂ) - 1) := by
    rw [mul_sub, ← Circle.coe_mul]
    rw [Circle.coe_inv_eq_conj]; simp
  change (w x : ℂ) * ↑((χ x)⁻¹) * _ = _
  rw [pow_two,mul_assoc,← mul_assoc (↑((χ x)⁻¹) : ℂ), this]
  rw [← Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
  ring

/-- Remove the cutoffs at second difference, using scalar-renormalized
limits also at a majorizing input. -/
lemma symbol (h : Cutoff μ s g D) [BorelSpace X] (cg : Continuous g)
    (hs : ∀ k, MeasurableSet (s k)) (mo : Monotone s) (covers : ∀ᵐ x ∂μ, x ∈ ⋃ k, s k)
    {w : X → ℝ} {E : (X →ₜ* Circle) → ℂ}
    (major : ∀ x, ‖g x‖ ≤ w x) (k : Cutoff μ s (fun x => w x) E) : Symbol μ g D 2 := by
  intro χ ψ
  let f := probe g χ 2 ψ
  let p := probe (fun x => w x) χ 2 χ⁻¹
  have dom (x : X) : ‖f x‖ ≤ -(p x).re := by
    unfold p
    rw [nonpos, Complex.neg_re,Complex.ofReal_re]
    simpa [f,probe] using
      mul_le_mul_of_nonneg_right (major x) (sq_nonneg ‖(χ x : ℂ) - 1‖)
  have ne : (2 : ℕ) ≠ 0 := by decide
  obtain ⟨b,bnd⟩ := (Complex.continuous_re.continuousAt.tendsto.comp
    (k.tendsto χ ne χ⁻¹)).neg.bddAbove_range
  have e := Measure.restrict_eq_self_of_ae_mem covers
  have hf : Integrable f μ := by
    refine ⟨(continuous_probe cg _ _ _).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [← e,setLIntegral_iUnion_of_directed _ mo.directed_le]
    refine lt_of_le_of_lt (iSup_le (a := ENNReal.ofReal b) fun n => ?_) ENNReal.ofReal_lt_top
    have ip : IntegrableOn p (s n) μ := k.int ..
    have i : IntegrableOn f (s n) μ := h.int ..
    rw [← ofReal_integral_norm_eq_lintegral_enorm i]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∫ x in s n, -RCLike.re (p x) ∂μ :=
        integral_mono i.norm (ip.re.neg) dom
      _ = -(∫ x in s n, p x ∂μ).re := by rw [integral_neg,integral_re ip]; rfl
      _ ≤ b := bnd (Set.mem_range_self n)
  have t := tendsto_setIntegral_of_monotone hs mo hf.integrableOn
  rw [e] at t
  exact ⟨hf,tendsto_nhds_unique t (h.tendsto χ ne ψ)⟩

end Cutoff
end OAI.NumberTheory.Langlands.Damping
