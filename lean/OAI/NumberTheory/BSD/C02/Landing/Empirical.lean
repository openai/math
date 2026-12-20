module

public import OAI.NumberTheory.BSD.C02.Landing.Pitch
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Two ways to read the score statistics

* Existence of a limiting empirical law by compactness.
* Any positive normalized additive functional on pitches, monotone for the
  eventual order and invariant under all internal row
  permutations, computes the limiting first moment. This will compute
  valuations on row spaces, without a large-separation limit of the pressure.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Landing
open Filter MeasureTheory
open scoped Topology BigOperators

universe u v
variable {I : Type u} {A : Row I}

/-- `μ` is the limiting distribution of scores when reading a column uniformly. -/
structure Empirical (l : Filter I) (p : Pitch A) (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  int {f : ℝ → ℝ} : Continuous f → Integrable f μ
  tends {f : ℝ → ℝ} : Continuous f →
    Tendsto (fun i => 𝔼 j, f (p i j)) l (𝓝 (∫ x, f x ∂μ))

theorem exists_empirical (u : Ultrafilter I) (p : Pitch A) : ∃ μ, Empirical u p μ := by
  obtain ⟨C,hC⟩ := p.bdd
  let X := Set.Icc (-C) C
  let g (i : I) (j : A i) : X := ⟨p i j, abs_le.mp (hC i j)⟩
  let m (i : I) : ProbabilityMeasure X :=
    ⟨(Fintype.card (A i) : ENNReal)⁻¹ • (∑ j, Measure.dirac (g i j)), by
      constructor
      simp [Measure.finsetSum_apply, ENNReal.inv_mul_cancel]⟩
  obtain ⟨ν,-,hν⟩ := isCompact_univ.ultrafilter_le_nhds' (u.map m) Filter.univ_mem
  change Tendsto m u (𝓝 ν) at hν
  have hm := continuous_subtype_val (p := fun x => x ∈ X)
  refine ⟨(ν : Measure X).map Subtype.val, inferInstance,
    fun {f} hf => ?_, fun {f} hf => ?_⟩
  · exact (integrable_map_measure hf.aestronglyMeasurable hm.measurable.aemeasurable).mpr
      ((hf.comp hm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  · rw [integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]
    apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν
      (BoundedContinuousFunction.mkOfCompact ⟨_, hf.comp hm⟩)).congr
    intro i
    change (∫ x : X, f x ∂(_ • ∑ j, Measure.dirac (g i j))) = _
    rw [integral_smul_measure, integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]
    simp [g, Finset.expect_eq_sum_div_card, div_eq_inv_mul]

variable {J : Type v} {l : Filter I} {m : Filter J} {p : Pitch A} {μ : Measure ℝ}

def Pitch.retime (p : Pitch A) (τ : J → I) : Pitch (fun j => A (τ j)) :=
  ⟨fun j => p (τ j), p.bdd.imp fun _ h _ => h _⟩

theorem Empirical.retime {τ : J → I} (h : Empirical l p μ) (hτ : Tendsto τ m l) :
    Empirical m (p.retime τ) μ :=
  ⟨h.prob, h.int, fun hf => (h.tends hf).comp hτ⟩

theorem Empirical.map {g : ℝ → ℝ} {q : Pitch A} (h : Empirical l p μ)
    (hg : Continuous g) (hq : ∀ i j, q i j = g (p i j)) :
    Empirical l q (μ.map g) := by
  have := h.prob
  refine ⟨(Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr inferInstance,
    fun {f} hf => (integrable_map_measure hf.aestronglyMeasurable
      hg.measurable.aemeasurable).mpr (h.int (hf.comp hg)), fun {f} hf => ?_⟩
  simp only [integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable, hq]
  exact h.tends (hf.comp hg)

theorem Empirical.smul (h : Empirical l p μ) (t : ℝ) :
    Empirical l (t • p) (μ.map (t * ·)) :=
  h.map (continuous_const.mul continuous_id) (fun _ _ => rfl)

private theorem spread {X : Type} [Fintype X] (f : X → ℝ) {b : ℝ}
    (h : ∀ j k, f j - f k ≤ b) :
    ∃ e : Equiv.Perm X, ∀ j k, (f j + f (e j)) - (f k + f (e k)) ≤ b := by
  let d := (Fintype.equivFin X).symm
  let a := (Tuple.sort (f ∘ d)).trans d
  have hm {i j} : i ≤ j → f (a i) ≤ f (a j) := fun hij => Tuple.monotone_sort (f ∘ d) hij
  refine ⟨a.symm.trans (Fin.revPerm.trans a), fun j k => ?_⟩
  obtain ⟨j,rfl⟩ := a.surjective j
  obtain ⟨k,rfl⟩ := a.surjective k
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Fin.revPerm_apply]
  rcases le_total j k with hj|hj
  · linarith only [hm hj, h (a j.rev) (a k.rev)]
  · linarith only [hm (Fin.rev_le_rev.mpr hj), h (a j) (a k)]

/-- Positive, normalized, permutation invariant additive character. -/
structure Pitch.Trace (l : Filter I) (L : Pitch A → ℝ) : Prop where
  mono {p q : Pitch A} : (∀ᶠ i in l, ∀ j, p i j ≤ q i j) → L p ≤ L q
  const (s : ℝ) : L (Pitch.const A s) = s
  add (p q : Pitch A) : L (p + q) = L p + L q
  pull (p : Pitch A) (e : Row.Iso A A) : L (p.pull (fun i => e i)) = L p

namespace Pitch.Trace

variable {L : Pitch A → ℝ}

private theorem gap (h : Trace l L) {α b : ℝ}
    (hp : Tendsto (fun i => 𝔼 j, p i j) l (𝓝 α))
    (hb : ∀ i j k, p i j - p i k ≤ b) (n : ℕ) :
    |L p - α| * 2^n ≤ b + 1 := by
  induction n generalizing p α with
  | zero =>
    have hu : L p ≤ α + 1 + b := by
      rw [← h.const (α + 1 + b)]
      apply h.mono
      filter_upwards [hp.eventually (ge_mem_nhds (show α < α + 1 by linarith))] with i hi j
      exact sub_le_iff_le_add.mp ((Finset.le_expect Finset.univ_nonempty (fun k _ =>
        sub_le_comm.mp (hb i j k))).trans hi)
    have hl : α - 1 - b ≤ L p := by
      rw [← h.const (α - 1 - b)]
      apply h.mono
      filter_upwards [hp.eventually (le_mem_nhds (show α - 1 < α by linarith))] with i hi j
      change α - 1 ≤ 𝔼 k, p i k at hi
      exact sub_le_iff_le_add'.mpr (hi.trans (Finset.expect_le Finset.univ_nonempty
        (fun k _ => sub_le_iff_le_add.mp (hb i k j))))
    rw [pow_zero, mul_one, abs_le]
    constructor <;> linarith
  | succ n ih =>
    choose e he using fun i => spread (p i) (hb i)
    have ht : Tendsto (fun i => 𝔼 j, (p + p.pull (fun i => e i)) i j) l (𝓝 (α+α)) := by
      apply (hp.add hp).congr
      intro i
      simp only [add_apply, Finset.expect_add_distrib]
      exact congrArg (_ + ·) (Fintype.expect_equiv (e i) _ _ (fun _ => rfl)).symm
    specialize ih ht he
    rw [h.add, h.pull p e, show L p + L p - (α + α) = (L p - α)*2 by ring,
      abs_mul, abs_of_pos (by norm_num : (2:ℝ) > 0), mul_assoc, ← pow_succ'] at ih
    exact ih

theorem tends (u : Ultrafilter I) (h : Trace u L) (p : Pitch A) :
    Tendsto (fun i => 𝔼 j, p i j) u (𝓝 (L p)) := by
  obtain ⟨α,hα⟩ : ∃ α, Tendsto (fun i => 𝔼 j, p i j) u (𝓝 α) := by
    obtain ⟨μ,hμ⟩ := exists_empirical u p
    exact ⟨∫ x, x ∂μ, hμ.tends (f := fun x => x) continuous_id⟩
  suffices L p = α by rwa [this]
  obtain ⟨C,hC⟩ := p.bdd
  by_contra hn
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt ((C+C+1)/|L p - α|) one_lt_two
  rw [div_lt_iff₀' (abs_pos.mpr (sub_ne_zero.mpr hn))] at hn'
  refine (gap h hα (b := C+C) (fun i j k => ?_) n).not_gt hn'
  exact add_le_add ((le_abs_self _).trans (hC i j)) ((neg_le_abs _).trans (hC i k))

end Pitch.Trace

end OAI.NumberTheory.BSD.C02.Landing
