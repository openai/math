module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.Monodromy
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Average
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Sparse
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rate

/-!
# Scores, distribution and conclusion of the joint law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law

open Abelian BSD Sums Filter MeasureTheory
open scoped Topology

variable {K : Type} [Field K] [NumberField K] [Places K]

section Distribution

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

/-- A continuous observable with controlled discrepancy. -/
def Score (x : FPlace K → X) (μ : Measure X) (Z : ℝ) (f : X → ℂ) : Prop :=
  Continuous f ∧
  Rate (aggregate FPlace.q (fun v => f (x v))) 0 0 (∫ y, f y ∂μ) Z

variable {x : FPlace K → X} {μ : Measure X} {Z : ℝ} {f g : X → ℂ}

lemma Score.mono (h : Score x μ Z f) {Z' : ℝ} (hz : Z ≤ Z') :
    Score x μ Z' f := ⟨h.1, h.2.mono le_rfl hz⟩

lemma Score.zero (hz : 0 ≤ Z) : Score x μ Z 0 :=
  ⟨continuous_const, by
    simp only [Pi.zero_apply, integral_zero]
    exact Rate.zero_aggregate le_rfl le_rfl hz (.of_forall fun _ => rfl)⟩

lemma Score.smul (h : Score x μ Z f) (a : ℂ) : Score x μ Z (a • f) := by
  refine ⟨continuous_const.smul h.1, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  exact h.2.smul_aggregate a (.of_forall fun _ => rfl)

private lemma int_cts [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma Score.add [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]
    (hf : Score x μ Z f) (hg : Score x μ Z g) : Score x μ Z (f+g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (int_cts hf.1) (int_cts hg.1)]
  exact (standard_goodQ K).rate_add hf.2 hg.2 (.of_forall fun _ => rfl)

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
  {n : Type} [Fintype n] [DecidableEq n]
  {M : Subgroup (GL n ℂ)} {j : Galois K →* M}

private lemma dense_score (h : RegularLaw (standard K) ℓ j x μ) :
    Dense {f : C(X,ℂ) | ∃ Z, Score x μ Z f} := by
  have := h.compact
  have := h.borel
  have := h.prob
  apply h.total.mono
  intro f hf
  change ∃ Z, Score x μ Z f
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨_, _, _, -, -, -, -, Z, hZ⟩ := hf
    exact ⟨Z, f.continuous, hZ⟩
  | zero => exact ⟨0, Score.zero le_rfl⟩
  | add _ _ _ _ i j =>
    obtain ⟨a,ha⟩ := i
    obtain ⟨b,hb⟩ := j
    exact ⟨_, (ha.mono (le_max_left a b)).add (hb.mono (le_max_right _ _))⟩
  | smul a _ _ i => exact i.imp fun _ hf => hf.smul a

private def avg (x : FPlace K → X) (f : C(X,ℂ)) (s : Set (FPlace K)) : ℂ :=
  (∑ᶠ v ∈ s, f (x v)) / s.ncard

omit [MeasurableSpace X] in
private lemma dist_avg [CompactSpace X] (f g : C(X,ℂ)) (s : Set (FPlace K)) :
    dist (avg x f s) (avg x g s) ≤ dist f g := by
  unfold avg
  by_cases hz : s.ncard = 0
  · simp [hz]
  have hs : s.Finite := Set.finite_of_ncard_pos (Nat.pos_of_ne_zero hz)
  rw [dist_eq_norm, ← sub_div, norm_div, Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz),
    finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ hs.toFinset, dist f g := by
      exact Finset.sum_le_sum (fun v _ => by rw [← dist_eq_norm]; exact f.dist_apply_le_dist _)
    _ = _ := by simp [Set.ncard_eq_toFinset_card _ hs, mul_comm]

private lemma dist_int [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]
    (f g : C(X,ℂ)) : dist (∫ y, f y ∂μ) (∫ y, g y ∂μ) ≤ dist f g := by
  rw [dist_eq_norm, ← integral_sub (int_cts f.continuous) (int_cts g.continuous)]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => f y - g y)
    (C := dist f g) (.of_forall fun y => by rw [← dist_eq_norm]; exact f.dist_apply_le_dist _)

private lemma tendsto_avg (h : RegularLaw (standard K) ℓ j x μ) (s : ℝ → Set (FPlace K))
    (h0 : ∀ (g : C(X,ℂ)) Z, Score x μ Z g →
      Tendsto (fun t => avg x g (s t)) atTop (𝓝 (∫ y, g y ∂μ)))
    (f : C(X,ℂ)) :
    Tendsto (fun t => avg x f (s t)) atTop (𝓝 (∫ y, f y ∂μ)) := by
  have := h.compact
  have := h.borel
  have := h.prob
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨g,⟨Z,hg⟩,hne⟩ := Metric.mem_closure_iff.mp (dense_score h f) (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (h0 g Z hg) (ε/3) (by positivity)] with t ht
  calc
    _ ≤ _ := dist_triangle4 _ (avg x g (s t)) (∫ y, g y ∂μ) _
    _ < ε/3 + ε/3 + ε/3 := add_lt_add (add_lt_add ((dist_avg _ _ _).trans_lt hne) ht)
      ((dist_int _ _).trans_lt (dist_comm f g ▸ hne))
    _ = _ := by ring

lemma distributed (h : RegularLaw (standard K) ℓ j x μ) :
    Distributed (standard K) x μ where
  compact := h.compact
  metrizable := h.metrizable
  borel := h.borel
  prob := h.prob
  initial s hs f :=
    tendsto_avg h (fun t => {v ∈ s | ((standard K).q v : ℝ) ≤ t})
      (fun _ _ hf => Scan.initial hf.2 hs) f
  intervals s hs f Y hy hy' :=
    tendsto_avg h (fun t => {v ∈ s | ((standard K).q v : ℝ) ∈ Set.Icc t (t + Y t)})
      (fun _ _ hf => Scan.intervals hf.2 hs hy hy') f

lemma unique {y : FPlace K → X} {ν : Measure X}
    (h : Distributed (standard K) x μ)
    (g : Distributed (standard K) y ν) (he : ∀ᶠ v in cofinite, x v = y v) :
    μ = ν := by
  have := h.borel
  have := h.metrizable
  have := h.prob
  have := g.prob
  have hh (f : C(X,ℂ)) : (∫ z, f z ∂μ) = ∫ z, f z ∂ν := by
    apply tendsto_nhds_unique (h.initial {v | x v = y v} he f)
    refine (g.initial {v | x v = y v} he f).congr fun t =>
      congrArg (· / _) (finsum_mem_congr rfl fun _ hv => congrArg f hv.1.symm)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => Complex.ofReal_injective ?_
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact hh ⟨_, Complex.continuous_ofReal.comp f.continuous⟩

end Distribution

private lemma mean_of_rate {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {x : FPlace K → X} {μ : Measure X}
    (hd : Distributed (standard K) x μ) {f : X → ℂ} (hf : Continuous f)
    {m : ℂ} {Z : ℝ} (hr : Rate (aggregate FPlace.q (fun v => f (x v))) 0 0 m Z) :
    (∫ y, f y ∂μ) = m :=
  tendsto_nhds_unique (hd.initial _ univ_mem ⟨f,hf⟩) (Scan.initial hr univ_mem)

open Transfer Abelian
open scoped Classical BigOperators

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {E : IntermediateField ℚ ℂ}
  {I D : Type} [Group D] {d : I → ℕ}
  {x : FPlace K → Space d D}

section Term
variable [Fintype D]

private lemma expect_reg (T : Rho D) :
    (𝔼 g, T.char g * (leftRegular D).char g) = T.dim := by
  simp [Finset.expect, char_leftRegular, NNRat.smul_def]
  field_simp

private lemma regular_mean {μ : Measure (Space d D)}
    (hd : Distributed (standard K) x μ)
    (π : Galois K →* D) (hπ : Function.Surjective π)
    (ho : IsOpen (π.ker : Set (Galois K)))
    (hx : ∀ᶠ v in cofinite, (x v).2 = cl (π v.arithFrob))
    {f : Space d D → ℂ} (hf : Continuous f)
    {A : Rho (Galois K)} {k : ℕ}
    (hq : Quality (standard K) ℓ E ((k : ℝ)/2) A)
    (hc : ∀ᶠ v in cofinite, A.char v.arithFrob = growth v k * f (x v)) :
    regMean μ f = (head ℓ ((k : ℝ)/2) A.ss π hπ).dim := by
  rw [regMean, ← expect_reg]
  refine mean_of_rate hd ?_
    (hq.ss.normalized_rate_class_ss π hπ ho A.semisimple_ss
      (ClassFn.char _) (budget_card _ _) ?_)
  · exact hf.mul ((continuous_of_discreteTopology (f := Set.indicator _ _)).comp continuous_snd)
  filter_upwards [hx,hc] with v e he
  rw [e, ← mul_assoc, Rho.char_ss, he, char_leftRegular]
  simp [Set.indicator, growth]

end Term

variable [Fintype I] [Finite D]
  {V : I → Rho (Galois K)} {w : I → ℕ} {π : Galois K →* D}
  (h : Input (standard K) ℓ E V w d π) (m : Model ℓ V π)
  {U : Subgroup (GL (Fin m.n) ℂ)} (hu : IsMaxCompact (charKer m.χ) U)
  (hx : ∀ᶠ v in cofinite, Matches (standard K) V w d π v (x v))

section
variable [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
include hx

private lemma term_rate {l : List (Letter I)} {τ : Rho D} {E' : IntermediateField ℚ ℂ}
    (ha : Admissible (standard K) w x l τ E') :
    let μ := h.measure m hu
    (∃ n r : ℕ, n ≤ r ∧ r ≤ size d l * τ.dim ∧
      (∫ y, term l τ y ∂μ) = (n : ℂ) ∧ regMean μ (term l τ) = (r : ℂ)) ∧
      Score x μ (charge K w μ l τ E') (term l τ) := by
  dsimp only
  let := Fintype.ofFinite D
  have hd := distributed (h.law m hu hx)
  obtain ⟨T, hr⟩ := h.realize_term m hu l τ
  let A := T.pull m.j
  let k := height w l
  have hc : ∀ᶠ v in cofinite, A.char v.arithFrob = growth v k * term l τ (x v) := hr.trace hx
  have hq : Quality (standard K) ℓ E' ((k : ℝ)/2) A := by
    apply hr.pure.quality.change_field ha.1
    filter_upwards [hc,ha.2] with v he hv
    exact he.symm ▸ hv
  have hm := regular_mean hd π h.onto h.open_kernel (hx.mono fun _ hv => hv.2) hr.continuous hq hc
  have hb := hq.normalized_rate_quotient π h.onto h.open_kernel
    (c := fun v => term l τ (x v)) (hc.mono fun _ hv => hv.symm)
  have he := mean_of_rate hd hr.continuous hb
  have hn : A.dim = size d l * τ.dim := hr.dim
  have hi : (head ℓ ((k : ℝ)/2) A.ss π h.onto).dim ≤ A.dim :=
    (head_dim_le ..).trans_eq A.dim_ss
  refine ⟨⟨_, _, tate_le_head .., hi.trans_eq hn, he, hm⟩, hr.continuous, ?_⟩
  rw [he, charge]
  rw [hm, Complex.natCast_re, ← hn]
  unfold cost at hb
  push_cast [Nat.cast_sub hi] at hb
  exact hb

lemma rates : Rates (standard K) E w x (h.measure m hu) where
  admitted := h.admitted m hu hx
  multiplicities l τ := (term_rate h m hu hx (h.admitted m hu hx l τ)).1
  covers := covers (fun l τ => ⟨_, h.admitted m hu hx l τ⟩)
  bound Z f hz hf := by
    suffices hs : Score x (h.measure m hu) Z f from
      ⟨hs.1, fun _ hc => hs.2.congr_aggregate hc⟩
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨l, τ, E', ha, he, rfl⟩ := hf
      exact (term_rate h m hu hx ha).2.mono he
    | zero => exact .zero hz
    | add _ _ _ _ i j => exact i.add j
    | smul _ _ _ i => exact i.smul _

end

include h in
theorem joint : Joint (standard K) ℓ E V w d π m := by
  refine ⟨m.reductive, h.scalar m, m.reductive_ker.exists_maxCompact, ?_⟩
  intro U hu _ _ _
  refine ⟨_, h.continuous_readout m hu, fun u => ⟨inc m hu u, rfl, fun _ _ => rfl, rfl⟩,
    ?_, h.pos m hu, fun _ he => ⟨h.law m hu he, rates h m hu he⟩⟩
  intro v hv
  obtain ⟨u, hm, -⟩ := h.normalize m hu v hv
  exact ⟨u, hm⟩

theorem conclusion : Goal canonical := by
  constructor
  · intro K _ _ ℓ _ E I D _ _ _ V w d π
    let := choices K
    intro h
    exact ⟨h.good, h.x, model ℓ V π, joint h⟩
  · intro K _ _ ℓ _ n _ _ M j X _ _ x μ
    let := choices K
    exact distributed
  · intro K _ _ X _ _ x y μ ν
    let := choices K
    exact unique

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law
