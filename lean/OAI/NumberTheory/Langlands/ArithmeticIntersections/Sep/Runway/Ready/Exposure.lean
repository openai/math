module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Runway.Good.Tags
import OAI.NumberTheory.Langlands.Tensor.Price.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Expected raw volumes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor
open scoped Classical

namespace Runway

variable {F S : Type} [Field F] [PseudoMetricSpace S]

open Filter MeasureTheory
open scoped Topology

def Ready (r : Runway S) (μ : ProbabilityMeasure (Price S F)) (τ : Tariff F) : Prop :=
  ∀ᵐ g ∂μ.toMeasure, r.Good g τ

namespace Ready

variable [ScoreAPI]
  {r : Runway S} {μ : ProbabilityMeasure (Price S F)} {τ : Tariff F}
  (h : r.Ready μ τ)
  {R T C : Type} [Fintype R] [Fintype T] [Fintype C]
  (D : Format S T) {x : Tri F R T C}

include h
omit [ScoreAPI] in
lemma ae : ∀ᵐ g ∂μ.toMeasure, r.Good g τ := h

lemma bound (hx : x.Sound) (J) :
    ∃ M, ∀ᵐ g ∂μ.toMeasure, ∀ K, J ≤ K → ‖r.net g D x K‖ ≤ M := by
  obtain ⟨a,b,v⟩ := Good.window r τ D hx J
  refine ⟨max (-a) b, h.ae.mono (fun g hg K hk => ?_)⟩
  obtain ⟨l,u⟩ := v g hg K hk
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨(neg_le.mp (le_max_left ..)).trans l,u.trans (le_max_right ..)⟩

lemma meas (J) : AEStronglyMeasurable (fun g => r.net g D x J) μ :=
  ((Price.aemeasurable_score (h.ae.mono fun _ w => ⟨τ,w.law.toLaw⟩)
    x.entries (r.scores_local J D x)).sub_const _).aestronglyMeasurable

lemma intgr (hx : x.Sound) :
    Integrable (fun g => (r.ofPrice g).val D x) μ := by
  obtain ⟨M,v⟩ := h.bound D hx 0
  refine (integrable_const M).mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (h.meas D) (h.ae.mono fun _ w => w.tendsto D hx)) ?_
  filter_upwards [h.ae,v] with g hg b
  exact le_of_tendsto (hg.tendsto D hx).norm ((eventually_ge_atTop 0).mono b)

lemma add_cost (hx : x.Sound) (d : ℝ) :
    (r.mean μ).val D x + d = ∫ g, (r.ofPrice g).val D x + d ∂μ := by
  rw [integral_add (h.intgr D hx) (integrable_const d)]
  simp [mean]

lemma rules : (r.mean μ).Law τ where
  reindex D x hx i e j E he :=
    integral_congr_ae (h.ae.mono fun _ w => w.rules.reindex D hx i e j E he)
  shift D x hx d := by
    rw [h.add_cost D hx]
    exact integral_congr_ae (h.ae.mono fun _ w => w.rules.shift D hx d)
  row_le D x hx M hy a bd := by
    rw [h.add_cost D hx]
    exact integral_mono_ae (h.intgr D hy) ((h.intgr D hx).add (integrable_const a))
      (h.ae.mono fun _ w => w.rules.row_le D hx M hy a bd)
  col_le D x y hx hy M e a bd := by
    rw [h.add_cost D hx]
    exact integral_mono_ae (h.intgr D hy) ((h.intgr D hx).add (integrable_const a))
      (h.ae.mono fun _ w => w.rules.col_le D hx hy M e a bd)
  face_le D x y hx hy i j pos eq sc :=
    integral_mono_ae (h.intgr D hy) (h.intgr D hx)
      (h.ae.mono fun _ w => w.rules.face_le D hx hy i j pos eq sc)
  prod D x y hx hy E := by
    dsimp only [mean]
    rw [← integral_add (h.intgr D hx) (h.intgr E hy)]
    exact integral_congr_ae (h.ae.mono fun _ w => w.rules.prod D hx hy E)
  pow D x hx I _ _ := by
    dsimp only [mean]
    rw [← integral_const_mul]
    exact integral_congr_ae (h.ae.mono fun _ w => w.rules.pow D hx I)
  reps D x hx I _ _ := integral_congr_ae (h.ae.mono fun _ w => w.rules.reps D hx I)
  copies D x hx e E he :=
    integral_mono_ae (h.intgr D hx) (h.intgr E (hx.copies e))
      (h.ae.mono fun _ w => w.rules.copies D hx e E he)

omit [ScoreAPI] in
lemma icc {a b : ℝ} {z : Price S F → ℝ} (hz : Integrable z μ)
    (hb : ∀ g, r.Good g τ → z g ∈ Set.Icc a b) :
    (∫ g, z g ∂μ) ∈ Set.Icc a b := by
  constructor
  · simpa using integral_mono_ae (integrable_const a) hz (h.ae.mono fun g w => (hb g w).1)
  · simpa using integral_mono_ae hz (integrable_const b) (h.ae.mono fun g w => (hb g w).2)

lemma reserve {pool k} (cov : r.Cover pool k) :
    (r.mean μ).Reserve pool k where
  nonneg := cov.1
  base R T _ _ _ _ D hD :=
    h.icc (h.intgr D (.base ..)) fun g w => (w.reserve (cov.2 g τ w.law w.na)).base R T D hD
  pair D x y hx hy hD := by
    intro p
    have a := h.intgr D (hx.pair hy)
    have b := (h.intgr D hx).const_mul p
    have c := (h.intgr D hy).const_mul (1-p)
    have d : Integrable (fun g => p * (r.ofPrice g).val D x + (1-p) * (r.ofPrice g).val D y) μ :=
      b.add c
    dsimp only [mean]
    rw [← integral_const_mul,← integral_const_mul,← integral_add b c,← integral_sub a d]
    exact h.icc (a.sub d) fun g w => (w.reserve (cov.2 g τ w.law w.na)).pair D hx hy hD

theorem meanLaw : r.MeanVolLaw μ τ where
  law := h.rules
  reserve _ _ := h.reserve
  tendsto D x hx := by
    obtain ⟨M,v⟩ := h.bound D hx 0
    exact tendsto_integral_filter_of_dominated_convergence _ (.of_forall (h.meas D))
      ((eventually_ge_atTop 0).mono fun _ hj => v.mono fun _ w => w _ hj)
      (integrable_const M) (h.ae.mono fun _ w => w.tendsto D hx)
  integrable_priced D x hx J := by
    obtain ⟨M,v⟩ := h.bound D hx J
    have : Integrable (fun g => r.net g D x J) μ :=
      (integrable_const M).mono' (h.meas D J) (v.mono fun _ w => w J le_rfl)
    exact (this.add (integrable_const _)).congr (.of_forall fun _ => sub_add_cancel _ _)

end Ready
end Runway
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
