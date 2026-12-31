module

public import OAI.NumberTheory.Langlands.EN.EvalGood.EvalBatch
public import OAI.NumberTheory.Langlands.EN.BatchOps
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integration of entropy measurements

A scalar observable integrates if it is continuous on evaluations and
integrates to the same computation on the base. The basic example is
distance squared; other examples include longitude and Busemann differences.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.EN.EvalGood

open MeasureTheory Lab

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]

structure Integrates (μ : Measure Ω) (z : Option Ω → ℝ) : Prop where
  continuous : Continuous (fun ω => z (some ω))
  integral : (∫ ω, z (some ω) ∂μ) = z none

variable {μ : Measure Ω}

namespace Integrates

variable {x y : Option Ω → ℝ}

lemma congr (h : Integrates μ x) (e : ∀ i, x i = y i) : Integrates μ y :=
  (funext e) ▸ h

lemma bound [CompactSpace Ω] (h : Integrates μ x) : ∃ M, ∀ i, x i ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_range h.continuous).bddAbove
  refine ⟨max (x none) M, ?_⟩
  rintro (_ | ω)
  · exact le_max_left ..
  · exact le_max_of_le_right (hM ⟨ω,rfl⟩)

lemma cmul (c : ℝ) (h : Integrates μ x) : Integrates μ (fun i => c * x i) :=
  ⟨continuous_const.mul h.continuous, by rw [integral_const_mul, h.integral]⟩

lemma div (c : ℝ) (h : Integrates μ x) : Integrates μ (fun i => x i / c) :=
  ⟨h.continuous.div_const _, by rw [integral_div, h.integral]⟩

variable [IsProbabilityMeasure μ]

lemma const (c : ℝ) : Integrates μ (fun _ => c) :=
  ⟨continuous_const, by simp⟩

variable [CompactSpace Ω] [BorelSpace Ω]

lemma integrable (h : Integrates μ x) : Integrable (fun ω => x (some ω)) μ :=
  h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma add (h : Integrates μ x) (g : Integrates μ y) : Integrates μ (fun i => x i + y i) :=
  ⟨h.continuous.add g.continuous,
   by rw [integral_add h.integrable g.integrable, h.integral, g.integral]⟩

lemma sub (h : Integrates μ x) (g : Integrates μ y) : Integrates μ (fun i => x i - y i) :=
  ⟨h.continuous.sub g.continuous,
   by rw [integral_sub h.integrable g.integrable, h.integral, g.integral]⟩

lemma closed (near : ∀ ε > (0 : ℝ), ∃ y, Integrates μ y ∧ ∀ i, dist (x i) (y i) ≤ ε) :
    Integrates μ x := by
  have c : Continuous (fun ω => x (some ω)) := by
    refine continuous_iff_continuousAt.mpr fun ω => Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨y,h,d⟩ := near (ε/3) (by positivity)
    refine (Metric.tendsto_nhds.mp (h.continuous.tendsto ω) (ε/3) (by positivity)).mono ?_
    intro v hv
    refine (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add_of_lt_of_le
      (add_lt_add_of_le_of_lt (d _) hv) ((dist_comm ..).le.trans (d _))).trans_le ?_)
    linarith
  refine ⟨c, dist_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) dist_nonneg)⟩
  obtain ⟨y,h,d⟩ := near (ε/2) (by positivity)
  have i : Integrable (fun ω => x (some ω)) μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [zero_add, ← add_halves ε]
  refine (dist_triangle_right _ _ _).trans (add_le_add ?_ (d none))
  rw [← h.integral, dist_eq_norm, ← integral_sub i h.integrable]
  refine (norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall fun ω => ?_)).trans (show ε/2 * μ.real Set.univ ≤ ε/2 by simp)
  exact (dist_eq_norm ..).symm.le.trans (d _)

end Integrates

variable {K : LabelKit} {G : Geo K} {fiber : Ω → Geo K}
  {reg : ∀ {A}, State G A → Prop}
  {eval : ∀ ω {A}, State G A → State (fiber ω) A}
  [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  (e : EvalGood G μ fiber (@reg) (@eval))
  {A : Lab K} {x y : ∀ i, State (family G fiber i) A}
include e

lemma integrates_dist_sq (hx : e.batch.mark x) (hy : e.batch.mark y) :
    Integrates μ (fun i => dist (x i) (y i) ^ 2) := by
  constructor
  · have h := e.dist_continuous hx.1 hy.1
    simp only [hx.2, hy.2] at h
    exact h.pow _
  · simpa only [hx.2, hy.2] using e.integral_dist_sq hx.1 hy.1

lemma integrates_pairing (hx : e.batch.mark x) (hy : e.batch.mark y) :
    Integrates μ (fun i => pairing (x i) (y i)) :=
  (((e.integrates_dist_sq hx (e.batch.zero _)).add
    (e.integrates_dist_sq hy (e.batch.zero _))).sub (e.integrates_dist_sq hx hy)).div 2

lemma integrates_lon (hx : e.batch.mark x) : Integrates μ (fun i => lon (x i)) :=
  (e.integrates_pairing hx (e.batch.anchor A 1)).congr fun _ => (lon_eq _).symm

lemma integrates_rate (A : Lab K) : Integrates μ (fun i => rate (family G fiber i) A) :=
  (e.integrates_dist_sq (e.batch.anchor A 1) (e.batch.zero _)).congr
    fun _ => (rate_eq ..).symm

lemma integrates_busemann {ξ : ∀ i, Tits (State (family G fiber i) A)}
    (h : ∀ t, 0 ≤ t → e.batch.mark (fun i => (ξ i).ray 0 t))
    (hx : e.batch.mark x) (hy : e.batch.mark y) :
    Integrates μ (fun i => (ξ i).busemann (x i) (y i)) := by
  obtain ⟨M,b⟩ := (e.integrates_dist_sq hx hy).bound
  refine Integrates.closed fun ε he => ?_
  let t := max 1 (M/ε)
  have ht : 0 < t := one_pos.trans_le (le_max_left ..)
  have hz := e.batch.ray h hx t
  refine ⟨fun i => (ξ i).Q (x i) (y i) t,
    (((e.integrates_dist_sq hy hz).sub (e.integrates_dist_sq hz hx)).div (2*t)).congr
      (fun i => ?_), fun i => ?_⟩
  · rw [Tits.Q, Tits.dist_ray_base _ _ ht.le, mul_pow]
  · rw [dist_comm, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr ((ξ i).busemann_le_Q _ _ ht))]
    refine sub_le_iff_le_add'.mpr (((ξ i).Q_le _ _ ht).trans (add_le_add le_rfl ?_))
    exact (div_le_iff₀ (by positivity)).mpr ((b i).trans (le_trans
      ((div_le_iff₀' he).mp (le_max_right ..))
      (mul_le_mul_of_nonneg_left (show t ≤ 2*t by linarith) he.le)))

lemma eq_iff (hx : e.batch.mark x) (hy : e.batch.mark y) :
    x none = y none ↔ ∀ ω, x (some ω) = y (some ω) := by
  refine ⟨fun h ω => by rw [← hx.2, ← hy.2, h], fun h => ?_⟩
  have r := (e.integrates_dist_sq hx hy).integral.symm
  simpa [h] using r

variable {B : ALab K}

lemma low_iff (f : Map A B.lab) (hx : e.batch.mark x) (t : ℝ) :
    Low B f (x none) t ↔ ∀ ω, Low B f (x (some ω)) t := by
  have h := e.batch.tens hx (e.batch.anchor B.lab t)
  exact e.eq_iff (e.batch.push _ h) h

lemma high_iff (s : Shift A B) (hx : e.batch.mark x) (t : ℝ) :
    High s (x none) t ↔ ∀ ω, High s (x (some ω)) t := by
  have h := e.batch.tens (e.batch.anchor B.lab t) hx
  exact e.eq_iff (e.batch.push _ h) h

lemma caps_iff {z : ∀ i, State (family G fiber i) B.lab} (hz : e.batch.mark z) (l u : ℝ) :
    Caps B (z none) l u ↔ ∀ ω, Caps B (z (some ω)) l u := by
  obtain ⟨ω⟩ : Nonempty Ω := (Filter.Eventually.of_forall (f := MeasureTheory.ae μ)
    (fun _ => trivial)).exists.nonempty
  exact ⟨fun h v => ⟨h.le,(e.low_iff _ hz _).mp h.low v, (e.high_iff _ hz _).mp h.high v⟩,
   fun h => ⟨(h ω).le,(e.low_iff _ hz _).mpr fun v => (h v).low,
     (e.high_iff _ hz _).mpr fun v => (h v).high⟩⟩

lemma caps_eval_iff {z : State G B.lab} (hz : reg z) {l u : ℝ} :
    (∀ ω, Caps B (eval ω z) l u) ↔ Caps B z l u :=
  (e.caps_iff (e.mark_orbit hz) ..).symm

lemma continuous_lon {z : State G A} (hz : reg z) :
    Continuous (fun ω => lon (eval ω z)) :=
  (e.integrates_lon (e.mark_orbit hz)).continuous

lemma integral_lon {z : State G A} (hz : reg z) :
    ∫ ω, lon (eval ω z) ∂μ = lon z :=
  (e.integrates_lon (e.mark_orbit hz)).integral

end OAI.NumberTheory.Langlands.EN.EvalGood
