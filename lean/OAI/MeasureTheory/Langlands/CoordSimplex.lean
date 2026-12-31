module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# A criterion for Bauer simplex

For a compact convex K in a power of ℝ, let X ⊂ K be a compact set containing
all the extreme points. Suppose that in C(X), the coordinates closed-linearly-span
1 as well as the products of pairs of coordinates. Then X consists exactly of the
extreme points, and every point in K is the barycenter of a unique Radon probability
on X.

The proof uses Stone-Weierstrass, Krein-Milman, compactness of probabilities and RMK.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace OAI.MeasureTheory.Langlands.CoordSimplex

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X]

def span (c : I → C(X, ℝ)) : Submodule ℝ C(X, ℝ) :=
  (Submodule.span ℝ (range c)).topologicalClosure

theorem mem_span (c : I → C(X, ℝ)) (i : I) : c i ∈ span c :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i))

theorem span_closed (c : I → C(X, ℝ)) : IsClosed (span c : Set C(X, ℝ)) :=
  Submodule.isClosed_topologicalClosure _

theorem span_induction {c : I → C(X, ℝ)} (P : C(X, ℝ) → Prop)
    (base : ∀ i, P (c i))
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (a : ℝ) f, P f → P (a • f))
    (closed : IsClosed {f | P f}) :
    ∀ f ∈ span c, P f :=
  let S : Submodule ℝ C(X, ℝ) := {
    carrier := {f | P f}
    zero_mem' := zero
    add_mem' := add _ _
    smul_mem' a f := smul a f }
  have h : span c ≤ S :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact base i)) closed
  fun _ hf => h hf

def coords (c : I → C(X, ℝ)) (x : X) (i : I) := c i x

structure Good (c : I → C(X, ℝ)) : Prop where
  injective : Function.Injective (coords c)
  one : 1 ∈ span c
  mul (i j) : c i * c j ∈ span c

variable {c : I → C(X, ℝ)}

theorem Good.span_top (h : Good c) : span c = ⊤ := by
  have aux (f : C(X, ℝ)) (hf : ∀ i, f * c i ∈ span c) :
      ∀ g ∈ span c, f * g ∈ span c :=
    span_induction _ hf (by simp)
      (by simp only [mul_add]; exact fun _ _ => (span c).add_mem)
      (by simp only [mul_smul_comm]; exact fun a _ => (span c).smul_mem a)
      ((span_closed c).preimage (continuous_const.mul continuous_id))
  have mul (f g : C(X, ℝ)) (hf : f ∈ span c) (hg : g ∈ span c) : f * g ∈ span c :=
    aux f (fun i => by rw [mul_comm]; exact aux _ (h.mul i) _ hf) _ hg
  let A := (span c).toSubalgebra h.one mul
  have sep : A.SeparatesPoints := by
    intro x y ne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h.injective.ne ne)
    exact ⟨_, ⟨c i, mem_span c i, rfl⟩, hi⟩
  apply top_unique
  intro f _
  have hf : f ∈ A.topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A sep]
    trivial
  exact closure_minimal Subset.rfl (span_closed c) hf

variable [MeasurableSpace X] [BorelSpace X]

private theorem integrable (f : C(X, ℝ)) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem continuous_integral (μ : Measure X) [IsProbabilityMeasure μ] :
    Continuous (fun f : C(X, ℝ) => ∫ x, f x ∂μ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, ← integral_sub (integrable ..) (integrable ..), dist_eq_norm]
  have := norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall (f - g).norm_coe_le_norm)
  simpa using this

def bary (c : I → C(X, ℝ)) (μ : Measure X) (i : I) := ∫ x, c i x ∂μ

theorem Good.integral_eq (h : Good c) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hb : bary c μ = bary c ν)
    (f : C(X, ℝ)) : ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
  refine span_induction (fun f => ∫ x, f x ∂μ = ∫ x, f x ∂ν)
    (fun i => congrFun hb i) (by simp) ?_ ?_
    (isClosed_eq (continuous_integral _) (continuous_integral _))
    _ (by rw [h.span_top]; trivial)
  · intro f g hf hg
    simp only [ContinuousMap.add_apply,
      integral_add (integrable f _) (integrable g _), hf, hg]
  · intro a f hf
    simp only [ContinuousMap.smul_apply, integral_smul, hf]

theorem Good.ext [T2Space X] (h : Good c) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.Regular] [ν.Regular]
    (hb : bary c μ = bary c ν) : μ = ν :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f =>
    h.integral_eq hb f.toContinuousMap

private theorem mixture (c : I → C(X, ℝ)) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    ∃ κ : Measure X, IsProbabilityMeasure κ ∧
      bary c κ = a • bary c μ + b • bary c ν ∧
      ∀ f : C(X, ℝ), (∫ x, f x ∂κ) =
        a * (∫ x, f x ∂μ) + b * (∫ x, f x ∂ν) := by
  let κ := ENNReal.ofReal a • μ + ENNReal.ofReal b • ν
  have eqn (f : C(X, ℝ)) : (∫ x, f x ∂κ) =
      a * (∫ x, f x ∂μ) + b * (∫ x, f x ∂ν) := by
    rw [integral_add_measure ((integrable f μ).smul_measure ENNReal.ofReal_ne_top)
      ((integrable f ν).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb]
    rfl
  exact ⟨κ, ⟨by simp [κ, ← ENNReal.ofReal_add ha hb, hs]⟩, funext fun i => eqn (c i), eqn⟩

structure Encloses (c : I → C(X, ℝ)) (K : Set (I → ℝ)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  mem : ∀ x, coords c x ∈ K
  extreme : K.extremePoints ℝ ⊆ range (coords c)

variable [T2Space X] {K : Set (I → ℝ)}

theorem bary_dirac (c : I → C(X, ℝ)) (x : X) : bary c (Measure.dirac x) = coords c x :=
  funext fun i => integral_dirac (BoundedContinuousFunction.mkOfCompact (c i)) x

theorem Encloses.exists_measure (hK : Encloses c K) {y} (hy : y ∈ K) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧ bary c μ = y := by
  let g (μ : ProbabilityMeasure X) := bary c μ
  have hg : Continuous g := continuous_pi fun i =>
    ProbabilityMeasure.continuous_integral_continuousMap (c i)
  have he : K.extremePoints ℝ ⊆ range g := hK.extreme.trans (by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨Measure.dirac x, inferInstance⟩, bary_dirac c x⟩)
  have hc : Convex ℝ (range g) := by
    rintro _ ⟨μ,rfl⟩ _ ⟨ν,rfl⟩ a b ha hb hs
    obtain ⟨κ,hp,hb,-⟩ := mixture c μ ν ha hb hs
    exact ⟨⟨κ,hp⟩, hb⟩
  rw [← closure_convexHull_extremePoints hK.compact hK.convex] at hy
  obtain ⟨μ,hμ⟩ := closure_minimal (convexHull_min he hc) (isCompact_range hg).isClosed hy
  obtain ⟨ν,reg,fin,e⟩ := μ.toMeasure.exists_regular_eq_of_compactSpace
  have e' (f : C(X, ℝ)) : (∫ x, f x ∂ν) = ∫ x, f x ∂μ :=
    (e (.mkOfCompact f)).symm
  refine ⟨ν, ⟨?_⟩, reg, Eq.trans (funext fun i => e' (c i)) hμ⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) ENNReal.one_ne_top).mp
  simpa [measureReal_def] using e' 1

theorem Encloses.extreme_eq (hK : Encloses c K) (h : Good c) :
    K.extremePoints ℝ = range (coords c) := by
  apply Subset.antisymm hK.extreme
  rintro _ ⟨x,rfl⟩
  refine ⟨hK.mem x, ?_⟩
  rintro y hy z hz ⟨a,b,ha,hb,hs,e⟩
  obtain ⟨μ,pm,-,rfl⟩ := hK.exists_measure hy
  obtain ⟨ν,pn,-,rfl⟩ := hK.exists_measure hz
  obtain ⟨κ,pk,bk,eqn⟩ := mixture c μ ν ha.le hb.le hs
  rw [e, ← bary_dirac] at bk
  funext i
  let f : C(X, ℝ) := ⟨fun t => |c i t - c i x|, ((c i).continuous.sub continuous_const).abs⟩
  have fn (t) : 0 ≤ f t := abs_nonneg _
  have fx : f x = 0 := by simp [f]
  have h0 := h.integral_eq bk f
  rw [eqn, integral_dirac, fx] at h0
  have v := ((add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (integral_nonneg fn))
    (mul_nonneg hb.le (integral_nonneg fn))).mp h0).1
  have ae := (integral_eq_zero_iff_of_nonneg fn (integrable f μ)).mp
    (eq_zero_of_ne_zero_of_mul_left_eq_zero ha.ne' v)
  change (∫ t, c i t ∂μ) = c i x
  calc
    _ = ∫ _, c i x ∂μ := integral_congr_ae (ae.mono fun _ ht => sub_eq_zero.mp (abs_eq_zero.mp ht))
    _ = _ := by simp

end OAI.MeasureTheory.Langlands.CoordSimplex
