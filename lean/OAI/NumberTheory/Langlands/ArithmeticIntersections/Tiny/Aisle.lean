module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Grade
import OAI.NumberTheory.Langlands.CAT0Basic
public import OAI.NumberTheory.Langlands.LMS.Family
public import OAI.NumberTheory.Langlands.LMS.Sequence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Locally represented families in a disintegration -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory _root_.Filter LMS
open scoped Topology
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {L : Ω → LMS C} {S : LMS C} (d : Disintegration S μ L)


variable {A B : Row C}

/-- Representable at each scalar clipping, an analogue of L⁰ for a disintegration.
Membership criterion for the L² completion allows non-square-integrable
intermediate steps in pointwise calculations. -/
def Aisle (f : ∀ i, L i A) : Prop :=
  ∀ n : ℕ, d.Represents (fun i => chop 0 (f i) n)

namespace Aisle

open Langlands

theorem dominated {f : ℕ → ∀ i, L i A} {g : ∀ i, L i A}
    (hf : ∀ n, d.Represents (f n))
    (h : ∀ᵐ i ∂μ, Tendsto (fun n => f n i) atTop (𝓝 (g i)))
    {b : Ω → ℝ} (hb : Integrable b μ)
    (hdom : ∀ m n i, dist (f m i) (f n i) ^ 2 ≤ b i) : d.Represents g := by
  choose x hx using hf
  have h2 : Tendsto (fun p : ℕ × ℕ => dist (x p.1) (x p.2) ^ 2) atTop (𝓝 0) := by
    rw [← integral_zero _ ℝ (μ := μ)]
    simp_rw [← fun m n => (hx m).integral_dist_sq (hx n)]
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun _ =>
      ((hx _).integrable_dist_sq (hx _)).aestronglyMeasurable) ?_ hb ?_
    · exact .of_forall fun p => .of_forall fun i => by
        simpa using hdom p.1 p.2 i
    · filter_upwards [h] with i hi
      simpa using ((cauchySeq_iff_tendsto_dist_atTop_0.mp hi.cauchySeq).pow 2)
  have hc : CauchySeq x := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simpa using h2.sqrt
  obtain ⟨_,hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨_, d.rel_of_tendsto hx hy h⟩

variable {d}

theorem represents {f : ∀ i, L i A} (hf : Aisle d f)
    (hint : Integrable (fun i => dist (f i) 0 ^ 2) μ) : d.Represents f := by
  refine dominated d hf (.of_forall fun i =>
    (tendsto_chop ..).comp tendsto_natCast_atTop_atTop) (hint.const_mul 4) ?_
  intro m n i
  have h (k : ℕ) : dist (chop 0 (f i) k) 0 ≤ dist (f i) 0 := by
    have e : chop 0 (0 : L i A) k = 0 := chop_eq_self
      ((shift_mono le_rfl (by simp : -(k:ℝ) ≤ 0)).trans (shift_zero _).le)
      ((shift_zero _).ge.trans (shift_mono le_rfl (by positivity)))
    simpa only [e] using BTMetric.dist_chop_le 0 (f i) 0 k
  have g := (dist_triangle_right _ _ _).trans (add_le_add (h m) (h n))
  refine (pow_le_pow_left₀ dist_nonneg g 2).trans ?_
  exact le_of_eq (by ring)

theorem of_rep {f : ∀ i, L i A} (hf : d.Represents f) : Aisle d f := by
  obtain ⟨_,h⟩ := hf
  intro n
  exact ⟨_, (h.inf ((d.rel_zero A).shift n)).sup ((d.rel_zero A).shift _)⟩

/-- Almost everywhere pointwise limits suffice. -/
theorem limits {f : ℕ → ∀ i, L i A} {g : ∀ i, L i A}
    (hf : ∀ n, Aisle d (f n))
    (h : ∀ᵐ i ∂μ, Tendsto (fun n => f n i) atTop (𝓝 (g i))) : Aisle d g := by
  intro k
  refine dominated d (fun n => hf n k) ?_
    (integrable_const (|-(k:ℝ)-k|^2)) ?_
  · filter_upwards [h] with i hi
    exact (BTMetric.continuous_chop.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (hi.prodMk_nhds tendsto_const_nhds))
  · intro m n i
    have h (n) : chop 0 (f n i) k ∈ Set.Icc (BT.shift 0 (- (k:ℝ))) (BT.shift 0 k) :=
      ⟨le_chop .., chop_le _ _ (by positivity)⟩
    refine pow_le_pow_left₀ dist_nonneg ((BTMetric.dist_le_of_mem_Icc (h m) (h n)).trans ?_) _
    simp [BTMetric.dist_shift_shift_self, LMS.mass]

theorem binary {D : Row C}
    (op : ∀ i, L i A → L i B → L i D)
    (cont : ∀ i, Continuous (fun p : L i A × L i B => op i p.1 p.2))
    (good : ∀ {x y f g}, d.Rel x f → d.Rel y g →
      d.Represents (fun i => op i (f i) (g i)))
    {f g} (hf : Aisle d f) (hg : Aisle d g) :
    Aisle d (fun i => op i (f i) (g i)) :=
  limits (fun n => of_rep (good (hf n).rel_lift (hg n).rel_lift))
    (.of_forall fun i => ((cont i).tendsto _).comp
      (((tendsto_chop ..).prodMk_nhds (tendsto_chop ..)).comp tendsto_natCast_atTop_atTop))

theorem unary
    (op : ∀ i, L i A → L i B)
    (cont : ∀ i, Continuous (op i))
    (good : ∀ {x f}, d.Rel x f →
      d.Represents (fun i => op i (f i)))
    {f} (hf : Aisle d f) : Aisle d (fun i => op i (f i)) :=
  binary (fun i x _ => op i x) (fun i => (cont i).comp continuous_fst)
    (fun hx _ => good hx) hf hf

variable (d)

def family : Family L where
  has := Aisle d
  zero A := of_rep ⟨_, d.rel_zero A⟩
  act hf e := unary _ (fun i => (L i).continuous_act e) (fun h => ⟨_, h.act e⟩) hf
  shift hf t := unary (fun _ x => shift x t)
    (fun _ => (BTMetric.isometry_shift t).continuous) (fun h => ⟨_, h.shift t⟩) hf
  sum hf hg e := binary _ (fun i => (L i).continuous_sum e)
    (fun h k => ⟨_,h.sum k e⟩) hf hg
  mul hf hg := binary _ (fun i => (L i).continuous_mul _ _)
    (fun h k => ⟨_,h.mul k⟩) hf hg

theorem full : (family d).Full where
  sup hf hg := binary _ (fun _ => BTMetric.lipschitz_sup.continuous)
    (fun h k => ⟨_,h.sup k⟩) hf hg
  inf hf hg := binary _ (fun _ => BTMetric.lipschitz_inf.continuous)
    (fun h k => ⟨_,h.inf k⟩) hf hg
  proj e _ hf := unary _ (fun i => (L i).continuous_proj e)
    (fun h => ⟨_, (rel_grading d e h).1⟩) hf
  rest e _ hf := unary _ (fun i => (L i).continuous_rest e)
    (fun h => ⟨_, (rel_grading d e h).2⟩) hf

variable {d} {f g : ∀ i, L i A}

theorem interpolate (hf : Aisle d f) (hg : Aisle d g) (t) :
    Aisle d (fun i => interp (f i) (g i) t) :=
  binary (fun _ x y => interp x y t)
    (fun _ => continuous_fst.interp continuous_snd continuous_const)
    (fun h k => ⟨_, h.interp k t⟩) hf hg

theorem aemeasurable (hf : Aisle d f) (hg : Aisle d g) :
    AEMeasurable (fun i => dist (f i) (g i)) μ := by
  have h (n) := ((hf n).rel_lift.integrable_dist_sq
    (hg n).rel_lift).aestronglyMeasurable.aemeasurable.sqrt
  simp only [Real.sqrt_sq dist_nonneg] at h
  exact aemeasurable_of_tendsto_metrizable_ae atTop h
    (.of_forall fun _ => ((tendsto_chop ..).dist (tendsto_chop ..)).comp
      tendsto_natCast_atTop_atTop)

theorem congr (hf : Aisle d f) (h : ∀ᵐ i ∂μ, f i = g i) : Aisle d g :=
  limits (fun _ => hf) (h.mono fun i hi => by rw [hi]; exact tendsto_const_nhds)

end Aisle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
