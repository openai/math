module

public import OAI.NumberTheory.Langlands.HilbRepDefs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Weighted regular representation

Built on ordinary L² by twisting left translations with ratios of a weight.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AEB.Rapid

open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A continuous symmetric submultiplicative weight. -/
structure Weight (G : Type) [Group G] [TopologicalSpace G] where
  val : G → ℝ
  continuous : Continuous val
  one_le (g) : 1 ≤ val g
  unit : val 1 = 1
  inv (g) : val g⁻¹ = val g
  mul (g x) : val (g * x) ≤ val g * val x

namespace Weight

instance : CoeFun (Weight G) (fun _ => G → ℝ) := ⟨val⟩

variable (w : Weight G)

lemma pos (g) : 0 < w g := zero_lt_one.trans_le (w.one_le g)

def ratio (g x) := w x / w (g⁻¹ * x)

lemma ratio_pos (g x) : 0 < w.ratio g x := div_pos (w.pos _) (w.pos _)

lemma ratio_le (g x) : w.ratio g x ≤ w g := by
  apply (div_le_iff₀ (w.pos _)).mpr
  simpa using w.mul g (g⁻¹ * x)

lemma error (g x) : |w.ratio g x - 1| ≤ w g - 1 := by
  apply abs_sub_le_iff.mpr
  refine ⟨sub_le_sub_right (w.ratio_le g x) _, ?_⟩
  have h : 1 ≤ w g * w.ratio g x := by
    rw [ratio, ← mul_div_assoc, one_le_div (w.pos _)]
    simpa only [w.inv] using w.mul g⁻¹ x
  rcases le_total 1 (w.ratio g x) with hr|hr
  · exact (sub_nonpos.mpr hr).trans (sub_nonneg.mpr (w.one_le _))
  nlinarith [w.one_le g]

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsMulLeftInvariant]
local notation "H" => Lp ℂ 2 μ

def shift (g : G) (v : H) : H :=
  Lp.compMeasurePreserving _ (measurePreserving_mul_left μ g⁻¹) v

lemma norm_shift (g : G) (v : H) : ‖shift g v‖ = ‖v‖ :=
  Lp.norm_compMeasurePreserving ..

lemma ae_shift (g : G) (v : H) :
    ∀ᵐ x ∂μ, shift g v x = v (g⁻¹ * x) :=
  Lp.coeFn_compMeasurePreserving ..

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
lemma ratio_norm (g x) (z : ℂ) :
    ‖(w.ratio g x : ℂ) * z‖ ≤ w g * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (w.ratio_pos g x)]
  exact mul_le_mul_of_nonneg_right (w.ratio_le _ _) (norm_nonneg _)

lemma memLp (g) (v : H) :
    MemLp (fun x => (w.ratio g x : ℂ) * shift g v x) 2 μ := by
  refine (Lp.memLp (shift g v)).of_le_mul ?_ (.of_forall fun _ => w.ratio_norm ..)
  have h : Continuous (fun x => (w.ratio g x : ℂ)) :=
    Complex.continuous_ofReal.comp (w.continuous.div
      (w.continuous.comp (continuous_const (y := g⁻¹) |>.mul continuous_id))
      (fun _ => (w.pos _).ne'))
  exact h.aestronglyMeasurable.mul (Lp.memLp _).aestronglyMeasurable

def act (g : G) (v : H) : H :=
  (w.memLp g v).toLp _

lemma ae_act (g) (v : H) :
    ∀ᵐ x ∂μ, w.act g v x = (w.ratio g x : ℂ) * shift g v x :=
  (w.memLp g v).coeFn_toLp

lemma ae (g) (v : H) :
    ∀ᵐ x ∂μ, w.act g v x = (w.ratio g x : ℂ) * v (g⁻¹ * x) := by
  filter_upwards [w.ae_act g v, ae_shift g v] with x h h'
  rw [h, h']

lemma norm_act (g) (v : H) : ‖w.act g v‖ ≤ w g * ‖v‖ := by
  rw [← norm_shift g v]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [w.ae_act g v] with x h
  rw [h]
  exact w.ratio_norm ..

lemma act_add (g) (u v : H) :
    w.act g (u + v) = w.act g u + w.act g v := by
  apply Lp.ext
  filter_upwards [w.ae g (u + v), w.ae g u, w.ae g v, Lp.coeFn_add (w.act g u) (w.act g v),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (Lp.coeFn_add u v)]
    with x h1 h2 h3 h4 h5
  simp only [h4, h1, h5, Pi.add_apply, h2, h3, mul_add]

lemma act_smul (g) (c : ℂ) (v : H) :
    w.act g (c • v) = c • w.act g v := by
  apply Lp.ext
  filter_upwards [w.ae g (c • v), w.ae g v, Lp.coeFn_smul c (w.act g v),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (Lp.coeFn_smul c v)]
    with x h1 h2 h3 h4
  simp only [h3, h1, h4, Pi.smul_apply, h2, smul_eq_mul, mul_left_comm]

def actCLM (g : G) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := w.act g
      map_add' := w.act_add g
      map_smul' := w.act_smul g } _ (w.norm_act g)

lemma act_one (v : H) : w.act 1 v = v := by
  apply Lp.ext
  filter_upwards [w.ae 1 v] with x h
  simpa [ratio, (w.pos x).ne'] using h

lemma act_mul (g h : G) (v : H) :
    w.act (g * h) v = w.act g (w.act h v) := by
  apply Lp.ext
  filter_upwards [w.ae (g * h) v, w.ae g (w.act h v),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (w.ae h v)]
    with x h1 h2 h3
  have e : w.ratio (g*h) x = w.ratio g x * w.ratio h (g⁻¹*x) := by
    simp [ratio, mul_assoc, div_mul_div_cancel₀ (w.pos _).ne']
  rw [h1, h2, h3, e, Complex.ofReal_mul, mul_inv_rev, mul_assoc, mul_assoc]

lemma norm_error (g) (v : H) :
    ‖w.act g v - shift g v‖ ≤ (w g - 1) * ‖v‖ := by
  rw [← norm_shift g v]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [w.ae_act g v, Lp.coeFn_sub (w.act g v) (shift g v)] with x h h'
  rw [h', Pi.sub_apply, h, ← sub_one_mul, norm_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (w.error ..) (norm_nonneg _)

variable [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

lemma continuous_shift (v : H) :
    Continuous (fun g => shift g v) := by
  let l : C(G × G, G) := ⟨_, continuous_fst.inv.mul continuous_snd⟩
  exact (continuous_const (y := v)).compMeasurePreservingLp
    l.curry.continuous (fun g => measurePreserving_mul_left μ g⁻¹) (by simp)

lemma tendsto_act (v : H) :
    Tendsto (fun g => w.act g v) (𝓝 1) (𝓝 v) := by
  have he : Tendsto (fun g => w.act g v - shift g v) (𝓝 1) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun g => w.norm_error g v) ?_
    simpa [w.unit] using (((w.continuous.tendsto 1).sub_const 1).mul_const ‖v‖)
  have hs : shift 1 v = v := by
    apply Lp.ext
    simpa using! ae_shift 1 v
  simpa [hs] using he.add ((continuous_shift v).tendsto 1)

lemma continuous_act (v : H) : Continuous (fun g => w.act g v) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have ht : Tendsto (fun h => h * g⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_id'.tendsto g).mul_const g⁻¹
  simpa only [ContinuousAt, Function.comp_def, ← act_mul, inv_mul_cancel_right]
    using (w.tendsto_act (w.act g v)).comp ht

variable (μ)

/-- Regular representation by left shifts adjusted by the weight. -/
def regular : HilbRep G where
  V := H
  ρ := {
    toFun := w.actCLM
    map_one' := ContinuousLinearMap.ext w.act_one
    map_mul' g h := ContinuousLinearMap.ext (w.act_mul g h) }
  continuous_ρ := w.continuous_act

end Weight

end OAI.NumberTheory.Langlands.AEB.Rapid
