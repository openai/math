module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ideal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Monoid.Defs

/-!
# Positive cone ideal-valued integration

Contact ideal is additive (to product) and mass-preserving.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open MeasureTheory

variable {R : Arith} {X : Type*} [MeasurableSpace X]

/-- Positive integrable cone (use nonnegative representatives). -/
structure InCone (μ : Measure X) (f : X → ℝ) : Prop where
  nonneg : 0 ≤ f
  integrable : Integrable f μ

/-- A mass-preserving ideal assignment on the positive cone. -/
structure IdealLaw (μ : Measure X) (I : (X → ℝ) → Ideal R) : Prop where
  add : ∀ {f g}, InCone μ f → InCone μ g → I (f + g) = I f * I g
  mass : ∀ {f}, InCone μ f → (I f).mass = ∫ x, f x ∂μ


/-- Metric/order interface used for the L¹ extension.
Completeness when assumed is a separate typeclass. -/
class IdealMetric (R : Arith) : Prop extends ContinuousMul (Ideal R),
    OrderClosedTopology (Ideal R) where
  continuous_mass : Continuous (Ideal.mass (R := R))
  mul_le_left (I J : Ideal R) : I * J ≤ I
  edist_of_le {I J : Ideal R} : I ≤ J →
    edist I J = ENNReal.ofReal (I.mass - J.mass)
  mass_one : (1 : Ideal R).mass = 0
  mass_anti : Antitone (Ideal.mass (R := R))

namespace Ideal
export IdealMetric (continuous_mass mul_le_left edist_of_le mass_one mass_anti)

theorem le_one (I : Ideal R) : I ≤ 1 := I.le_unit

theorem eq_of_mass_le [IdealMetric R] {I J : Ideal R} (h : I ≤ J)
    (g : I.mass ≤ J.mass) : I = J := by
  apply edist_eq_zero.mp
  rw [edist_of_le h, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr g)]

theorem eq_one [IdealMetric R] {I : Ideal R} (h : I.mass = 0) : I = 1 :=
  eq_of_mass_le I.le_one (by rw [h, mass_one])

end Ideal

namespace InCone

variable {μ : Measure X} {f g : X → ℝ}

theorem zero : InCone μ 0 := ⟨le_rfl, integrable_zero ..⟩

theorem add (hf : InCone μ f) (hg : InCone μ g) : InCone μ (f + g) :=
  ⟨add_nonneg hf.nonneg hg.nonneg, hf.integrable.add hg.integrable⟩
theorem sub (hf : InCone μ f) (hg : InCone μ g) (h : g ≤ f) : InCone μ (f - g) :=
  ⟨sub_nonneg.mpr h, hf.integrable.sub hg.integrable⟩

theorem sup (hf : InCone μ f) (hg : InCone μ g) : InCone μ (f ⊔ g) :=
  ⟨hf.nonneg.trans le_sup_left, hf.integrable.sup hg.integrable⟩

theorem smul (hf : InCone μ f) {c : ℝ} (h : 0 ≤ c) : InCone μ (c • f) :=
  ⟨fun x => mul_nonneg h (hf.nonneg x), hf.integrable.const_mul c⟩

end InCone

namespace IdealLaw
open scoped ENNReal

variable [IdealMetric R] {μ : Measure X} {I : (X → ℝ) → Ideal R} (h : IdealLaw μ I)
  {f g : X → ℝ}
include h

theorem zero : I 0 = 1 :=
  Ideal.eq_one ((h.mass .zero).trans (integral_zero ..))

theorem antitone (hf : InCone μ f) (hg : InCone μ g) (hle : f ≤ g) :
    I g ≤ I f := by
  rw [← add_sub_cancel f g, h.add hf (hg.sub hf hle)]
  exact Ideal.mul_le_left _ _

theorem ae_antitone (hf : InCone μ f) (hg : InCone μ g) (hle : f ≤ᵐ[μ] g) :
    I g ≤ I f := by
  refine le_trans ?_ (h.antitone hf (hf.sup hg) le_sup_left)
  refine (Ideal.eq_of_mass_le (h.antitone hg (hf.sup hg) le_sup_right) ?_).ge
  rw [h.mass (hf.sup hg), h.mass hg]
  exact (integral_congr_ae (hle.mono fun _ hx => sup_eq_right.mpr hx)).le
theorem congr (hf : InCone μ f) (hg : InCone μ g) (he : f =ᵐ[μ] g) :
    I f = I g :=
  (h.ae_antitone hg hf he.ge).antisymm (h.ae_antitone hf hg he.le)

omit h in
theorem contract_aux (hf : InCone μ f) (hg : InCone μ g) (a b c : R.Ideal)
    (ca : c ≤ a) (cb : c ≤ b)
    (ma : a.mass = ∫ x, f x ∂μ) (mb : b.mass = ∫ x, g x ∂μ)
    (mc : c.mass = ∫ x, max (f x) (g x) ∂μ) :
    edist a b ≤ ENNReal.ofReal (∫ x, ‖f x - g x‖ ∂μ) := by
  refine (edist_triangle a c b).trans ?_
  rw [edist_comm a, Ideal.edist_of_le ca, Ideal.edist_of_le cb,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (Ideal.mass_anti ca))
      (sub_nonneg.mpr (Ideal.mass_anti cb)),
    ma, mb, mc]
  have i : Integrable (fun x => max (f x) (g x)) μ := (hf.sup hg).integrable
  rw [← integral_sub' i hf.integrable, ← integral_sub' i hg.integrable,
    ← integral_add (i.sub hf.integrable) (i.sub hg.integrable)]
  exact (congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun x => by
    change max (f x) (g x) - f x + (max (f x) (g x) - g x) = ‖f x - g x‖
    rcases le_total (f x) (g x) with l|l
    · rw [max_eq_right l, Real.norm_of_nonpos (sub_nonpos.mpr l)]
      ring
    · rw [max_eq_left l, Real.norm_of_nonneg (sub_nonneg.mpr l)]
      ring))).le
theorem contract (hf : InCone μ f) (hg : InCone μ g) :
    edist (I f) (I g) ≤ ENNReal.ofReal (∫ x, ‖f x - g x‖ ∂μ) :=
  contract_aux hf hg _ _ (I (f ⊔ g)) (h.antitone hf (hf.sup hg) le_sup_left)
    (h.antitone hg (hf.sup hg) le_sup_right)
    (h.mass hf) (h.mass hg) (h.mass (hf.sup hg))

open Filter Topology in
theorem tendsto {ι : Type*} {l : Filter ι} {F : ι → X → ℝ}
    (hF : ∀ᶠ i in l, InCone μ (F i)) (hf : InCone μ f)
    (ht : Tendsto (fun i => ∫ x, ‖F i x - f x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => I (F i)) l (𝓝 (I f)) := by
  have k := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at k
  exact tendsto_iff_edist_tendsto_0.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds k (Eventually.of_forall fun _ => zero_le)
    (hF.mono fun _ h' => h.contract h' hf))

end IdealLaw
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
