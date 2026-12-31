module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.KerrTest
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Ops

/-!
# Integrating fields

Every jet is integrable in every test. Thus integrals of jets are always well-defined
(in complete target spaces) and linear.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Test

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra Filter
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open MeasureTheory

open SmoothBranching

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z : Zone} (μ : Test z)

/-- Integral of a field. -/
def total (f : Jet z E) : Hy E :=
  ∫ x, f.out x ∂μ.m

section
variable [UIdx]

omit [NormedSpace ℝ E] in
lemma integrable_continuousOn {f : V 4 → E} (h : ContinuousOn f z.set) :
    Integrable f μ.m := by
  let : IsFiniteMeasure μ.m := μ.finite
  rw [← Measure.restrict_eq_self_of_ae_mem μ.lives]
  exact h.integrableOn_compact z.compact

lemma integrable (f : Jet z E) : Integrable f.out μ.m :=
  μ.integrable_continuousOn f.continuousOn

/-- Integral as a linear map. -/
def totalL : Jet z E →ₗ[ℝ] E where
  toFun f := μ.total f
  map_add' f g := integral_add (μ.integrable f) (μ.integrable g)
  map_smul' c f := integral_smul c f.out

lemma total_zero : μ.total (0 : Jet z E) = 0 :=
  map_zero μ.totalL

lemma total_neg (f : Jet z E) : μ.total (-f) = -μ.total f :=
  map_neg μ.totalL f

lemma total_add (f g : Jet z E) : μ.total (f + g) = μ.total f + μ.total g :=
  map_add μ.totalL f g

lemma total_sub (f g : Jet z E) : μ.total (f - g) = μ.total f - μ.total g :=
  map_sub μ.totalL f g

lemma total_smul (c : ℝ) (f : Jet z E) : μ.total (c • f) = c • μ.total f :=
  map_smul μ.totalL c f

lemma total_sum {ι : Type*} (s : Finset ι) (f : ι → Jet z E) :
    μ.total (∑ i ∈ s, f i) = ∑ i ∈ s, μ.total (f i) :=
  map_sum μ.totalL f s

lemma total_const_smul (c : Hy ℝ) (f : Jet z E) :
    μ.total (Jet.const z c • f) = c • μ.total f :=
  integral_smul c f.out

lemma total_const_mul (c : Hy ℝ) (f : Jet z ℝ) :
    μ.total (Jet.const z c * f) = c * μ.total f :=
  μ.total_const_smul c f

lemma total_congr {f g : Jet z E} (h : ∀ᵐ x ∂μ.m, f.out x = g.out x) :
    μ.total f = μ.total g :=
  integral_congr_ae h

lemma total_eq_integral_rep (f : Jet z E) : μ.total f = ∫ x, f.rep x ∂μ.m :=
  integral_congr_ae (μ.lives.mono fun _ hx => (f.eqOn hx).symm)

end

/-! ### Probe bounds for integrals -/

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hrel : GRel R b]
include hrel

theorem total_bound (f : Jet z E) {r : Hy ℝ}
    (h : ∀ᶠ p in μ.probes, R ‖f p.x‖ (r * p.A ^ 2)) :
    R ‖μ.total f‖ r :=
  ((μ.l1_iff f.run).mpr h).lintegral

theorem total_real (f : Jet z ℝ) {r : Hy ℝ}
    (h : ∀ᶠ p in μ.probes, R (f p.x) (r * p.A ^ 2)) :
    R (μ.total f) r := by
  apply GBound.lintegral_real
  refine (μ.l1_iff f.run).mpr ?_
  exact h.mono fun _ hp => GRel.pre (b.of_bound (abs_same _).1) hp

theorem total_bound_one (f : Jet z E)
    (h : ∀ᶠ p in μ.probes, R ‖f p.x‖ (p.A ^ 2)) :
    R ‖μ.total f‖ 1 := by
  apply μ.total_bound f
  simpa only [one_mul]

theorem total_real_one (f : Jet z ℝ)
    (h : ∀ᶠ p in μ.probes, R (f p.x) (p.A ^ 2)) :
    R (μ.total f) 1 := by
  apply μ.total_real f
  simpa only [one_mul]

omit hrel

lemma integrable_sq [UIdx] (f : Jet z E) :
    Integrable (fun x => ‖f.out x‖ ^ 2) μ.m :=
  μ.integrable_continuousOn (f.continuousOn.norm.pow _)

/-- L² norm. -/
def norm2 (f : Jet z E) : Hy ℝ :=
  (Gauge.L2 μ.m).norm f.out

theorem norm2_eq [UIdx] (f : Jet z E) :
    μ.norm2 f = √(∫ x, ‖f.out x‖ ^ 2 ∂μ.m) :=
  Gauge.L_norm (p := .two) (μ.integrable_sq f)

theorem norm2_sq [UIdx] (f : Jet z E) :
    μ.norm2 f ^ 2 = ∫ x, ‖f.out x‖ ^ 2 ∂μ.m :=
  Gauge.L2_norm_sq (μ.integrable_sq f)

theorem norm2_nonneg [UIdx] (f : Jet z E) : 0 ≤ μ.norm2 f :=
  Gauge.L_valid.norm_nonneg _

include hrel

theorem norm2_iff (f : Jet z E) {r : Hy ℝ} :
    R (μ.norm2 f) r ↔ ∀ᶠ p in μ.probes, R ‖f p.x‖ (r * p.A) := by
  have mem : Ev ((Gauge.L2 μ.m).mem f.out) :=
    .of_forall ⟨_, Gauge.ball.lof_integrable_sq (μ.integrable_sq f)⟩
  rw [← μ.l2_iff f.run]
  change _ ↔ GBound R (Gauge.L2 μ.m) f.out r
  rw [EvValid.iff (Ev.of_forall Gauge.L_valid), and_iff_right mem]
  exact Iff.rfl

theorem norm2_one_iff (f : Jet z E) :
    R (μ.norm2 f) 1 ↔ ∀ᶠ p in μ.probes, R ‖f p.x‖ p.A := by
  rw [norm2_iff (R := R)]; simp only [one_mul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Test
