module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FinitePunctures
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.AtInfinity

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Growth in the fiberVariation

Simple bounds with explicit Laurent degree control.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)
variable {p : B.H.Pt} {Y : Type} [TopologicalSpace Y] (V : View G p Y)

lemma cloud_far : Tendsto (fun y => (V.z y)⁻¹) (L.fiberVariation V).far (𝓝 0) :=
  tendsto_inv₀_cobounded.comp (f := V.z) (by rw [Metric.cobounded_eq_cocompact]; exact tendsto_comap)

lemma bounded_bell {x} (hx : Plus x) :
    (L.fiberVariation V).Bounded fun y => L.bell V y x := by
  intro c _
  let f (z) := fun i => (LaurentPolynomial.trunc (x i)).eval z
  have a : ContinuousAt f c := continuousAt_pi.mpr fun i => (analytic_poly _ _).continuousAt
  refine ⟨‖f c‖+1, ?_⟩
  filter_upwards [(a.norm.tendsto.comp tendsto_comap).eventually
    (gt_mem_nhds (lt_add_one ‖f c‖))] with y hy
  rw [bell_eq,mulVec_mulVec,Units.inv_mul, one_mulVec,
    show evalColumn (V.z y) x = f (V.z y) from funext fun i => laurentEval_trunc (V.nz y) (hx i)]
  exact le_of_lt hy

lemma moderate_bell (x) :
    (L.fiberVariation V).Moderate fun y => L.bell V y x := by
  let f (t) := fun i => (turn (x i) (radius x)).eval t
  have a : ContinuousAt f 0 := continuousAt_pi.mpr fun i => (analytic_poly _ _).continuousAt
  refine ⟨radius x,‖f 0‖+1,?_⟩
  filter_upwards [(a.norm.tendsto.comp (L.cloud_far V)).eventually
    (gt_mem_nhds (lt_add_one ‖f 0‖))] with y hy
  have e : evalColumn (V.z y) x = V.z y ^ (radius x) • f (V.z y)⁻¹ := by
    ext i; unfold f
    rw [evalColumn_apply,Pi.smul_apply,turn_eval ((radius_cap x).2 i) (inv_ne_zero (V.nz y)),
      zpow_natCast, inv_pow, inv_inv, smul_eq_mul,
      mul_inv_cancel_left₀ (pow_ne_zero _ (V.nz y))]
  rw [bell_eq,mulVec_mulVec,Units.inv_mul, one_mulVec,e,norm_smul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hy) (pow_nonneg (norm_nonneg _) _)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

lemma cloud_good : (L.fiberVariation V).Good where
  cover := by rw [show (L.fiberVariation V).z = V.z from rfl, V.range_z]; exact V.plane_cover
  finite := V.finite
  hol e := (h.cloud_der V (V.branch_glow e)).differentiableAt
  integral _ _ := h.cloud_integral V
  isom _ _ := h.cloud_isom V
  sign := h.coeff.sign
  flag _ _ := h.cloud_flag V
  horizontal e := horizontal h.coeff (V.branch_glow e).toGlass
  anti _ := h.coeff.anti _
  log := h.finite_log V
  infinity := h.log_infinity V

lemma laws : (L.fiberVariation V).Laws := h.pos _ (h.cloud_good V)

lemma far_bound {x} (hx : Wt L.K.δ x G.d) :
    ∃ K : ℝ, ∀ᶠ y in (L.fiberVariation V).far,
      ‖V.z y • ((((L.fiberVariation V).atInfinity y)⁻¹).val *ᵥ L.note V y x)‖ ≤ K := by
  refine ⟨‖L.flip p x 0‖+1,?_⟩
  filter_upwards [((h.analytic_flip p x).continuousAt.norm.tendsto.comp
    (L.cloud_far V)).eventually (gt_mem_nhds (lt_add_one _))] with y hy
  rw [← mulVec_smul, ← h.infinity_flip V y hx, mulVec_mulVec, Units.inv_mul, one_mulVec]
  exact le_of_lt hy

lemma near_bound (s : ¬ Geometry.Edge p) {x} (hx : Plus x)
    {c} (hc : c ∉ Set.range V.z) :
    ∃ K : ℝ, ∀ᶠ y in (L.fiberVariation V).near c,
      ‖(V.z y - c) • ((((L.fiberVariation V).P y)⁻¹).val *ᵥ L.note V y x)‖ ≤ K := by
  obtain ⟨b,e,d⟩ := simple_factor V hc
  let f (z) := fun i => (b.eval z)⁻¹ * (LaurentPolynomial.trunc (x i)).eval z
  have n := h.geom.simple _ _ (root_of V hc) (fun a => s a.1)
  rw [d] at n
  have a : ContinuousAt f c := continuousAt_pi.mpr fun i =>
    (((analytic_poly b c).inv n).mul (analytic_poly _ _)).continuousAt
  refine ⟨‖f c‖+1,?_⟩
  filter_upwards [(a.norm.tendsto.comp tendsto_comap).eventually
    (gt_mem_nhds (lt_add_one ‖f c‖))] with y hy
  rw [note_eq,bell_eq,mulVec_smul,mulVec_mulVec, Units.inv_mul, one_mulVec,
    smul_smul,e,eval_mul,eval_sub,eval_X,eval_C,mul_inv,
    mul_inv_cancel_left₀ (sub_ne_zero.mpr (fun e => hc ⟨y,e⟩))]
  rw [show _ • evalColumn (V.z y) x = f (V.z y) by
    ext i; rw [Pi.smul_apply,evalColumn_apply,laurentEval_trunc (V.nz y) (hx i)]; rfl]
  exact le_of_lt hy
