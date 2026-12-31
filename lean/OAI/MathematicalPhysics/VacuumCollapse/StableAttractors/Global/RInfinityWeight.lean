module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Sqrt

/-!
# Fourth-root parametrization

At rough competing collars the Christoffel symbols may blow up like
`Ω^(-1/2)`. To shoot null geodesics transversely up to the edge, we
parametrize by `t = Ω^(1/4)`, gaining a factor `Ω^(3/4)`. The weighted
symbols extend continuously by zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

/-- Local boundedness of `√Ω Γ`; no condition for `Ω ≤ 0`. -/
def HalfBound (g : X 4 → Mat 4) (o : X 4 → ℝ) (x : X 4) : Prop :=
  ∃ C, ∀ᶠ y in 𝓝 x, √(o y) * ‖christ g y‖ ≤ C

theorem halfBound {g : X 4 → Mat 4} {o : X 4 → ℝ} {x : X 4}
    (hg : MetricAt 1 g x) (ho : ContinuousAt o x) :
    HalfBound g o x := by
  have c := (christ_reg (k := 0) hg.reg hg.det).continuousAt
  exact ⟨_, (ho.sqrt.mul c.norm).eventually (ge_mem_nhds (lt_add_one _))⟩

namespace Quarter

def root (r : ℝ) := √(√r)
def speed (r : ℝ) := 4 * root r ^ 3

lemma continuous_root : Continuous root :=
  Real.continuous_sqrt.sqrt

lemma maps_root {b : ℝ} (hb : 0 ≤ b) : MapsTo root (Icc 0 (b^4)) (Icc 0 b) := by
  intro s hs
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨hb, ?_⟩⟩
  exact Real.sqrt_le_iff.mpr ⟨sq_nonneg b, by rw [← pow_mul]; exact hs.2⟩

lemma sq (s : ℝ) : root s ^ 2 = √s := Real.sq_sqrt (Real.sqrt_nonneg _)

lemma deriv_root {s : ℝ} (hs : 0 < s) : HasDerivAt root (speed s)⁻¹ s := by
  refine ((Real.hasDerivAt_sqrt hs.ne').sqrt (Real.sqrt_pos_of_pos hs).ne').congr_deriv ?_
  rw [div_div, one_div, speed, pow_succ, sq, root]
  congr 1
  ring

lemma speed_pos {s : ℝ} (hs : 0 < s) : 0 < speed s := by
  unfold speed root
  positivity

variable {g : X 4 → Mat 4} {o : X 4 → ℝ} {x : X 4}

lemma weighted (hb : HalfBound g o x) (c : ContinuousAt o x)
    (hg : 0 < o x → MetricAt 1 g x) :
    ContinuousAt (fun y => speed (o y) • christ g y) x := by
  have d := continuous_root.continuousAt.comp c
  rcases lt_or_ge 0 (o x) with h|h
  · exact (continuousAt_const.mul (d.pow 3)).smul
      (christ_reg (k := 0) (hg h).reg (hg h).det).continuousAt
  have e : root (o x) = 0 := by simp [root, Real.sqrt_eq_zero_of_nonpos h]
  obtain ⟨C, hc⟩ := hb
  rw [ContinuousAt, show speed (o x) = 0 by simp [speed, e], zero_smul]
  have lim : Tendsto (fun y => 4 * root (o y) * C) (𝓝 x) (𝓝 0) := by
    simpa [e] using (d.tendsto.const_mul 4).mul_const C
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hc] with y hy
  have nn : 0 ≤ root (o y) := Real.sqrt_nonneg _
  rw [norm_smul, speed, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    pow_succ', sq, ← mul_assoc, mul_assoc (4 * _)]
  exact mul_le_mul_of_nonneg_left hy (by positivity)

lemma conn_weighted (hb : HalfBound g o x) (c : ContinuousAt o x)
    (hg : 0 < o x → MetricAt 1 g x) (v : X 4) :
    ContinuousAt (fun z : X 4 × X 4 => speed (o z.1) • conn g z.1 z.2) (x, v) := by
  have h := (weighted hb c hg).comp (f := Prod.fst) (x := (x,v)) continuousAt_fst
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  simp only [conn, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc, ContinuousAt]
  refine tendsto_finsetSum _ fun a _ => ?_
  have p := continuousAt_pi.mp (continuousAt_pi.mp (continuousAt_pi.mp h i) a) j
  have r : ContinuousAt Prod.snd (x,v) := continuousAt_snd
  exact (p.mul (continuousAt_pi.mp r a)).tendsto

end Quarter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global
