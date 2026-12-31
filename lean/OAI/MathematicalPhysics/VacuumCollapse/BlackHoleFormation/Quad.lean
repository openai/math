module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Pairs of secants

To prove a function is continuously differentiable, we can show that its action
on infinitesimal secant quotients depends at standard part only on the base point
and direction. That way we prove differentiability and continuity of the derivative
at once, and can handle auxiliary choices and compositions without introducing
standard variational fields at every stage.

A quadruple in this file is a pair of secants thought of at the **same** infinitesimal
scale. We call it loose if both have finite slopes and all points agree at standard part;
more precisely, the two difference quotients have standard parts, not necessarily the same,
and all four values have the same standard part. Their discrepancy at standard part
is called the defect. The quadruple is smooth if loose with zero defect.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

public section
noncomputable section

open Filter Topology SmoothBranching.Ultra

/-- The first index labels the secant and the second labels the endpoint. -/
abbrev Four := Bool × Bool

/-- An infinitesimal scale, for comparing pairs of secants. -/
structure Quad where
  ε : Hy ℝ
  pos : Ev (0 < ε)
  small : ε ≺ 1

namespace Quad
variable (θ : Quad) {E : Type*}

@[expose] def slope [Sub E] [SMul ℝ E] (q : Hy (Four → E)) (i : Bool) : Hy E :=
  θ.ε⁻¹ • (q (i, true) - q (i, false))

/-- Common limit of the four points. -/
def limit [TopologicalSpace E] [Nonempty E] (q : Hy (Four → E)) : E :=
  limUnder uf (fun j => @q j (false, false))

lemma limit_eq_of_near [TopologicalSpace E] [T2Space E] [Nonempty E] {q : Hy (Four → E)} {x : E}
    (h : Near (𝓝 x) (q (false, false))) : limit q = x :=
  h.tendsto.limUnder_eq

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Secant slope at standard part. -/
def sec (q : Hy (Four → E)) (i : Bool) : E :=
  let x : Hy E := θ.slope q i
  limUnder uf @x

/-- Defect: discrepancy of secant slopes. -/
@[expose] def delta (q : Hy (Four → E)) : E :=
  θ.sec q true - θ.sec q false

/-- A quadruple with common zeroth order limit and converging slopes on each side. -/
structure Loose (q : Hy (Four → E)) : Prop where
  near (a : Four) : Near (𝓝 (limit q)) (q a)
  secant (i : Bool) : Near (𝓝 (θ.sec q i)) (θ.slope q i)

/-- A loose quadruple with vanishing defect. -/
structure Smooth (q : Hy (Four → E)) : Prop extends θ.Loose q where
  zero : θ.delta q = 0

lemma near_zero : Near (𝓝 0) θ.ε :=
  near_zero_iff.mpr θ.small

variable {θ} {q : Hy (Four → E)}

lemma sec_eq_of_near {i : Bool} {v : E} (h : Near (𝓝 v) (θ.slope q i)) : θ.sec q i = v :=
  h.tendsto.limUnder_eq

lemma Loose.of_near {x : E}
    (h : ∀ a : Four, Near (𝓝 x) (q a))
    (g : ∀ i, ∃ v : E, Near (𝓝 v) (θ.slope q i)) : θ.Loose q where
  near a := by
    have : limit q = x := (h (false, false)).tendsto.limUnder_eq
    rw [this]
    exact h a
  secant i := by
    obtain ⟨_, hv⟩ := g i
    rwa [sec_eq_of_near hv]

lemma Loose.limit_eq (hq : θ.Loose q) {x : E} {a : Four}
    (h : Near (𝓝 x) (q a)) : limit q = x :=
  (hq.near a).unique h

lemma Smooth.of_near {x v : E}
    (h : ∀ a : Four, Near (𝓝 x) (q a))
    (g : ∀ i, Near (𝓝 v) (θ.slope q i)) : θ.Smooth q where
  toLoose := .of_near h fun i => ⟨_, g i⟩
  zero := by rw [delta, sec_eq_of_near (g true), sec_eq_of_near (g false), sub_self]

lemma Smooth.sec_const (hq : θ.Smooth q) (i j : Bool) :
    θ.sec q i = θ.sec q j := by
  have h := sub_eq_zero.mp hq.zero
  cases i <;> cases j <;> simp only [h]

lemma rate_iff (i : Bool) :
    ‖q (i, true) - q (i, false)‖ ≲ θ.ε ↔
      ∃ C, Ev (‖θ.slope q i‖ ≤ C) := by
  have h (C) : Ev (‖θ.slope q i‖ ≤ C ↔
      |‖q (i, true) - q (i, false)‖| ≤ C * |θ.ε|) := by
    filter_upwards [θ.pos] with _ hi
    rw [slope, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hi, abs_norm,
      inv_mul_le_iff₀ hi, mul_comm C]
  constructor
  · rintro ⟨C, _, H⟩
    use C
    filter_upwards [H, h C] with _ H h using h.mpr H
  · rintro ⟨C, H⟩
    apply Bound.of_at C
    filter_upwards [H, h C] with _ H h using h.mp H

lemma Loose.rate (hq : θ.Loose q) (i : Bool) :
    ‖q (i, true) - q (i, false)‖ ≲ θ.ε :=
  (rate_iff _).mpr (hq.secant i).tendsto.norm.isBoundedUnder_le

lemma Loose.of_bound [ProperSpace E] {x : E} (h : ∀ a : Four, Near (𝓝 x) (q a))
    (g : ∀ i : Bool, ‖q (i, true) - q (i, false)‖ ≲ θ.ε) : θ.Loose q := by
  apply Loose.of_near h
  intro i
  obtain ⟨C, hc⟩ := (rate_iff _).mp (g i)
  have hball : Ev (θ.slope q i ∈ Metric.closedBall (0 : E) C) := by
    simpa only [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨v, -, hv⟩ := near_of_isCompact (isCompact_closedBall ..) hball
  exact ⟨v, hv⟩

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F}

/-- Passing a scaled secant limit through a strictly differentiable map. -/
lemma scaled_tendsto {ι : Type*} {l : Filter ι} {x y : ι → E} {x₀ v : E} {b : ι → ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 x₀))
    (hv : Tendsto (fun i => b i • (x i - y i)) l (𝓝 v))
    (hf : HasStrictFDerivAt f f' x₀) :
    Tendsto (fun i => b i • (f (x i) - f (y i))) l (𝓝 (f' v)) := by
  have ho := (hasStrictFDerivAt_iff_isLittleO.mp hf).comp_tendsto (hx.prodMk_nhds hy)
  have hm := (Asymptotics.isBigO_refl b l).smul_isLittleO ho
  have hz : Tendsto (fun i => b i • (f (x i) - f (y i) - f' (x i - y i))) l (𝓝 0) :=
    hm.norm_right.tendsto_zero_of_tendsto hv.norm
  simpa only [smul_sub, Function.comp_def, map_sub, map_smul, sub_add_cancel, zero_add] using
    hz.add ((f'.continuous.tendsto _).comp hv)

lemma Loose.slope_map (hq : θ.Loose q) (hf : HasStrictFDerivAt f f' (limit q)) (i : Bool) :
    Near (𝓝 (f' (θ.sec q i))) (θ.slope (fun a => f (q a)) i) :=
  scaled_tendsto (hq.near (i, true)).tendsto (hq.near (i, false)).tendsto
    (hq.secant i).tendsto hf

lemma Loose.map (hq : θ.Loose q) (hf : HasStrictFDerivAt f f' (limit q)) :
    θ.Loose (fun a => f (q a)) :=
  .of_near (fun a => (hq.near a).map_nhds hf.continuousAt)
    fun i => ⟨_, hq.slope_map hf i⟩

lemma Loose.sec_map (hq : θ.Loose q) (hf : HasStrictFDerivAt f f' (limit q)) (i : Bool) :
    θ.sec (fun a => f (q a)) i = f' (θ.sec q i) :=
  sec_eq_of_near (hq.slope_map hf i)

lemma Loose.delta_map (hq : θ.Loose q) (hf : HasStrictFDerivAt f f' (limit q)) :
    θ.delta (fun a => f (q a)) = f' (θ.delta q) := by
  rw [delta, delta, hq.sec_map hf, hq.sec_map hf, map_sub]

lemma Smooth.map (hq : θ.Smooth q) (hf : HasStrictFDerivAt f f' (limit q)) :
    θ.Smooth (fun a => f (q a)) where
  toLoose := hq.toLoose.map hf
  zero := by rw [hq.toLoose.delta_map hf, hq.zero, map_zero]

lemma Loose.post (hq : θ.Loose q) (hf : ContDiffAt ℝ 1 f (limit q)) :
    θ.Loose (fun a => f (q a)) := hq.map (hf.hasStrictFDerivAt one_ne_zero)

lemma Smooth.post (hq : θ.Smooth q) (hf : ContDiffAt ℝ 1 f (limit q)) :
    θ.Smooth (fun a => f (q a)) := hq.map (hf.hasStrictFDerivAt one_ne_zero)

variable {r : Hy (Four → F)}

lemma Loose.prod (hq : θ.Loose q) (hr : θ.Loose r) :
    θ.Loose (fun a => (q a, r a)) :=
  .of_near (fun a => (hq.near a).prodMk (hr.near a))
    fun i => ⟨_, (hq.secant i).prodMk (hr.secant i)⟩

lemma Loose.limit_prod (hq : θ.Loose q) (hr : θ.Loose r) :
    limit (fun a => (q a, r a)) = (limit q, limit r) :=
  limit_eq_of_near ((hq.near (false, false)).prodMk (hr.near (false, false)))

lemma Loose.sec_prod (hq : θ.Loose q) (hr : θ.Loose r) (i : Bool) :
    θ.sec (fun a => (q a, r a)) i = (θ.sec q i, θ.sec r i) :=
  sec_eq_of_near ((hq.secant i).prodMk (hr.secant i))

lemma Loose.delta_prod (hq : θ.Loose q) (hr : θ.Loose r) :
    θ.delta (fun a => (q a, r a)) = (θ.delta q, θ.delta r) := by
  rw [delta, hq.sec_prod hr, hq.sec_prod hr]
  rfl

lemma Smooth.prod (hq : θ.Smooth q) (hr : θ.Smooth r) :
    θ.Smooth (fun a => (q a, r a)) where
  toLoose := hq.toLoose.prod hr.toLoose
  zero := by
    rw [hq.toLoose.delta_prod hr.toLoose, hq.zero, hr.zero]
    rfl

lemma Smooth.fst {p : Hy (Four → E × F)} (hp : θ.Smooth p) :
    θ.Smooth (fun a => (p a).1) :=
  hp.map (ContinuousLinearMap.fst ℝ E F).hasStrictFDerivAt

lemma Smooth.snd {p : Hy (Four → E × F)} (hp : θ.Smooth p) :
    θ.Smooth (fun a => (p a).2) :=
  hp.map (ContinuousLinearMap.snd ℝ E F).hasStrictFDerivAt
end

lemma Smooth.of_trivial {x : E}
    (h : ∀ a : Four, Near (𝓝 x) (q a))
    (g : ∀ i, Ev (q (i, true) = q (i, false))) : θ.Smooth q := by
  refine Smooth.of_near (v := 0) h fun i => (.congr (.const _) ?_)
  filter_upwards [g i] with _ hi
  rw [slope, hi, sub_self, smul_zero]

lemma Smooth.const (x : E) : θ.Smooth (fun _ => x) :=
  .of_trivial (fun _ => .const x) fun _ => .of_forall rfl

section
variable {p : Hy (Four → E)}

lemma Loose.slope_congr (hq : θ.Loose q) (h : ∀ a, Ev (q a = p a)) (i : Bool) :
    Near (𝓝 (θ.sec q i)) (θ.slope p i) := by
  apply (hq.secant i).congr
  filter_upwards [h (i, true), h (i, false)] with _ h₁ h₂
  rw [slope, slope, h₁, h₂]

lemma Loose.congr (hq : θ.Loose q) (h : ∀ a, Ev (q a = p a)) : θ.Loose p :=
  .of_near (fun a => (hq.near a).congr (h a)) fun i => ⟨_, hq.slope_congr h i⟩

lemma Loose.sec_congr (hq : θ.Loose q) (h : ∀ a, Ev (q a = p a)) (i : Bool) :
    θ.sec q i = θ.sec p i :=
  (sec_eq_of_near (hq.slope_congr h i)).symm

lemma Loose.delta_congr (hq : θ.Loose q) (h : ∀ a, Ev (q a = p a)) :
    θ.delta q = θ.delta p := by
  rw [delta, delta, hq.sec_congr h, hq.sec_congr h]

lemma Smooth.congr (hq : θ.Smooth q) (h : ∀ a, Ev (q a = p a)) : θ.Smooth p where
  toLoose := hq.toLoose.congr h
  zero := (hq.toLoose.delta_congr h).symm.trans hq.zero
end

end Quad

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
