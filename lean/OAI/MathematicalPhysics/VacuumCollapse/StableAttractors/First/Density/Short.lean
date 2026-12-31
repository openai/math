module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastCLM
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.CalcTiny
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SmoothStep
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp

/-!
# Tools for the short-step argument

Generic helpers in analysis (including for continuous linear maps);
sequence estimates; cutoffs, primitives and interval estimates.

Also `Budget.criterion`: an abstract density principle to reduce
the main evolution lemma to shrinking radial intervals.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density

noncomputable section
open scoped Price VPrice
set_option autoImplicit false

-- Here and through the proof: allow headroom for nested CLM instance terms.

set_option synthInstance.maxSize 512

open scoped Accelerate FastCLM
open Switchboard
open SmoothStep

section

/-! ## Calculus helpers -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Reg (k : ℕ∞) (f : E → F) := ContDiff ℝ k f
variable {k j : ℕ∞} {f : E → F}

theorem Reg.lower (h : Reg k f) (le : j ≤ k) : Reg j f :=
  h.of_le (WithTop.coe_le_coe.mpr le)

theorem Reg.at' (h : Reg k f) {x} : CAt k f x := h.contDiffAt

theorem Reg.der {u : ℝ → F} (h : Reg (k + 1) u) : Reg k (deriv u) :=
  ContDiff.deriv' h

theorem Reg.diff' (h : Reg k f) (le : 1 ≤ k) {x} : DifferentiableAt ℝ f x :=
  (Reg.lower h le).differentiable (by simp) x

theorem reg_of (h : ∀ x, CAt k f x) : Reg k f :=
  contDiff_iff_contDiffAt.mpr h

theorem along {x v : E} (h : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
  h.hasFDerivAt.hasLineDerivAt _

theorem unique_left {f g : ℝ → E} {f' g' y}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) (e : ∀ r ≤ y, f r = g r) : f' = g' := by
  rw [← hf.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic y)]
  exact (hg.hasDerivWithinAt.congr e (e _ le_rfl)).derivWithin (uniqueDiffWithinAt_Iic y)

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X ι] {x : X}

theorem pd_const_eval (j : ι) {A : X → E →L[ℝ] F} (h : DifferentiableAt ℝ A x) (u : E) :
    pd j (fun z => A z u) x = pd j A x u :=
  pd_clm j (ContinuousLinearMap.apply ℝ F u) h

theorem pd_profile (j : ι) {g : ℝ → E} {a : X → ℝ} {A : X → E →L[ℝ] F}
    (h : DifferentiableAt ℝ A x) (hg : DifferentiableAt ℝ g (a x))
    (ha : DifferentiableAt ℝ a x) :
    pd j (fun z => A z (g (a z))) x =
      pd j A x (g (a x)) + pd j a x • A x (deriv g (a x)) := by
  have d : DifferentiableAt ℝ (fun z => g (a z)) x := hg.comp x ha
  rw [pd_eval j h d, pd_chain j hg ha, deriv, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
end

/-- Preserving binary linear combinations. Convenient linearity predicate
(lets us justify bundling with just one equation). -/
def Linear {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E → F) : Prop :=
  ∀ (x y : E) (s t : ℝ), f (s • x + t • y) = s • f x + t • f y

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bundle a linear function of a finite-dimensional variable. -/
def cl (f : E → F) (h : Linear f) : E →L[ℝ] F :=
  let L : E →ₗ[ℝ] F := {
    toFun := f
    map_add' x y := by simpa only [one_smul] using h x y 1 1
    map_smul' s x := by simpa only [zero_smul, add_zero] using! h x x s 0 }
  ⟨L, L.continuous_of_finiteDimensional⟩

theorem cl_apply {f : E → F} (h : Linear f) (x : E) : cl f h x = f x := rfl

open Classical in
/-- Like cl, with fallback zero. -/
def liftL (f : E → F) := if h : Linear f then cl f h else 0

theorem liftL_apply {f : E → F} (h : Linear f) (x : E) : liftL f x = f x := by
  rw [liftL, dite_eq_left h, cl_apply]

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {k : ℕ∞} {x : D} {f : D → E →L[ℝ] F}

/-- Reconstruct CLM regularity from pointwise regularity. -/
theorem atL (h : ∀ y, CAt k (fun t => f t y) x) : CAt k f x := by
  let := Axes.ofBasis (Module.finBasis ℝ E)
  exact .of_columns fun i => h (axis E i)

theorem regL (h : ∀ y, Reg k (fun x => f x y)) : Reg k f :=
  reg_of fun _ => atL fun y => (h y).at'
end

/-!
## Asymptotic estimates

For asymptotic arguments we work with sequences along a fixed
non-principal ultrafilter (see `Calc.Cv`). In finite dimensions
(the main application), eventual boundedness is equivalent to convergence
(along this ultrafilter); see also `Calc.Tiny` for Bound, Tiny.
-/

open Filter Set Topology

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

theorem bound_clm {A : ℋ (E →L[ℝ] F)} (h : ∀ v : E, Bound (A v)) : Bound A := by
  let := Axes.ofBasis (Module.finBasis ℝ E)
  refine Bound.congr ?_ (Ev.all (sum_columnL A))
  exact .sum fun i _ => (h (axis E i)).map (columnL E F i)

theorem tiny_clm {A : ℋ (E →L[ℝ] F)} (h : ∀ v : E, Tiny (A v)) : Tiny A := by
  let := Axes.ofBasis (Module.finBasis ℝ E)
  refine Tiny.congr ?_ (Ev.all (sum_columnL A))
  exact .sum fun i _ => (h (axis E i)).map (columnL E F i)
end

/-- Locally uniformly tiny on punctured space. -/
def LocalTiny {X E : Type} [NormedAddCommGroup X] [NormedAddCommGroup E] (f : ℋ (X → E)) :=
  ∀ (x : ℋ X) ⦃x₀⦄, x₀ ≠ 0 → Cv x x₀ → Tiny (f x)

def bigSeq : ℋ ℝ := Cur.n + 1
def smallSeq : ℋ ℝ := bigSeq⁻¹

theorem bigSeq_pos [Cur] : 0 < bigSeq := by unfold bigSeq; positivity

theorem bigSeq_lim : Follows bigSeq atTop :=
  tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp follows_n)

theorem smallSeq_pos [Cur] : 0 < smallSeq := inv_pos.mpr bigSeq_pos
theorem smallSeq_tiny : Tiny smallSeq := tendsto_inv_atTop_zero.comp bigSeq_lim

/-! ## Cutoffs, approximation and primitives -/

open Real

section
variable {E : Type} [Zero E]

/-- Zero on the early side, including the endpoint a. -/
def Early (a : ℝ) (f : ℝ → E) := ∀ y ≤ a, f y = 0

theorem Early.mono {a b} {f : ℝ → E} (h : Early b f) (le : a ≤ b) : Early a f :=
  fun _ hy => h _ (hy.trans le)
end

/-- Bounded support on the radial line. -/
def Compact {E : Type} [Zero E] (f : ℝ → E) : Prop :=
  (∃ a, Early a f) ∧ ∃ b, ∀ y, b ≤ y → f y = 0

theorem Compact.of {E F : Type} [Zero E] [Zero F] {f : ℝ → E} {g : ℝ → F}
    (h : Compact f) (e : ∀ y, f y = 0 → g y = 0) :
    Compact g :=
  ⟨h.1.imp fun _ ha y hy => e y (ha y hy), h.2.imp fun _ hb y hy => e y (hb y hy)⟩

section
variable {E : Type} [NormedAddCommGroup E]
  {f : ℝ → E} {a : ℝ}

/-- Pay the current error through z to arrange zero there. -/
def trim (z : ℝ) (f : ℝ → E) (y : ℝ) := f y - f (min y z)

theorem trim_spec (z) (hf : Continuous f) {r} (hr : ∀ y ≤ z, ‖f y‖ ≤ r) :
    Continuous (trim z f) ∧ Early z (trim z f) ∧ ∀ y, ‖trim z f y - f y‖ ≤ r :=
  ⟨hf.sub (hf.comp (continuous_id.min continuous_const)),
    fun _ hy => by rw [trim, min_eq_left hy, sub_self],
    fun y => by simpa [trim] using hr _ (min_le_right y z)⟩

theorem Early.shift (h : Early a f) (hf : Continuous f) {ε} (he : 0 < ε) :
    ∃ b > a, ∃ g : ℝ → E, Continuous g ∧ Early b g ∧ ∀ y, ‖g y - f y‖ ≤ ε := by
  have e : ∀ᶠ y in 𝓝 a, ‖f y‖ ≤ ε :=
    hf.norm.continuousAt (ge_mem_nhds (by rwa [h _ le_rfl, norm_zero]))
  obtain ⟨b, hb, k⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds e)
  refine ⟨b, hb, _, trim_spec b hf fun y hy => ?_⟩
  rcases le_total y a with l | l
  · simpa [h _ l] using he.le
  · exact k ⟨l, hy⟩

variable [NormedSpace ℝ E]

theorem Early.approx (h : Early a f) (hf : Continuous f) {ε} (he : 0 < ε) {z} (hz : a < z) :
    ∃ b ∈ Ioc a z, ∃ g : ℝ → E, Reg ⊤ g ∧ Early b g ∧ ∀ y, ‖g y - f y‖ ≤ ε := by
  obtain ⟨b, hb, u, hu, hu0, e⟩ := h.shift hf (half_pos he)
  obtain ⟨g, hg, k, s⟩ := hu.exists_contDiff_approx ⊤ continuous_const (fun _ => half_pos he)
  refine ⟨min b z, ⟨lt_min hb hz, min_le_right ..⟩, g, hg, ?_, ?_⟩
  · intro y hy
    by_contra hn
    exact s hn (hu0 y (hy.trans (min_le_left ..)))
  · intro y
    vprice only [e y, k y]

/-- Cut off some distance *beyond* z. -/
def finish (z : ℝ) (f : ℝ → E) (y : ℝ) := (1 - step (z+1) (z+2) y) • f y

theorem finish_reg (z) {k} (hf : Reg k f) : Reg k (finish z f) :=
  (contDiff_const.sub (step_contDiff _ _)).smul hf

theorem finish_near {z y} (hy : y ≤ z) (f : ℝ → E) :
    finish z f =ᶠ[𝓝 y] f := by
  filter_upwards [ge_mem_nhds (hy.trans_lt (lt_add_one _))] with x hx
  rw [finish, step_zero (by linarith only) hx, sub_zero, one_smul]

theorem Early.finish (h : Early a f) (z) : Early a (finish z f) :=
  fun y hy => by rw [Density.finish, h _ hy, smul_zero]

theorem finish_compact (h : Early a f) (z) : Compact (finish z f) :=
  ⟨⟨_, h.finish z⟩, z+2, fun _ hy => by
    rw [finish, step_one (by linarith only) hy, sub_self, zero_smul]⟩

def prim (a : ℝ) (f : ℝ → E) (y : ℝ) := ∫ t in a..y, f t

theorem Early.prim (h : Early a f) {l} (hl : l ≤ a) : Early a (prim l f) := by
  intro y hy
  rw [Density.prim, intervalIntegral.integral_congr (g := fun _ => 0)
    (fun _ ht => h _ (ht.2.trans (max_le hl hy)))]
  simp

variable [CompleteSpace E]

theorem prim_has (a : ℝ) (hf : Continuous f) (y) : HasDerivAt (prim a f) (f y) y :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable ..)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem prim_der (a : ℝ) (hf : Continuous f) : deriv (prim a f) = f :=
  funext fun y => (prim_has a hf y).deriv

theorem prim_reg (a) {k} (hf : Reg k f) : Reg k (prim a f) := by
  apply Reg.lower (k := k + 1) _ le_self_add
  exact (contDiff_succ_iff_deriv (n := (k : WithTop ℕ∞))).mpr
    ⟨fun y => (prim_has a hf.continuous y).differentiableAt, by simp,
      by rwa [prim_der _ hf.continuous]⟩

theorem slide_der (T : ℝ) (hf : Continuous f) :
    HasDerivAt (fun v => ∫ t in 0..T, f (t + v)) (f T - f 0) 0 := by
  have e v : (∫ t in 0..T, f (t + v)) = prim 0 f (T + v) - prim 0 f v := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, prim, prim,
      intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable ..)
        (hf.intervalIntegrable ..)]
  simp only [e]
  simpa using!
    (((prim_has 0 hf (T + 0)).scomp 0 ((hasDerivAt_id' (0 : ℝ)).const_add T)).sub
      (prim_has 0 hf 0))

theorem reg_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞} {g : ℝ → F → E} {x} (a b : ℝ)
    (h : ∀ t, CAt k (Function.uncurry g) (t, x)) :
    CAt k (fun x => ∫ t in a..b, g t x) x :=
  contDiffAt_intervalIntegral fun t _ => joint_of_contDiffAt (h t)
end

open intervalIntegral

theorem integral_decay {b c : ℝ} (hb : b < 0) (hc : 0 ≤ c) (T : ℝ) :
    (∫ t in 0..T, exp (b * t) * c) ≤ -(b⁻¹) * c := by
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have d t : HasDerivAt (fun u => exp (b * u) / b) (exp (b * t)) t := by
    simpa [mul_div_cancel_right₀ _ hb.ne] using
      ((hasDerivAt_id' t).const_mul b).exp.div_const b
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      ((by fun_prop : Continuous _).intervalIntegrable ..),
    mul_zero, exp_zero, one_div]
  price only [hb]

/-! ## Interval estimates -/

/-- Shrinking from the left toward a fixed right endpoint. -/
structure Short (l : ℋ ℝ) (z : ℝ) : Prop where
  cv : Cv l z
  lt : Ev (l < z)

def Near (l : ℋ ℝ) (z : ℝ) (y : ℋ ℝ) := Ev (y ∈ Icc l z)

section
variable {E : Type} [NormedAddCommGroup E] {l y : ℋ ℝ} {z : ℝ}

def BoundOn (l : ℋ ℝ) (z : ℝ) (f : ℋ (ℝ → E)) :=
  ∀ y : ℋ ℝ, Near l z y → Bound (f y)

def TinyOn (l : ℋ ℝ) (z : ℝ) (f : ℋ (ℝ → E)) :=
  ∀ y : ℋ ℝ, Near l z y → Tiny (f y)

theorem Short.limit (hs : Short l z) (hy : Near l z y) : Cv y z :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hs.cv tendsto_const_nhds
    (Ev.mono hy fun h => h.1) (Ev.mono hy fun h => h.2)

variable {f : ℋ (ℝ → E)}

theorem BoundOn.bound (h : BoundOn l z f) :
    ∃ M : ℝ, 0 < M ∧ Ev (∀ y ∈ Icc l z, ‖f y‖ ≤ M) :=
  Gauge.Dom.uniform_ordinary_one h

theorem BoundOn.prim [NormedSpace ℝ E] (h : BoundOn l z f) (hs : Short l z) :
    TinyOn l z (prim l f) := by
  obtain ⟨M, _, hM⟩ := h.bound
  intro y hy
  have ty := Tiny.sub_cv (hs.limit hy) hs.cv
  apply Tiny.of_le ((Bound.const M).mul_tiny ty.norm)
  evt [hy, hM]
  exact norm_integral_le_of_norm_le_const fun t ht => hM t (by
    rw [uIoc_of_le hy.1] at ht
    exact ⟨ht.1.le, ht.2.trans hy.2⟩)
end

end

/-!
## Local approximate inversion implies density

Abstract continuation argument used to finish the radial step.
The set of possible outputs also carries a "cost" (size of the
transport error); the local construction can afford any positive
cost budget, and this feature is preserved under finite steps.

Write x ↝ z (`Reach x z`) to mean that for targets with early cutoff x
(zero on (-∞, x]) we attain density through z, by outputs with cutoff x
and under arbitrarily small positive budget. On [a, d], with all arrows
left-to-right (source ≤ destination):

* `Reach` chains transitively: x ↝ z ↝ d imply x ↝ d by adding outputs
  (and paying, in the final precision, the error through z to trim the next target).
* To prove x ↝ z, it suffices to have an approximate right inverse on
  that interval, improving errors by half.
* If we have such a step (of positive length) ending at every z in (a, d], we get a ↝ d
  (continue x ↝ d backwards in x).
* To get the step, it suffices to handle bounded data to o(1) through z
  on shrinking intervals, at arbitrarily small cost (criterion below).
-/

open Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The profiles attainable under a given budget, with a given early cutoff. -/
structure Budget (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Out (x : ℝ) (f : ℝ → E) (r : ℝ) : Prop
  cont {x f r} : Out x f r → Continuous f
  early {x f r} : Out x f r → Early x f
  mono {x z f r} : x ≤ z → Out z f r → Out x f r
  zero {x r} : 0 < r → Out x 0 r
  add {x f g r t} : Out x f r → Out x g t → Out x (f + g) (r + t)
  scale {x f r t} : Out x f r → 0 < t → Out x (t • f) (t * r)

namespace Budget
variable (b : Budget E)

/-- Attain density through z for targets starting at x. -/
def Reach (x z : ℝ) :=
  ∀ ⦃f : ℝ → E⦄, Continuous f → Early x f → ∀ ⦃ε r : ℝ⦄, 0 < ε → 0 < r →
    ∃ g, b.Out x g r ∧ ∀ y ≤ z, ‖f y - g y‖ ≤ ε

variable {x z d : ℝ}

private theorem plus {f g r} (hf : b.Out x f (r/2)) (hg : b.Out x g (r/2)) :
    b.Out x (f + g) r :=
  add_halves r ▸ b.add hf hg

theorem reach_of_le (hz : z ≤ x) : b.Reach x z :=
  fun _ _ he _ _ h hr =>
    ⟨_, b.zero hr, fun y hy => by simpa [he y (hy.trans hz)] using h.le⟩

theorem reach_trans (hxz : x ≤ z) (hx : b.Reach x z) (hz : b.Reach z d) :
    b.Reach x d := by
  intro f hf ef ε r he hr
  obtain ⟨g, hg, h⟩ := hx hf ef (half_pos he) (half_pos hr)
  obtain ⟨c, e, k⟩ := trim_spec z (hf.sub (b.cont hg)) h
  obtain ⟨v, hv, l⟩ := hz c e (half_pos he) (half_pos hr)
  refine ⟨_, b.plus hg (b.mono hxz hv), fun y hy => ?_⟩
  have h₁ := k y
  rw [Pi.sub_apply] at h₁
  rw [Pi.add_apply]
  vprice only [h₁, l y hy]

theorem reach_limit
    (hx : ∀ u > x, ∃ w ∈ Icc x u, b.Reach w d) : b.Reach x d := by
  intro f hf ef ε r he hr
  obtain ⟨u, hu, g, hg, eg, k⟩ := ef.shift hf (half_pos he)
  obtain ⟨w, ⟨hw, hwu⟩, h⟩ := hx u hu
  obtain ⟨v, hv, l⟩ := h hg (eg.mono hwu) (half_pos he) hr
  refine ⟨v, b.mono hw hv, fun y hy => ?_⟩
  vprice only [k y, l y hy]

/-- Ability to hit the unit ball to error ≤ 1/2. -/
def Step (x z : ℝ) :=
  ∀ f : ℝ → E, Continuous f → Early x f → (∀ y ≤ z, ‖f y‖ ≤ 1) →
    ∀ r > 0, ∃ g, b.Out x g r ∧ ∀ y ≤ z, ‖f y - g y‖ ≤ 1/2

private theorem scaled (h : b.Step x z) {f : ℝ → E}
    (hf : Continuous f) (ef : Early x f) {M} (hM : 0 < M) (bd : ∀ y ≤ z, ‖f y‖ ≤ M)
    {r} (hr : 0 < r) :
    ∃ g, b.Out x g r ∧ ∀ y ≤ z, ‖f y - g y‖ ≤ M/2 := by
  obtain ⟨u, hu, l⟩ := h (fun y => M⁻¹ • f y) (continuous_const.smul hf)
    (fun _ hy => by simp [ef _ hy]) (fun y hy => by
      rw [norm_smul]
      price only [bd y hy, hM]) (r/M) (div_pos hr hM)
  have huv := b.scale hu hM
  rw [mul_div_cancel₀ _ hM.ne'] at huv
  refine ⟨_, huv, fun y hy => ?_⟩
  rw [Pi.smul_apply, ← smul_inv_smul₀ hM.ne' (f y), ← smul_sub, norm_smul]
  rw [Real.norm_of_nonneg hM.le, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left (l y hy) hM.le

theorem reach_of_step (h : b.Step x z) : b.Reach x z := by
  intro f hf ef ε r he hr
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := x) (b := z)).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨M, hM, k⟩ : ∃ M, 0 < M ∧ L < M :=
    (exists_gt (max 0 L)).imp fun _ h => max_lt_iff.mp h
  have iter (n : ℕ) (r : ℝ) (hr : 0 < r) :
      ∃ g, b.Out x g r ∧ ∀ y ≤ z, ‖f y - g y‖ ≤ M * (1/2)^n := by
    induction n generalizing r with
    | zero =>
      refine ⟨_, b.zero hr, fun y hy => ?_⟩
      simp only [Pi.zero_apply, sub_zero, pow_zero, mul_one]
      rcases le_total y x with l | l
      · simpa [ef _ l] using hM.le
      · exact (hL y ⟨l, hy⟩).trans k.le
    | succ n ih =>
      obtain ⟨g, hg, l⟩ := ih (r/2) (half_pos hr)
      obtain ⟨u, hu, norm⟩ := b.scaled h (hf.sub (b.cont hg))
        (fun _ hy => by simp [ef _ hy, b.early hg _ hy])
        (show 0 < M * (1/2)^n by positivity) l (half_pos hr)
      refine ⟨_, b.plus hg hu, fun y hy => ?_⟩
      rw [Pi.add_apply, ← sub_sub, pow_succ, ← mul_assoc, mul_one_div]
      exact norm y hy
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos he hM) (show (1 : ℝ)/2 < 1 by norm_num)
  obtain ⟨g, hg, l⟩ := iter n r hr
  exact ⟨g, hg, fun y hy => (l y hy).trans ((lt_div_iff₀' hM).mp hn).le⟩

theorem reach {a}
    (h : ∀ z ∈ Ioc a d, ∃ x ∈ Ico a z, b.Step x z) :
    b.Reach a d := by
  rcases le_total d a with hda | had
  · exact b.reach_of_le hda
  let S := {x | x ∈ Icc a d ∧ b.Reach x d}
  have hd : d ∈ S := ⟨⟨had, le_rfl⟩, b.reach_of_le le_rfl⟩
  have ne : S.Nonempty := ⟨_, hd⟩
  have ht := isGLB_csInf ne (show BddBelow S from ⟨a, fun _ h => h.1.1⟩)
  have lo : a ≤ sInf S := ht.2 (fun _ h => h.1.1)
  have hi : sInf S ≤ d := ht.1 hd
  have r : b.Reach (sInf S) d := by
    apply b.reach_limit
    intro u hu
    obtain ⟨w, hw, hwu⟩ := exists_lt_of_csInf_lt ne hu
    exact ⟨w, ⟨ht.1 hw, hwu.le⟩, hw.2⟩
  rcases lo.eq_or_lt with e | hlt
  · rwa [e]
  obtain ⟨x, ⟨hxa, hx⟩, k⟩ := h _ ⟨hlt, hi⟩
  have : x ∈ S := ⟨⟨hxa, hx.le.trans hi⟩, b.reach_trans hx.le (b.reach_of_step k) r⟩
  exact (hx.not_ge (ht.1 this)).elim

/-- Criterion: it suffices to work on shrinking intervals and with
bounded targets. -/
theorem criterion
    (h : ∀ z ≤ d, ∀ l : ℋ ℝ, Short l z →
      ∀ f : ℋ (ℝ → E), Ev (Continuous f ∧ Early l f) → BoundOn l z f →
      ∀ r : ℋ ℝ, Ev (0 < r) →
        ∃ g : ℋ (ℝ → E), Ev (b.Out l g r) ∧ TinyOn l z (fun y => g y - f y))
    (a : ℝ) : b.Reach a d := by
  apply b.reach
  intro z hz
  let l : ℋ ℝ := z - smallSeq
  have hs : Short l z :=
    ⟨by simpa using! ((cv_const (a := z)).sub smallSeq_tiny.cv),
      Ev.all (by intro; exact sub_lt_self z smallSeq_pos)⟩
  have hl : Ev (a ≤ l) := hs.cv.ev (le_mem_nhds hz.1)
  suffices k : Ev (b.Step l z) by
    apply Ev.const_iff.mp
    evt [hl, hs.lt, k] with hlo hhi k
    exact ⟨_, ⟨hlo, hhi⟩, k⟩
  unfold Step
  refine Ev.forall_iff.mpr fun f => Ev.imp_iff.mpr fun hf => Ev.imp_iff.mpr fun he =>
    Ev.imp_iff.mpr fun hb => Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => ?_
  have bf : BoundOn l z f :=
    fun _ hy => (Bound.const 1).of_le ((Ev.and hy hb).mono fun h => h.2 _ h.1.2)
  obtain ⟨g, hg, t⟩ := h z hz.2 l hs f (hf.and he) bf r hr
  have ok : Ev (∀ y ∈ Icc l z, ‖g y - f y‖ < 1/2) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => (t y hy).lt (by norm_num)
  evt [hg, he, ok]
  refine ⟨g, hg, fun y hy => ?_⟩
  rcases le_total y l with lo | hi
  · rw [b.early hg _ lo, he _ lo, sub_self, norm_zero]
    norm_num
  · rw [norm_sub_rev]; exact (ok y ⟨hi, hy⟩).le

end Budget

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density
