module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactCurrent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.KerrAxis
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Metric
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Regular

/-!
# Flux estimate at the two ends of a Schwarzschild annulus

We calculate with the exact standard reference geometry, away from
both horizon and infinity (even our end collars do not reach the ends).
To control a mixed current, combine with a large multiple of the time
current, leaving errors with ample powers of the collar width even after
paying for frame growth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.Ends

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter

open SmoothBranching
open scoped SmoothBranching.RealArith SmoothBranching.Ultra.Grow

/-!
## Exhausting the Schwarzschild exterior

A defining function `τ` positive just on `0 < x < 1/2`. Our basic
annular cutoff `χ` and transition collars.
-/

@[expose] public section
section
section

variable {δ r : ℝ}

def outside : Set ℝ := Set.Ioo 0 (1/2)

def lapse (r : ℝ) : ℝ := 1-2*r

lemma lapse_pos (hr : r ∈ outside) : 0 < lapse r := by
  unfold lapse
  rarith [hr.2]

def τ (r : ℝ) : ℝ := r * lapse r

lemma τ_pos : 0 < τ r ↔ r ∈ outside := by
  rw [τ, lapse, mul_pos_iff]
  constructor
  · rintro (⟨a,b⟩ | ⟨a,b⟩)
    · exact ⟨a, by rarith [b]⟩
    · exfalso; rarith [a, b]
  · exact fun h => Or.inl ⟨h.1, lapse_pos h⟩

lemma τ_smooth : ContDiff ℝ ∞ τ :=
  contDiff_id.mul (contDiff_const.sub (contDiff_const.mul contDiff_id))

def χ (δ r : ℝ) : ℝ :=
  Real.smoothTransition (τ r / δ - 1)

lemma χ_smooth (δ : ℝ) : ContDiff ℝ ∞ (χ δ) :=
  Real.smoothTransition.contDiff.comp ((τ_smooth.div_const δ).sub contDiff_const)

lemma χ_deriv (δ r : ℝ) :
    deriv (χ δ) r = deriv Real.smoothTransition (τ r / δ - 1) * ((1-4*r)/δ) := by
  have lt : HasDerivAt τ (1-4*r) r := by
    have e : 1-4*r = 1 * (1-2*r) + r * -(2*1) := by rarith
    rw [e]
    exact (hasDerivAt_id' r).mul (((hasDerivAt_id' r).const_mul 2).const_sub 1)
  have st : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact ((st.differentiable (by simp) _).hasDerivAt.comp r
    ((lt.div_const δ).sub_const 1)).deriv

lemma χ_nonneg (δ r : ℝ) : 0 ≤ χ δ r := Real.smoothTransition.nonneg _

lemma χ_eq_zero (hδ : 0 < δ) (h : τ r ≤ δ) : χ δ r = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one hδ).mpr h))

lemma χ_eq_one (hδ : 0 < δ) (h : 2*δ ≤ τ r) : χ δ r = 1 :=
  Real.smoothTransition.one_of_one_le (by rarith [(le_div_iff₀ hδ).mpr h])

lemma χ_anti {δ' : ℝ} (hδ : 0 < δ) (le : δ ≤ δ') (r : ℝ) :
    χ δ' r ≤ χ δ r := by
  rcases le_total (τ r) δ with h|h
  · exact (χ_eq_zero (hδ.trans_le le) (h.trans le)).trans_le (χ_nonneg _ _)
  · exact Real.smoothTransition.monotone (sub_le_sub_right
      (div_le_div_of_nonneg_left (hδ.le.trans h) hδ le) _)

def band (δ : ℝ) : Set ℝ := τ ⁻¹' Set.Icc δ (2*δ)

lemma band_closed : IsClosed (band δ) :=
  isClosed_Icc.preimage τ_smooth.continuous

lemma band_sub (hδ : 0 < δ) : band δ ⊆ outside :=
  fun _ h => τ_pos.mp (hδ.trans_le h.1)

lemma χ_deriv_zero (hδ : 0 < δ) (h : r ∉ band δ) :
    deriv (χ δ) r = 0 := by
  rcases lt_or_ge (τ r) δ with l|l
  · have : χ δ =ᶠ[𝓝 r] fun _ => 0 :=
      (τ_smooth.continuous.continuousAt.eventually (gt_mem_nhds l)).mono
        fun _ h' => χ_eq_zero hδ (le_of_lt h')
    exact this.deriv_eq.trans (deriv_const r _)
  · have g : 2*δ < τ r := lt_of_not_ge fun b => h ⟨l,b⟩
    have : χ δ =ᶠ[𝓝 r] fun _ => 1 :=
      (τ_smooth.continuous.continuousAt.eventually (lt_mem_nhds g)).mono
        fun _ h' => χ_eq_one hδ (le_of_lt h')
    exact this.deriv_eq.trans (deriv_const r _)

/-- A fixed end neighborhood containing the collars for small δ. -/
structure End (r : ℝ) : Prop where
  out : r ∈ outside
  two : r < 1/50 ∨ 45/100 < r

lemma End.not_trap (h : End r) : r ≠ 1/3 := by
  intro e
  rcases h.two with l|l <;> rarith [e,l]

lemma end_eventually : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r ∈ band δ, End r := by
  filter_upwards [Ioo_mem_nhdsGT (by rarith : (0:ℝ) < 1/1000)] with δ hδ r hr
  refine ⟨band_sub hδ.1 hr, ?_⟩
  by_contra! bad
  have g : 1/10 ≤ lapse r := by unfold lapse; rarith [bad.2]
  have lo := mul_le_mul bad.1 g (by rarith) (by rarith [bad.1])
  change _ ≤ τ r at lo
  rarith [lo, hδ.2, hr.2]

/-- Weight of the time flux. -/
def weight (δ : ℝ) : ℝ := δ⁻¹ ^ 100

lemma weight_ge (hδ : 0 < δ) (h : δ ≤ 1) : 1 ≤ weight δ :=
  one_le_pow₀ ((one_le_inv₀ hδ).mpr h)

end

/-!
## A dual conormal system

We calculate in the coordinate conormal basis, using the metric
rather than specific frame expressions. In particular we obtain a
dual system with metric squares of size `x^2`, and radial partner `U`
to `T`. Only the Schwarzschild geometry is used.
-/

variable {z : V 4}

def G (z : V 4) (a : Axis) : V 4 := Geo.θ 0 z *ᵥ a.vec z

abbrev T (z : V 4) := G z .time
abbrev R (z : V 4) := G z .radial

lemma li_eq (z : V 4) : Geo.Li 0 z = T z := by
  rw [T, G, Axis.time_vec]; rfl

lemma End.ext (h : End (x z)) : Geo.Ext 0 z :=
  Geo.ext_zero h.out.1 h.out.2

lemma End.reg (h : End (x z)) : x z < 2 :=
  h.out.2.trans (by rarith)

lemma End.timelike (h : End (x z)) : Timelike (T z) :=
  li_eq z ▸ h.ext.timelike_L

/-- Radial partner to T. -/
def U (z : V 4) : V 4 :=
  Model.s 0 (x z) • T z + τ (x z) • R z

/-- Duals written as (raised) vectors. -/
def G' (z : V 4) : Axis → V 4
  | .time => (-Model.b 0 (x z) * x z^2) • T z + (Model.s 0 (x z) * x z) • R z
  | .radial => x z • U z
  | .ang i => x z^2 • G z (.ang i)

def traceFactor (z : V 4) : Axis → ℝ
  | .time => -Model.b 0 (x z)
  | .radial => lapse (x z)
  | .ang i => 1 - ang z i * ang z i

lemma traceFactor_cont (a : Axis) (hz : x z < 2) :
    ContinuousAt (fun z => traceFactor z a) z := by
  have cx := continuous_x.continuousAt (x := z)
  cases a with
  | time =>
    exact (((Model.contDiff_b Model.zero_small).continuous.comp continuous_x).neg).continuousAt
  | radial => exact continuousAt_const.sub (continuousAt_const.mul cx)
  | ang i =>
    have ca := (continuous_apply i).continuousAt.comp
      (contDiffAt_ang (k := ∞) hz).continuousAt
    exact continuousAt_const.sub (ca.mul ca)

lemma P_eq (r : ℝ) : Model.P 0 r = r * τ r := by
  rw [Model.P_zero, τ, lapse]
  rarith

section

variable (u v w : V 4) (a : ℝ)

lemma md_add : mdot u (v+w) = mdot u v + mdot u w := by
  simp only [mdot_flat, dotProduct_add]

lemma md_smul : mdot u (a • v) = a * mdot u v := by
  simp only [mdot_flat, dotProduct_smul, smul_eq_mul]

lemma add_md : mdot (u+v) w = mdot u w + mdot v w := by
  rw [mdot_flip, md_add, mdot_flip w u, mdot_flip w v]

lemma smul_md : mdot (a • u) v = a * mdot u v := by
  rw [mdot_flip, md_smul, mdot_flip v u]

end

private lemma axis_sum (f : Axis → V 4) :
    ∑ a, f a = f .time + f .radial + ∑ i, f (.ang i) := by
  have e : Finset.univ = insert Axis.time
      (insert Axis.radial (Finset.univ.image Axis.ang)) := by
    ext a; cases a <;> simp
  rw [e, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_image (by intro i _ j _; exact Axis.ang.inj), add_assoc]

namespace End

variable (h : End (x z))
include h

private lemma metric (a : Axis) (v : V 4) :
    let u := a.vec z
    x z^2 * mdot (G z a) (Geo.θ 0 z *ᵥ v) =
      -(x z * τ (x z)) * u 0 * v 0 +
      Model.s 0 (x z) * (u 0 * fderiv ℝ x z v + v 0 * Z a x z) +
      Model.b 0 (x z) * Z a x z * fderiv ℝ x z v +
      Z a ang z ⬝ᵥ fderiv ℝ ang z v := by
  dsimp only
  change x z ^ 2 * Geo.g 0 z (a.vec z) v = _
  rw [h.ext.metric, Geo.r, inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero 2 h.out.1.ne'), Model.gForm]
  simp only [Model.q_zero, Model.θ_zero, Model.δ_zero, div_one, one_mul, mul_one, P_eq]
  rfl

private lemma test_T (v : V 4) :
    x z^2 * mdot (T z) (Geo.θ 0 z *ᵥ v) =
      -(x z * τ (x z)) * v 0 + Model.s 0 (x z) * fderiv ℝ x z v := by
  rw [h.metric, Z_time_x h.reg, Z_time_ang h.reg, Axis.vec, tx_zero, zero_dotProduct]
  rarith

private lemma test_R (v : V 4) :
    x z * mdot (R z) (Geo.θ 0 z *ᵥ v) =
      Model.s 0 (x z) * v 0 + Model.b 0 (x z) * fderiv ℝ x z v := by
  apply mul_left_cancel₀ h.out.1.ne'
  rw [← mul_assoc, ← sq, h.metric, Z_radial_x h.reg, Z_radial_ang h.reg, Axis.vec, tx_zero,
    zero_dotProduct]
  rarith

private lemma g_time (v : V 4) :
    mdot (G' z .time) (Geo.θ 0 z *ᵥ v) = v 0 := by
  rw [G', add_md, smul_md, smul_md, mul_assoc, h.test_T, mul_assoc (Model.s ..), h.test_R]
  have e := Model.profile Model.zero_small (x z)
  rw [P_eq] at e
  rarith [e * v 0]

lemma test_U (v : V 4) :
    x z^2 * mdot (U z) (Geo.θ 0 z *ᵥ v) = fderiv ℝ x z v := by
  rw [U, add_md, smul_md, smul_md]
  have e := Model.profile Model.zero_small (x z)
  rw [P_eq] at e
  rarith [h.test_T v * Model.s 0 (x z), h.test_R v * (x z * τ (x z)),
    e * (fderiv ℝ x z v)]

private lemma g_radial (v : V 4) :
    mdot (G' z .radial) (Geo.θ 0 z *ᵥ v) = fderiv ℝ x z v / x z := by
  rw [G', smul_md, eq_div_iff h.out.1.ne']
  rarith [h.test_U v]

private lemma g_ang (i : Fin 3) (v : V 4) :
    mdot (G' z (.ang i)) (Geo.θ 0 z *ᵥ v) =
      (Pi.single i 1 ⨯₃ ang z) ⬝ᵥ fderiv ℝ ang z v := by
  rw [G', smul_md, h.metric, Z_ang_x i h.reg, Z_ang_ang i h.reg, Axis.vec, tx_zero]
  rarith

private lemma g_ang' (i : Fin 3) (v : V 4) :
    mdot (G' z (.ang i)) (Geo.θ 0 z *ᵥ v) =
      (2 - x z)⁻¹ * (ang z ⨯₃ sp v) i := by
  rw [h.g_ang, dotProduct_comm, triple_product_permutation, single_dotProduct,
    one_mul, fderiv_ang h.reg, map_smul, map_sub, map_smul, cross_self, smul_zero,
    sub_zero]
  rfl

lemma surj (v : V 4) : Geo.θ 0 z *ᵥ (Geo.e 0 z *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, h.ext.toHere.inv, Matrix.one_mulVec]

lemma dual (v : V 4) : ∑ a, mdot (G' z a) v • G z a = v := by
  rw [← h.surj v]
  generalize Geo.e 0 z *ᵥ v = u
  simp only [G, ← Matrix.mulVec_smul]
  rw [← Matrix.mulVec_sum]
  apply congrArg
  rw [axis_sum, h.g_time, h.g_radial, fderiv_x h.reg]
  simp only [h.g_ang', mul_smul, ← Finset.smul_sum]
  exact vec_decompose h.reg h.out.1.ne' u

lemma md_T (a : Axis) : mdot (G' z a) (T z) = if a = .time then 1 else 0 := by
  unfold T G
  cases a with
  | time => rw [h.g_time]; rfl
  | radial => rw [h.g_radial, ← Z, Z_time_x h.reg, zero_div]; rfl
  | ang => rw [h.g_ang, ← Z, Z_time_ang h.reg, dotProduct_zero]; rfl

lemma md_R (a : Axis) : mdot (G' z a) (R z) = if a = .radial then 1 else 0 := by
  unfold R G
  cases a with
  | time => rw [h.g_time]; rfl
  | radial => rw [h.g_radial, ← Z, Z_radial_x h.reg, div_self h.out.1.ne']; rfl
  | ang => rw [h.g_ang, ← Z, Z_radial_ang h.reg, dotProduct_zero]; rfl

lemma md_TT : mdot (T z) (T z) = -lapse (x z) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 h.out.1.ne')
  change x z^2 * mdot (T z) (Geo.θ 0 z *ᵥ Axis.time.vec z) = _
  rw [h.test_T, ← Z, Z_time_x h.reg, Axis.vec, tx_zero, τ]
  rarith

lemma md_TU : mdot (T z) (U z) = 0 := by
  have e := h.md_T .radial
  rw [G', smul_md] at e
  rw [mdot_flip]
  exact (mul_eq_zero.mp e).resolve_left h.out.1.ne'

lemma md_UU : mdot (U z) (U z) = lapse (x z) := by
  apply mul_left_cancel₀ h.out.1.ne'
  rw [← smul_md]
  change mdot (G' z .radial) (U z) = _
  rw [U, md_add, md_smul, md_smul, h.md_T, h.md_R]
  simp [τ]

lemma md_dual (a : Axis) :
    mdot (G' z a) (G' z a) = x z^2 * traceFactor z a := by
  cases a with
  | time =>
    conv_lhs => rhs; rw [G']
    rw [md_add, md_smul, md_smul, h.md_T, h.md_R, traceFactor, ite_eq_left rfl, ite_eq_right (by decide)]
    rarith
  | radial =>
    rw [G', smul_md, md_smul, h.md_UU, traceFactor]
    rarith
  | ang i =>
    conv_lhs => rhs; rw [G']
    rw [md_smul, G, h.g_ang, ← Z, Z_ang_ang i h.reg, cross_dot_cross, traceFactor]
    rw [ang_dot h.reg, dotProduct_single, single_dotProduct, dotProduct_single,
      Pi.single_eq_same]
    rarith

end End
end

/-!
## Radial null splitting and boosting at either end

`T` splits into `H + J` with `H - J` in the inward direction,
a sign times the radial partner `U`. The `J` term has small
coefficients in the conormal system.
-/

/-- Orientation sign (on extended collar). -/
abbrev sign := Model.blend

def H (z : V 4) : V 4 :=
  (1/2 : ℝ) • T z + (sign (x z)/2) • U z

def J (z : V 4) : V 4 :=
  (1/2 : ℝ) • T z + (-(sign (x z))/2) • U z

def boost (z : V 4) (c : ℝ) : V 4 :=
  H z + c • J z

lemma H_add_J (z : V 4) : H z + J z = T z := by
  ext
  simp only [H, J, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rarith

lemma boost_one (z : V 4) : boost z 1 = T z := by
  rw [boost, one_smul, H_add_J]

lemma H_sub_J (z : V 4) : H z - J z = sign (x z) • U z := by
  ext
  simp only [H, J, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rarith

/-- Gradient multiplier, before raising. -/
def dχ (δ : ℝ) (z : V 4) : V 4 :=
  deriv (χ δ) (x z) • covX z

def slope (δ r : ℝ) : ℝ :=
  deriv (χ δ) r * r^2 * sign r

namespace End

lemma sign_laws {r : ℝ} (h : End r) :
    (sign r)^2 = 1 ∧ 0 ≤ (1-4*r) * sign r := by
  rcases h.two with l|l
  · rw [sign, Model.blend_far (by rarith [l])]
    constructor <;> rarith [l]
  · rw [sign, Model.blend_inner (by rarith [l])]
    constructor <;> rarith [l]

lemma slope_nonneg {r δ : ℝ} (h : End r) (hδ : 0 < δ) : 0 ≤ slope δ r := by
  rw [slope, χ_deriv, mul_right_comm, mul_assoc _ ((1-4*r)/δ), div_mul_eq_mul_div]
  exact mul_nonneg (mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg)
    (div_nonneg h.sign_laws.2 hδ.le)) (sq_nonneg _)

variable {z : V 4} (h : End (x z))
include h

lemma small_J :
    J z = (x z * τ (x z) / 2) • T z +
          (-(sign (x z)) * τ (x z) / 2) • R z := by
  funext i
  rw [J, U, Model.s, P_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rarith [h.sign_laws.1 * ((1 - x z * τ (x z)) * T z i)]

lemma boost_eq (c : ℝ) :
    boost z c = (1 + (c-1)*x z*τ (x z)/2) • T z +
                (-(c-1)*sign (x z)*τ (x z)/2) • R z := by
  rw [boost, eq_sub_of_add_eq (H_add_J z), h.small_J]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rarith

private lemma causal {a : ℝ} (ha : a^2 = 1) :
    Causal ((1/2 : ℝ) • T z + (a/2) • U z) := by
  apply Causal.of_mdot h.timelike
  · simp only [add_md, smul_md, md_add, md_smul, h.md_TT, h.md_TU, h.md_UU,
      mdot_flip (U z) (T z)]
    rarith [ha * lapse (x z)]
  · rw [md_add, md_smul, md_smul, h.md_TT, h.md_TU]
    rarith [lapse_pos h.out]

lemma causal_H : Causal (H z) := h.causal h.sign_laws.1

lemma causal_J : Causal (J z) := h.causal ((neg_sq _).trans h.sign_laws.1)

lemma causal_boost {c : ℝ} (hc : 0 ≤ c) : Causal (boost z c) :=
  h.causal_H.add (h.causal_J.smul hc)

lemma grad_dχ (δ : ℝ) :
    grad (Geo.e 0 z) (dχ δ z) = slope δ (x z) • (H z - J z) := by
  apply eq_of_mdot
  intro v
  have e := h.test_U (Geo.e 0 z *ᵥ v)
  rw [h.surj] at e
  rw [H_sub_J, md_smul, md_smul, mdot_flip v (U z),
    mdot_flip, mdot_grad, dχ, smul_dotProduct, covX_dot, ← e, slope, smul_eq_mul]
  rarith [h.sign_laws.1 * (deriv (χ δ) (x z) * x z^2 * mdot (U z) v)]

end End

/-!
## Potential controlling end losses

`pot` is a sum of squares (using a fixed positive definite form on spinors)
over all conormal components, allowing a generous power weight. It will
only need bulk control: first the final time energy will be shown to vanish,
then we have no further endpoint terms to pay.
-/

abbrev Mark (n : ℕ) := List.Vector Axis n

variable {n : ℕ}

def sample (l : Mark n) : (Axis → V 4) → Tensor n →L[ℝ] Spin :=
  (l.2 : l.1.length = n) ▸ plug l.1

lemma sample_nil (G : Axis → V 4) : sample List.Vector.nil G = spin := rfl

lemma sample_cons (G : Axis → V 4) (a : Axis) (l : Mark n) (u : Tensor (n+1)) :
    sample (List.Vector.cons a l) G u = sample l G (evalSlot (G a) u) := by
  rcases l with ⟨l,rfl⟩
  exact plug_cons G a l u

/-- Reference positive quadratic form on spinors. -/
def refForm : Tensor 0 →L[ℝ] Tensor 0 →L[ℝ] ℝ :=
  bel 0 (e4 0) (e4 0) (e4 0)

lemma refForm_pos (u : Tensor 0) (hu : u ≠ 0) : 0 < refForm u u :=
  bel_pos Timelike.e4_zero Timelike.e4_zero Timelike.e4_zero hu

def square (u : Spin) : ℝ := refForm (ofSpin u) (ofSpin u)

lemma square_nonneg (u : Spin) : 0 ≤ square u :=
  let h := Timelike.e4_zero.causal
  bel_nonneg h h h _

/-- The potential on the limiting fields. -/
def pot (r : ℝ) (G : Axis → V 4) (u : Tensor n) : ℝ :=
  ∑ l : Mark n, square (r^11 • sample l G u)

lemma pot_nonneg (r : ℝ) (G : Axis → V 4) (u : Tensor n) :
    0 ≤ pot r G u :=
  Finset.sum_nonneg fun _ _ => square_nonneg _

lemma pot_le (r : ℝ) (G : Axis → V 4) (u : Tensor n) (l : Mark n) :
    square (r^11 • sample l G u) ≤ pot r G u :=
  Finset.single_le_sum (f := fun l => square (r^11 • sample l G u))
    (fun _ _ => square_nonneg _) (Finset.mem_univ l)

end

/-!
## Flux absorption

The wrong-sign part of a time+mixed collar flux costs a very small
factor, if one can also afford the boosted energy test. This is where
the large rank of the superenergy is crucial.
-/

section

variable {n : ℕ}

def Q (t : V 4) (u : Tensor n) : ℝ := bel n t t t u u

lemma Q_nonneg {t : V 4} (ht : Causal t) (u : Tensor n) : 0 ≤ Q t u :=
  bel_nonneg ht ht ht u

lemma Q_add {t : V 4} (ht : Causal t) (u v : Tensor n) :
    Q t (u+v) ≤ 2 * (Q t u + Q t v) := by
  have h := Q_nonneg ht (u-v)
  unfold Q at *
  simp only [map_add, map_sub, add_apply, sub_apply] at h ⊢
  rarith [h]

lemma Q_smul (t : V 4) (c : ℝ) (u : Tensor n) : Q t (c • u) = c^2 * Q t u := by
  unfold Q
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
  rarith

private lemma cross {t w : V 4} (ht : Causal t) (hw : Causal w)
    (u v : Tensor n) (a f : ℝ) (ha : 0 < a) :
    0 ≤ 2*f * bel n t w t v u +
      a * bel n t w t u u + (f^2/a) * bel n t w t v v := by
  have h := bel_nonneg ht hw ht (a • u + f • v)
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at h
  rw [bel_symm _ _ _ u v] at h
  refine nonneg_of_mul_nonneg_left ?_ ha
  rw [add_mul, mul_right_comm (f^2 / a), div_mul_cancel₀ _ ha.ne']
  rarith [h]

/-- Absorption with time weight `a`, mixed factor `f`, boost `d`. -/
lemma absorb (hn : 999 ≤ n) {H J t : V 4}
    (hh : Causal H) (hj : Causal J) (ht : H+J = t)
    (u v : Tensor n) {d a : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (f : ℝ) :
    0 ≤ a * bel n t (H-J) t u u + f * bel n t (H-J) t v u +
      (a * (4/d^300) * Q (H+d • J) u + (f^2/a) * Q t v) / 2 := by
  have ht' : Causal t := ht ▸ hh.add hj
  have h₁ := cross ht' hh u v a f ha
  have h₂ := cross ht' hj u v a (-f) ha
  rw [neg_sq] at h₂
  have h := bel_growth hn hh hj u hd
  dsimp only at h
  rw [ht] at h
  have e (w : Tensor n) :
      bel n t t t w w = bel n t H t w w + bel n t J t w w := by
    rw [← ht, map_add (bel n (H+J))]
    rfl
  unfold Q
  rw [e] at h
  rw [e v]
  simp only [map_sub, sub_apply] at h ⊢
  rarith [ha.le * h, h₁, h₂]

end

/-!
## Uniform potential pricing for high-rank diagonal energy

We expand an input jet in pure tensors, using conormal covectors.
Adding a derivative index scales diagonal energy by the multiplier in
`bel_pure`; our conormal system will be chosen precisely so this
multiplier has bounded cost even though the test vector is unbounded
(or degenerating). Thus the powers lost are *independent of rank*.

Here we again use the ultrapower, simply as a convenient way of
proving an ordinary estimate for sufficiently small δ.
-/

section

def Dual (G du : Axis → V 4) : Prop :=
  ∀ v : V 4, ∑ a, mdot (du a) v • G a = v

variable {n : ℕ}

private def pureRow (ξ : V 4) (u : Tensor n) : Tensor (n+1) :=
  pack (fun i => flat ξ i • u)

private lemma pureRow_sum {G du : Axis → V 4} (h : Dual G du) (u : Tensor (n+1)) :
    ∑ a, pureRow (du a) (evalSlot (G a) u) = u := by
  apply row_ext
  intro i
  have e (v : V 4) : mdot v (e4 i) = flat v i := by
    rw [mdot_flip, mdot_e4]
    rfl
  rw [map_sum, ← evalSlot_single]
  change ∑ a, flat (du a) i • evalSlot (G a) u = evalSlot (e4 i) u
  conv_rhs => rw [← h (e4 i), map_sum, sum_apply]
  simp only [map_smul, e]
  rfl

private lemma pureRow_Q (Z ξ : V 4) (u : Tensor n) :
    Q Z (pureRow ξ u) =
      (8 * mdot ξ Z ^ 2 - 4 * mdot ξ ξ * mdot Z Z) * Q Z u := by
  unfold Q pureRow
  have e : mdot (flat ξ) (flat ξ) = mdot ξ ξ := by
    rw [mdot_flat, flat_flat, dotProduct_comm, ← mdot_flat]
  rw [bel_pure, flat_flat, e]

variable {Z : Hy (V 4)} {σ : Hy ℝ}

lemma Q_cost_add (h : Ev (Causal Z)) {u v : Hy (Tensor n)}
    (hu : Q Z u ≲ σ) (hv : Q Z v ≲ σ) : Q Z (u+v) ≲ σ :=
  (Bound.of_le (h.mono fun c => Q_nonneg c (u+v)) (h.mono fun c => Q_add c u v)).trans
    (by ugrow [hu, hv])

private lemma Q_cost_sum (h : Ev (Causal Z)) {u : Hy (Axis → Tensor n)}
    (hu : ∀ a, Q Z (u a) ≲ σ) : Q Z (∑ a, u a) ≲ σ := by
  induction (Finset.univ : Finset Axis) using Finset.induction with
  | empty => simp only [Finset.sum_empty, Q, map_zero]; exact Bound.zero
  | @insert a _ ha ih =>
    simp only [Finset.sum_insert ha]
    exact Q_cost_add h (hu a) ih

private lemma Q_bounded {W : Hy (V 4)} (hw : ‖W‖ ≲ 1) (u : Hy (Tensor 0)) :
    Q W u ≲ refForm u u := by
  obtain ⟨v,hv⟩ := Lead.exists (.of_forall one_pos) hw
  have hf : Lead (bel 0 W W W) 1 (bel 0 v v v) := by
    simpa only [one_mul] using
      ((hv.map (bel_smooth 0).continuous.continuousAt).clm_apply hv).clm_apply hv
  refine calc
    Q W u ≲ ‖bel 0 W W W‖ * ‖u‖ * ‖u‖ := Bound.of_abs_le (.of_forall ?_)
    _ ≲ ‖u‖^2 := by ugrow [hf.bound]
    _ ≲ refForm u u := ((Lead.const _).coercive refForm_pos u).2
  intro i
  exact ((bel 0 W W W).le_opNorm₂ u u).trans (le_abs_self _)

/-- Uniform costs needed of the dual system. -/
structure Cheap (δ r : Hy ℝ) (G du : Hy (Axis → V 4)) (Z : Hy (V 4)) : Prop where
  positive : Ev (0 < δ)
  radius : δ ≲ r
  dual : Ev (Dual G du)
  causal : Ev (Causal Z)
  frame : ‖δ • Z‖ ≲ 1
  test (a : Axis) : mdot (du a) Z ≲ 1
  test_trace (a : Axis) : mdot (du a) (du a) * mdot Z Z ≲ 1

variable {δ r : Hy ℝ} {G du : Hy (Axis → V 4)}

private lemma Cheap.cost (h : Cheap δ r G du Z)
    (u : Hy (Tensor n)) (hu : ∀ l : Mark n, square (r^11 • sample l G u) ≲ σ) :
    Q Z u ≲ σ / δ^26 := by
  induction n with
  | zero =>
    have s : (r^11)^2 * refForm u u ≲ σ := by
      simpa only [sample_nil, square, map_smul, ofSpin_spin, smul_apply, smul_eq_mul,
        ← mul_assoc, sq] using hu List.Vector.nil
    have e : δ^4 * Q Z u ≲ refForm u u := by
      simpa only [Q, bel_scale, smul_apply, smul_eq_mul, mul_zero, add_zero] using Q_bounded h.frame u
    ugrow [e, s, h.positive, h.radius]
  | succ n ih =>
    have l (a : Axis) : Q Z (evalSlot (G a) u) ≲ σ / δ^26 :=
      ih _ (fun w => by simpa only [sample_cons] using hu (List.Vector.cons a w))
    have g (a : Axis) : Q Z (pureRow (du a) (evalSlot (G a) u)) ≲ σ / δ^26 := by
      simp only [pureRow_Q]
      ugrow [h.test a, h.test_trace a, l a]
    have he : Ev (Q Z u = Q Z (∑ a, pureRow (du a) (evalSlot (G a) u))) :=
      h.dual.mono fun hh => congrArg (Q Z) (pureRow_sum hh u).symm
    exact (Bound.of_ev_eq he).trans (Q_cost_sum h.causal g)

lemma Cheap.row (h : Cheap δ r G du Z) (u : Hy (Tensor (n+1))) (a : Axis) :
    Q Z (evalSlot (G a) u) ≲ pot r G u / δ^26 := by
  apply h.cost
  intro l
  refine .of_le (.of_forall (square_nonneg _)) (.of_forall ?_)
  intro i
  rw [← sample_cons]
  exact pot_le ..

end

/-!
## Uniform geometry at ends

A `Zoom` is a point in the collar of infinitesimal width. We price
quantities on all such Zooms; the result can then be applied for
sufficiently small *ordinary* widths. The coframe may grow like
1/x but the rescaled coframe stays bounded.
-/

structure Zoom (δ : Hy ℝ) (z : Hy (V 4)) : Prop where
  small : Near (𝓝[>] (0:ℝ)) δ
  zero : Ev (z 0 = 0)
  banded : Ev (x z ∈ band δ)

namespace Zoom
open scoped SmoothBranching.PolyFamily

variable {δ : Hy ℝ} {z : Hy (V 4)} (h : Zoom δ z)

-- Make z and δ inferable via h.

include h

lemma pos : Ev (0 < δ) := h.small.ev self_mem_nhdsWithin

lemma tiny : δ ≺₀ 1 :=
  (lead_one.mpr (h.small.mono nhdsWithin_le_nhds)).little_real

lemma side : Ev (End (x z)) :=
  ((h.small.ev end_eventually).and h.banded).mono fun ⟨e,b⟩ => e _ b

lemma xpos : Ev (0 < x z) :=
  h.side.mono fun e => e.out.1

lemma near : Near (𝓝 (stdlim z)) z := by
  refine near_stdlim _ (bound_one_iff.mpr ⟨2, (h.zero.and h.xpos).mono ?_⟩)
  intro i hx
  rw [abs_norm, ← tx_sp z, hx.1, norm_tx, norm_zero]
  exact max_le zero_le_two ((norm_le_rad _).trans (by rw [← two_sub_x]; exact sub_le_self _ hx.2.le))

lemma near_x : Near (𝓝 (x (stdlim z))) (x z) :=
  h.near.map_nhds continuous_x.continuousAt

private lemma in_band : x (stdlim z) ∈ Model.band :=
  ⟨(show (-1:ℝ)/10 < 0 by rarith).trans_le
    ((Near.const _).le h.near_x (h.xpos.mono fun p => p.le)),
   (h.near_x.le (Near.const _) (h.side.mono fun e => e.out.2.le)).trans_lt (by rarith)⟩

private lemma reg : x (stdlim z) < 2 := Model.band_lt h.in_band

lemma x_bd : x z ≲ 1 := (lead_one.mpr h.near_x).bound_real

lemma τ_size : τ (x z) ≐ δ := by
  have l := h.banded.mono fun b => b.1
  have u := h.banded.mono fun b => b.2
  ugrow [l, u, h.pos]

lemma radius : δ ≲ x z := by
  have e := h.τ_size
  unfold τ lapse at e
  ugrow [e, h.x_bd]

lemma sign_bd : sign (x z) ≲ 1 := by
  have e := h.side.mono fun t => t.sign_laws.1
  ugrow [e]

private lemma near_θ :
    Near (𝓝 ((Model.raw 0 (stdlim z)).cof)) (x z • Geo.θ 0 z) := by
  have cf : Continuous Raw.cof := by poly_fam
  have c := cf.continuousAt.comp
    (Model.contDiffAt_raw Model.zero_small h.in_band).continuousAt
  refine (h.near.map_nhds c).congr (h.xpos.mono ?_)
  intro i hx
  exact (smul_inv_smul₀ hx.ne' _).symm

lemma vol_bd : vol (Geo.θ 0 z) ≲ δ⁻¹^4 := by
  have c : Continuous (fun A : Mat 4 4 => A.det) := continuous_id.matrix_det
  have e := (lead_one.mpr (h.near_θ.map_nhds c.continuousAt)).bound_real
  simp only [Matrix.det_smul, Fintype.card_fin] at e
  unfold vol
  ugrow [e, h.radius, h.pos]

private lemma near_G (a : Axis) :
    ∃ v, Near (𝓝 v) (x z • G z a) := by
  have l := h.near_θ.prodMk (h.near.map_nhds (a.diff_vec h.reg).continuousAt)
  exact ⟨_, (l.map_nhds (continuous_fst.matrix_mulVec continuous_snd).continuousAt).congr
    (.of_forall (Matrix.smul_mulVec ..))⟩

-- A bounded combination of T,R is a cheap test if causal.

private lemma combo (t s : Hy ℝ) (ht : t ≲ 1) (hs : s ≲ 1)
    (Z : Hy (V 4)) (e : Ev (Z = t • T z + s • R z))
    (hc : Ev (Causal Z)) : Cheap δ (x z) (G z) (G' z) Z := by
  obtain ⟨u,hu⟩ := h.near_G .time
  obtain ⟨v,hv⟩ := h.near_G .radial
  obtain ⟨a,ha⟩ := Lead.exists_real (.of_forall one_pos) ht
  obtain ⟨b,hb⟩ := Lead.exists_real (.of_forall one_pos) hs
  have n : Near (𝓝 (a • u + b • v)) (x z • Z) := by
    refine (((lead_one.mp ha).smul hu).add ((lead_one.mp hb).smul hv)).congr (e.mono ?_)
    intro i eq
    rw [eq, smul_add, smul_comm t, smul_comm s]
  refine ⟨h.pos, h.radius, h.side.mono fun l => l.dual, hc, ?_, fun i => ?_, fun i => ?_⟩
  · have c := (lead_one.mpr n).bound
    simp only [norm_smul, Real.norm_eq_abs] at c ⊢
    ugrow [c, h.radius]
  · have g : Ev (mdot (G' z i) Z = t * (if i = .time then 1 else 0)
          + s * (if i = .radial then 1 else 0)) :=
      (e.and h.side).mono fun ⟨eq,l⟩ => by rw [eq, md_add, md_smul, md_smul, l.md_T, l.md_R]
    ugrow [g, ht, hs]
  · have c : Continuous (fun u : V 4 => mdot u u) := by poly_fam
    have l := (n.map_nhds c.continuousAt).mul <|
      h.near.map_nhds (traceFactor_cont i h.reg)
    refine (Bound.of_ev_eq (h.side.mono ?_)).trans (lead_one.mpr l).bound_real
    intro k hk
    rw [smul_md, md_smul, hk.md_dual]
    rarith

lemma cheap {c : Hy ℝ} (hc : Ev (0 ≤ c)) (hb : c ≲ δ⁻¹) :
    Cheap δ (x z) (G z) (G' z) (boost z c) :=
  h.combo _ _
    (by ugrow [hb, h.x_bd, h.τ_size, h.tiny])
    (by ugrow [hb, h.sign_bd, h.τ_size, h.tiny])
    _ (h.side.mono fun e => e.boost_eq c)
    ((h.side.and hc).mono fun ⟨e,p⟩ => e.causal_boost p)

lemma slope_bd : slope δ (x z) ≲ δ⁻¹ := by
  have b : τ (x z) / δ - 1 ≲ 1 := by ugrow [h.τ_size]
  obtain ⟨r,hr⟩ := Lead.exists_real (.of_forall one_pos) b
  have c : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have l := (hr.map (c.continuous_deriv (by simp)).continuousAt).bound_real
  simp only [slope, χ_deriv]
  ugrow [l, h.x_bd, h.sign_bd]

end Zoom

/-!
## Potential bounds on the two flux inputs

The time slot costs nothing extra; the `X` slot can afford several
more inverse powers.
-/

private def t (z : V 4) : ℝ :=
  -(Model.s 0 (x z) / Geo.root 0 z * Geo.R 0 z)

private def s (z : V 4) : ℝ :=
  Geo.root 0 z * (-x z)

private lemma Xi (z : V 4) : Geo.Xi 0 z = t z • T z + s z • R z := by
  have rv : Geo.Rv z = -x z • Axis.radial.vec z := by
    rw [Geo.Rv, dpolar, Axis.vec, ← tx_smul, mul_zero, smul_zero, zero_sub,
      neg_smul (x z ^ 2), neg_neg, smul_smul, neg_mul_neg, sq]
  have j : Geo.J 0 z = 0 := by simp [Geo.J, dpolar]
  rw [Geo.Xi, Geo.X, rv, Geo.P, j, add_zero, Matrix.mulVec_sub]
  simp only [Matrix.mulVec_smul, smul_smul]
  rw [← Geo.Li, li_eq, sub_eq_add_neg, ← neg_smul, add_comm]
  rfl

namespace Zoom

variable {δ : Hy ℝ} {z : Hy (V 4)} (h : Zoom δ z)
include h

private lemma r_bd : Geo.r z ≲ δ⁻¹ := by
  unfold Geo.r
  ugrow [h.radius, h.pos]

private lemma R_bd : Geo.R 0 z ≲ δ⁻¹^2 := by
  simp only [Geo.R, Model.spinSq_zero, add_zero]
  ugrow [h.r_bd]

private lemma Δ_bd : Geo.Δ 0 z ≲ δ⁻¹^2 := by
  simp only [Geo.Δ, Model.mass_zero]
  ugrow [h.r_bd, h.R_bd, h.tiny, h.pos]

private lemma Δ_lower : δ ≲ Geo.Δ 0 z := by
  have e : Ev (Geo.Δ 0 z * x z^3 = τ (x z)) := h.xpos.mono fun p => by
    rw [Geo.Δ, Geo.R, Geo.r, Model.spinSq_zero, Model.mass_zero, τ, lapse]
    field_simp
    rarith
  ugrow [e, h.x_bd, h.τ_size]

lemma f_bd : Geo.f 0 z ≲ δ⁻¹^3 := by
  have l : Ev (1 ≤ Geo.r z - 1) := h.side.mono fun e => by
    rw [Geo.r, le_sub_iff_add_le, ← one_div, le_div_iff₀ e.out.1]
    rarith [e.out.2]
  simp only [Geo.f, Model.mass_zero]
  ugrow [l, h.Δ_bd, h.R_bd, h.r_bd, h.pos, h.tiny]

private lemma s_bd : s z ≲ δ⁻¹^3 := by
  unfold s Geo.root
  ugrow [h.Δ_bd, h.x_bd, h.pos, h.tiny]

private lemma t_bd : t z ≲ δ⁻¹^3 := by
  have shift : Model.s 0 (x z) ≲ 1 := by
    simp only [Model.s, P_eq]
    ugrow [h.sign_bd, h.x_bd, h.τ_size, h.tiny]
  have lo : δ ≲ Geo.root 0 z := by
    unfold Geo.root
    ugrow [h.side.mono (fun e => e.ext.pos), h.Δ_lower, h.tiny]
  unfold t
  ugrow [shift, lo, h.R_bd, h.pos]

variable {m : ℕ} (F : Hy (Tensor (m+1)))

lemma cost_time :
    Q (boost z δ⁻¹) (evalSlot (T z) F) ≲ pot (x z) (G z) F / δ^26 :=
  (h.cheap (h.pos.mono fun p => (inv_pos.mpr p).le) .rfl).row F .time

lemma cost_X :
    Q (T z) (evalSlot (Geo.Xi 0 z) F) ≲ pot (x z) (G z) F / δ^32 := by
  have c := h.cheap (Ev.of_forall zero_le_one) (by ugrow [h.pos, h.tiny])
  simp only [boost_one] at c
  simp only [Xi, map_add, map_smul, add_apply, smul_apply, T, R]
  apply Q_cost_add c.causal
  · simp only [Q_smul]
    ugrow [c.row F .time, h.t_bd]
  · simp only [Q_smul]
    ugrow [c.row F .radial, h.s_bd]

end Zoom

/-!
## Two-end flux estimate

Payment required to absorb all the bad-sign flux is bounded by δ times
the potential. The statement is an ordinary inequality for the reference
Schwarzschild geometry, uniform on each sufficiently small collar and
applying to arbitrary jet inputs.
-/

@[expose] public section

variable {m : ℕ}

/-- Tested by gradient of the cutoff. -/
def flux (δ : ℝ) (z : V 4) (u w : Tensor m) : ℝ :=
  term z (grad (Geo.e 0 z) (dχ δ z)) u w

def Paid (m : ℕ) (η δ : ℝ) : Prop :=
  ∀ z : V 4, z 0 = 0 → x z ∈ band δ → ∀ F : Tensor (m+1),
    0 ≤ weight δ * flux δ z (evalSlot (Geo.Li 0 z) F) (evalSlot (Geo.Li 0 z) F) +
      η * flux δ z (evalSlot (Geo.Xi 0 z) F) (evalSlot (Geo.Yi 0 z) F) +
      δ * pot (x z) (G z) F

private def loss (δ : ℝ) (z : V 4) (c : ℝ) (u v : Tensor m) : ℝ :=
  vol (Geo.θ 0 z) * slope δ (x z) *
    ((weight δ * (4/δ⁻¹^300) * Q (boost z δ⁻¹) u +
      (c^2 / weight δ) * Q (T z) v) / 2)

private lemma flux_loss (hm : 999 ≤ m) {δ : ℝ} {z : V 4} (he : End (x z))
    (hd : 0 < δ) (hb : 2 ≤ δ⁻¹) (u v : Tensor m) (η f : ℝ) :
    0 ≤ weight δ * flux δ z u u + η * flux δ z v (f • u) + loss δ z (η*f) u v := by
  have ha : 0 < weight δ := pow_pos (inv_pos.mpr hd) _
  have l := absorb hm he.causal_H he.causal_J (H_add_J z) u v hb ha (η*f)
  have s : 0 ≤ vol (Geo.θ 0 z) * slope δ (x z) :=
    mul_nonneg (abs_nonneg _) (he.slope_nonneg hd)
  simp only [flux, term, li_eq, he.grad_dχ, map_smul, smul_apply, smul_eq_mul]
  unfold loss boost
  rarith [s * l]

private lemma loss_le {δ : Hy ℝ} {z : Hy (V 4)} (h : Zoom δ z)
    (F : Hy (Tensor (m+1))) (η : ℝ) :
    Ev (loss δ z (η * Geo.f 0 z) (evalSlot (T z) F) (evalSlot (Geo.Xi 0 z) F) ≤
      δ * pot (x z) (G z) F) := by
  have l : Ev (0 ≤ pot (x z) (G z) F) := .of_forall (pot_nonneg ..)
  unfold loss weight
  ugrow [h.pos, h.tiny, h.vol_bd, h.slope_bd, h.f_bd, h.cost_time F, h.cost_X F, l]

theorem paid (hm : 999 ≤ m) (η : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Paid m η δ := by
  unfold Paid
  refine eventually_iff_near.mpr fun δ hδ => ev_forall.mpr fun z =>
    ev_imp.mpr fun hz => ev_imp.mpr fun hz' => ev_forall.mpr fun F => ?_
  have h : Zoom δ z := ⟨hδ, hz, hz'⟩
  have hb : Ev (2 ≤ δ⁻¹) := by ugrow [h.pos, h.tiny]
  filter_upwards [h.side, h.pos, hb, loss_le h F η] with i e p b l
  rw [Geo.Yi_zero, map_smul, smul_apply, li_eq]
  exact (flux_loss hm e p b ..).trans (add_le_add le_rfl l)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.Ends
