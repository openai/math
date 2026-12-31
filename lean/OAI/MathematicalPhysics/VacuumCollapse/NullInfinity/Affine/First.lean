module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine.Dynamics
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine.Gronwall

/-!
# The arriving ray

Compute asymptotics of velocity and transport.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine

set_option autoImplicit false

noncomputable section

open SmoothBranching

open Set Filter
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {S : Scene}

/-!
## The arrival velocity

Compare Paper II "Transverse arrivals". In the first patch,
work at the future end of the photon interval (as yet possibly finite).

The directional bounds for conformal velocity v yield growth control
for both v and v_y, with the same weight depending only on *position*.
Because we have arrival, this weight has a finite total. Thus v converges;
if the limit v_y were zero, v_y would actually vanish eventually (impossible
as y must tend to zero). We also prove physical affine completeness at
this end.
-/

section

/-! ### Weight -/

def weight (P : Patch S) (z : V 4) :=
  P.C * (P.C * (u z - y z) - 2 * √(y z))

lemma Step.growth {P : Patch S} {x v : ℝ → V 4} {r t : ℝ}
    (s : Step P x v r t) :
    Growth (weight P ∘ x) v t ∧
    Growth (weight P ∘ x) (fun t => y (v t)) t := by
  let m := P.C * (u (v t) - y (v t)) - y (v t) / √(y (x t))
  have d : D r (weight P ∘ x) (P.C * m) t :=
    ((((s.dx.coord 0).sub s.dy).csmul P.C).sub
      (((s.dy.sqrt s.height.ne').csmul 2).congr
        (show (2 : ℝ) * _ = y (v t) / √(y (x t)) by ring))).csmul P.C
  have le : ‖v t‖ - y (v t) / √(y (x t)) ≤ m :=
    sub_le_sub s.directional.temporal le_rfl
  have m0 : 0 ≤ m :=
    (sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg s.directional.sign
      (Real.sqrt_nonneg _)).trans (norm_nonneg _))).trans le
  have hn := mul_nonneg s.pos.le (mul_nonneg P.nonneg m0)
  refine ⟨Growth.of d.real hn s.dv.hd ?_, Growth.of d.real hn (s.dv.coord 1).hd ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg s.pos.le, norm_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (s.directional.conn.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le P.nonneg) (norm_nonneg _))) s.pos.le
  · have hz : ‖y (v t)‖ = -y (v t) := abs_of_nonpos s.directional.sign
    rw [Pi.neg_apply, norm_smul, Real.norm_of_nonneg s.pos.le, norm_neg, mul_assoc, hz]
    exact mul_le_mul_of_nonneg_left (s.directional.hess.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le P.nonneg)
        (neg_nonneg.mpr s.directional.sign))) s.pos.le

namespace Arrival

variable (a : Arrival S)

public abbrev height (t) := y (a.x t)

local notation "l" => upperEnd a.I

lemma nonempty : a.I.Nonempty := ⟨0, a.zero⟩

lemma step : ∀ᶠ t in l, Step a.start a.x a.v (rate S.c (a.x t)) t := by
  filter_upwards [a.chart, upperEnd_mem a.I] with t h ht
  exact a.start.step S.positive a.light (a.lives ht) h

lemma lim_height : Tendsto a.height l (𝓝 0) := by
  rw [← (a.start.trace a.dom).boundary]
  exact height_tendsto a.tendsto

lemma lim_weight :
    Tendsto (weight a.start ∘ a.x) l (𝓝 (weight a.start (a.start.q 0))) :=
  tendsto_const_nhds.mul ((tendsto_const_nhds.mul
    ((tendsto_pi_nhds.mp a.tendsto _).sub (height_tendsto a.tendsto))).sub
    ((height_tendsto a.tendsto).sqrt.const_mul 2))

lemma velocity : ∃ z, Tendsto a.v l (𝓝 z) :=
  Growth.converges a.interval a.nonempty a.lim_weight (a.step.mono fun _ s => s.growth.1)

/-- Height going to zero forces infinite relative growth. -/
lemma no_control {A : ℝ → ℝ} {L} (ha : Tendsto A l (𝓝 L))
    (h : ∀ᶠ t in l, Growth A a.height t) : False := by
  have := upperEnd_neBot a.nonempty
  obtain ⟨_, s, hz⟩ := (a.step.and (Growth.vanishes a.interval a.nonempty ha h a.lim_height)).exists
  exact s.height.ne' hz

lemma transverse {z} (hz : Tendsto a.v l (𝓝 z)) : y z < 0 := by
  have := upperEnd_neBot a.nonempty
  have hy := height_tendsto hz
  have sign : y z ≤ 0 :=
    le_of_tendsto hy (a.step.mono fun _ s => s.directional.sign)
  refine sign.lt_of_ne fun he => ?_
  rw [he] at hy
  have vanishes := Growth.vanishes a.interval a.nonempty a.lim_weight
    (a.step.mono fun _ s => s.growth.2) hy
  apply a.no_control (L := 0) tendsto_const_nhds
  filter_upwards [a.step, vanishes] with t s hv
  apply Growth.of (hasDerivAt_const t 0) le_rfl s.dy.real
  rw [hv, mul_zero, norm_zero, zero_mul]

/-- For large t height obeys a growth bound of rate 1 by the velocity limit
and r being quadratic. So t itself must be unbounded. -/
lemma unbounded : l ≤ atTop := by
  rcases tendsto_atTop_of_monotone
    (show Monotone (Subtype.val : a.I → ℝ) from fun _ _ h => h) with h | ⟨L, h⟩
  · exact h
  have hl : Tendsto id l (𝓝 L) := tendsto_map'_iff.mpr h
  exfalso
  apply a.no_control hl
  obtain ⟨z, hz⟩ := a.velocity
  let F t := a.height t * y (a.v t) / S.c ^ 2
  have hf : Tendsto F l (𝓝 0) := by
    simpa only [zero_mul, zero_div] using
      (a.lim_height.mul (height_tendsto hz)).div_const (S.c ^ 2)
  filter_upwards [a.step, hf.norm.eventually_lt_const (show ‖(0 : ℝ)‖ < 1 by simp)]
    with t s ht
  apply Growth.of (hasDerivAt_id _) zero_le_one s.dy.real
  have e : rate S.c (a.x t) * y (a.v t) = F t * a.height t := by
    dsimp only [rate, F, height]
    ring
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)

public lemma complete : Ici 0 ⊆ a.I := by
  have := upperEnd_neBot a.nonempty
  intro s hs
  obtain ⟨t, ht, hst⟩ := ((upperEnd_mem a.I).and (a.unbounded (eventually_ge_atTop s))).exists
  exact a.interval.out a.zero ht ⟨hs, hst⟩

lemma top : l = atTop := map_val_atTop_of_Ici_subset a.complete

public lemma v_lim : ∃ z, y z < 0 ∧ Tendsto a.v atTop (𝓝 z) := by
  obtain ⟨z, hz⟩ := a.velocity
  exact ⟨z, a.transverse hz, a.top ▸ hz⟩

public lemma x_lim : Tendsto a.x atTop (𝓝 (a.start.q 0)) :=
  a.top ▸ a.tendsto

lemma height_lim : Tendsto a.height atTop (𝓝 0) :=
  a.top ▸ a.lim_height

public lemma mem_final : ∀ᶠ t in atTop, t ∈ a.I :=
  a.top ▸ upperEnd_mem a.I

public lemma source_final : ∀ᶠ t in atTop, a.η t ∈ a.start.e.source :=
  a.top ▸ a.chart

end Arrival

end

/-!
## The transported direction: screen projection

Along the arriving ray v, write b = j/v_y for the coefficient
of N, j = h(v,w) the fixed pairing with transported w. Resolve
  w = b N + y Y,  Y = Z + a v,  h(Z,v) = Z_y = 0.
As in the paper we differentiate Z (here Z includes division by y).
Rather than an intrinsic projected derivative, we compute componentwise,
using the projection along v onto the y-component-zero subspace.

Key formulas at the end of this section:
* `screen`: derivative of Z
* `null_screen`: -2 j a = y h(Z,Z).
-/

section

namespace Transport
open scoped SmoothBranching.RealArith
open SmoothBranching.Coord

section

def β (j : ℝ) (v : V 4) := (y v)⁻¹ * j
def coeff (v w : V 4) := β (y w) v
def proj (v w : V 4) := w - coeff v w • v

variable (P : Patch S)

def Y (j : ℝ) (x v w : V 4) := P.dev x w (β j v) (y x)
def Z (j : ℝ) (x v w : V 4) := proj v (Y P j x v w)

/-- The Hessian with leading multiple of N canceled. -/
def R (x v : V 4) := P.Hess x v + coeff v (P.Γ x v v) • P.N x

def forcing (j : ℝ) (x v : V 4) := (y x)⁻¹ • β j v • R P x v

end

variable {P : Patch S} {x v w : ℝ → V 4} {j r t : ℝ}

lemma beta_mul (j : ℝ) {p : V 4} (h : y p ≠ 0) : β j p * y p = j := by
  rw [mul_comm, β, mul_inv_cancel_left₀ h]

/-- Differentiate this moving projection of a field w.
If w' = F + a v + coeff(v,w) v', then the v' terms drop out,
and the part a v is irrelevant under projection. -/
lemma d_proj {g F : V 4} {a : ℝ} (dv : D r v g t) (hv : y (v t) ≠ 0)
    (dw : D r w (F + a • v t + coeff (v t) (w t) • g) t) :
    D r (fun t => proj (v t) (w t)) (proj (v t) F) t := by
  have dc : D r (fun t => coeff (v t) (w t)) (coeff (v t) F + a) t := by
    refine ((dv.coord 1).invsmul (dw.coord 1) hv).congr ?_
    change (y (v t))⁻¹ * ((y F + a * y (v t) + coeff (v t) (w t) * y g)
      - y g * coeff (v t) (w t)) = (y (v t))⁻¹ * y F + a
    rarith [inv_mul_cancel₀ hv * a]
  refine (dw.sub (dc.smul dv)).congr ?_
  rw [proj, add_smul]
  abel

variable (s : ParallelStep P x v w j r t) (hv : y (v t) ≠ 0)
include s hv

lemma d_beta : D r (fun t => β j (v t))
    (β j (v t) * coeff (v t) (P.Γ (x t) (v t) (v t))) t := by
  refine ((s.dv.coord 1).invsmul (D.const _ _ j) hv).congr ?_
  rw [Pi.neg_apply, zero_sub, neg_smul, neg_neg, smul_smul]
  exact mul_comm _ _

/-- Before projection: modulo v, ∇ Y is minus the forcing.
Indeed, ∇ w = v_y Y modulo v; thus y ∇ Y = - ∇(b N)
modulo v, and ∇(b N) = b R by the formula for b'. -/
lemma d_Y : ∃ a : ℝ,
    D r (fun t => Y P j (x t) (v t) (w t))
      (a • v t - forcing P j (x t) (v t) - P.Γ (x t) (v t) (Y P j (x t) (v t) (w t))) t := by
  let c := (y (x t))⁻¹ * y (w t)
  have dw : D r w (c • v t + y (v t) • (Y P j (x t) (v t) (w t)) - P.Γ (x t) (v t) (w t)) t := by
    refine s.eqn.congr ?_
    rw [Y, Patch.dev, smul_comm (y (v t)) (y (x t))⁻¹, mul_smul (y (x t))⁻¹, ← smul_add,
      smul_sub (y (v t)), smul_smul, mul_comm (y (v t)), beta_mul j hv,
      ← add_sub_assoc, add_comm (y (w t) • v t)]
  refine ⟨(y (x t))⁻¹ * c, (s.toStep.d_dev dw (d_beta s hv) s.toStep.dy
    s.toStep.height.ne').congr ?_⟩
  rw [Y, add_sub_cancel_right, forcing, R, mul_smul (β j (v t)), ← smul_add,
    smul_sub (y (x t))⁻¹, smul_smul]

lemma screen : D r (fun t => Z P j (x t) (v t) (w t))
    (proj (v t) (-forcing P j (x t) (v t) - P.Γ (x t) (v t) (Z P j (x t) (v t) (w t)))) t := by
  obtain ⟨a, hd⟩ := d_Y s hv
  refine d_proj (a := a) s.dv hv (hd.congr ?_)
  rw [Z, proj, PatchData.Γ, christApply_sub_right, christApply_smul_right, smul_neg]
  abel

lemma null_screen :
    -2 * j * coeff (v t) (Y P j (x t) (v t) (w t)) =
      y (x t) * bil (P.h (x t)) (Z P j (x t) (v t) (w t)) (Z P j (x t) (v t) (w t)) := by
  have o := s.toStep.optical
  have hvY : bil (P.h (x t)) (v t) (Y P j (x t) (v t) (w t)) = 0 := by
    rw [Y, Patch.dev, bil_smul_right, bil_sub_right, bil_smul_right, o.dual, beta_mul j hv,
      s.pair, sub_self, mul_zero]
  rw [Z, proj, bil_sub_self o.metric.isSymm, bil_smul_smul, s.null,
    bil_smul_right, bil_comm o.metric.isSymm (Y P j (x t) (v t) (w t)) (v t),
    hvY, mul_zero, mul_zero, mul_zero,
    add_zero, sub_zero, Y, Patch.null_dev o s.light _ s.toStep.height.ne', coeff, β, β]
  ring

end Transport

end

/-!
## Estimates on the transported direction

The leading Hessian term drops out of the screen equation.
The resulting forcing, of order 1/√y, can be integrated against
conformal affine time due to transversality: we use -2√y as
a Gronwall weight. With nullness this gives Y bounded.

`Test.ready` and `Ready.velocity`: the positive limit bStar of the measured ratio exists,
deviation goes to zero, and w has the claimed limit.
-/

section

namespace Transport

/-- Inhomogeneous growth trick: A convergent,
f' = A' F where F is at most linear in f. Apply growth convergence
to (f, 1). -/
lemma bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → ℝ} {f F : ℝ → E} {L}
    (hA : Tendsto A atTop (𝓝 L))
    (hf : O atTop (fun t => ‖(f t, (1 : ℝ))‖) F)
    (hd : ∀ᶠ t in atTop, ∃ b ≥ 0, HasDerivAt A b t ∧ D b f (F t) t) :
    O atTop 1 f := by
  obtain ⟨c, hc, hg⟩ := hf.exists_nonneg
  have g : ∀ᶠ t in atTop, Growth (fun t => c * A t) (fun t => (f t, (1 : ℝ))) t := by
    filter_upwards [hd, hg.bound] with t ⟨b, hb, hA', hf'⟩ ht
    refine Growth.of (hA'.const_mul c) (mul_nonneg hc hb)
      (hf'.hd.prodMk (hasDerivAt_const t (1 : ℝ))) ?_
    rw [Prod.norm_def, norm_smul, Real.norm_of_nonneg hb, norm_zero,
      max_eq_left (mul_nonneg hb (norm_nonneg _)), mul_comm c b, mul_assoc]
    rw [norm_norm] at ht
    exact mul_le_mul_of_nonneg_left ht hb
  rw [← upperEnd_univ] at hA g ⊢
  obtain ⟨z, hz⟩ := Growth.converges ordConnected_univ univ_nonempty (hA.const_mul c) g
  exact O.bd hz.fst_nhds

variable {P : Patch S} {x v w : ℝ → V 4} {r : ℝ → ℝ} {j : ℝ}

structure Tail (P : Patch S) (x v w : ℝ → V 4) (j : ℝ) (r : ℝ → ℝ) : Prop where
  pairing : j ≠ 0
  step : ∀ᶠ t in atTop, ParallelStep P x v w j (r t) t
  negative : ∀ᶠ t in atTop, y (v t) < 0
  velocity : O atTop 1 v
  inverse : O atTop 1 (fun t => (y (v t))⁻¹)
  zero : Tendsto (fun t => y (x t)) atTop (𝓝 0)

namespace Tail

variable (h : Tail P x v w j r)
include h

lemma optical : ∀ᶠ t in atTop, P.Optical (x t) :=
  h.step.mono fun _ s => s.toStep.optical

lemma remainder : O atTop (fun t => √(y (x t))) (fun t => R P (x t) (v t)) := by
  -- R is the projection of the small Hessian remainder along N to v-perp;
  -- this follows from the pairing of v with ∇ N, namely -Γ(v,v)_y.
  have a := O.mixed h.optical (O.refl _ _) h.velocity
  apply (a.sub ((h.inverse.mul' (O.bilinear h.optical h.velocity a)).smul
    (O.normal h.optical))).eq
  filter_upwards [h.step, h.negative] with t s ht
  rw [R, bil_sub_right, P.down s.target, bil_smul_right, s.toStep.optical.dual,
    mul_sub, mul_neg, mul_left_comm _ (P.ψ _ * _), inv_mul_cancel₀ ht.ne, mul_one,
    sub_smul, sub_sub_sub_cancel_right, neg_smul, sub_neg_eq_add]
  rfl

lemma force : O atTop 1 (fun t => √(y (x t)) • forcing P j (x t) (v t)) := by
  have hb : O atTop 1 (fun t => β j (v t)) := h.inverse.mul (O.const j)
  apply (Asymptotics.IsBigO.smul (O.refl atTop (fun t => √(y (x t)) * (y (x t))⁻¹))
    (hb.smul' h.remainder)).congr'
  · exact Eventually.of_forall fun _ => mul_smul ..
  · filter_upwards [h.optical] with t o
    rw [smul_eq_mul, mul_right_comm, Real.mul_self_sqrt o.pos.le, mul_inv_cancel₀ o.pos.ne']
    rfl

lemma project {g σ : ℝ → ℝ} {f : ℝ → V 4}
    (hf : O atTop g (fun t => σ t • f t)) :
    O atTop g (fun t => σ t • proj (v t) (f t)) := by
  have hy : O atTop g (fun t => σ t * y (f t)) :=
    hf.norm.mono (Eventually.of_forall fun t => norm_le_pi_norm (σ t • f t) 1)
  apply (hf.sub ((h.inverse.mul' hy).smul h.velocity)).eq
  refine Eventually.of_forall fun t => ?_
  rw [proj, coeff, β, smul_sub, smul_smul, mul_left_comm (σ t)]

lemma bounded_screen : O atTop 1 (fun t => Z P j (x t) (v t) (w t)) := by
  let z t := Z P j (x t) (v t) (w t)
  let g t := ‖(z t, (1 : ℝ))‖
  have zz : O atTop g z := (O.refl _ g).mono (Eventually.of_forall fun _ => le_max_left _ _)
  have one : O atTop g (1 : ℝ → ℝ) :=
    (O.refl _ g).mono (Eventually.of_forall fun _ => le_max_right _ _)
  let f t := -forcing P j (x t) (v t) - P.Γ (x t) (v t) (z t)
  have hf : O atTop g (fun t => √(y (x t)) • f t) := by
    apply ((h.force.neg.trans one).sub (O.gamma h.optical h.velocity zz)).eq
    refine Eventually.of_forall fun t => ?_
    unfold f
    rw [smul_sub, smul_neg]
  -- So √y times the conformal-time slope of z is controlled by g;
  -- for weight A = -2√y we get the same for z'/A', by transversality.
  apply bounded (f := z) (h.zero.sqrt.const_mul (-2))
    (h.inverse.neg.smul' (h.project hf))
  filter_upwards [h.step, h.negative] with t s ht
  have hy := s.toStep.height
  have hs := Real.sqrt_pos_of_pos hy
  let d := -y (v t) / √(y (x t))
  have inv : d * (-(y (v t))⁻¹ * √(y (x t))) = 1 := by
    unfold d
    rw [← inv_neg, div_eq_mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hs.ne',
      mul_one, mul_inv_cancel₀ (neg_pos.mpr ht).ne']
  refine ⟨r t * d, (mul_pos s.pos (div_pos (neg_pos.mpr ht) hs)).le, ?_, ?_⟩
  · refine ((s.toStep.dy.sqrt hy.ne').real.const_mul (-2)).congr_deriv ?_
    unfold d
    ring
  · rw [D, smul_smul (-(y (v t))⁻¹), smul_smul, mul_assoc, inv, mul_one]
    exact screen s ht.ne

lemma bounded_Y : O atTop 1 (fun t => Y P j (x t) (v t) (w t)) := by
  have z := h.bounded_screen
  have c : O atTop 1 (fun t => coeff (v t) (Y P j (x t) (v t) (w t))) := by
    apply ((O.const ((-2 * j)⁻¹)).mul ((O.bd h.zero).mul (O.bilinear h.optical z z))).eq
    filter_upwards [h.step, h.negative] with t s ht
    rw [← null_screen s ht.ne, inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) h.pairing)]
  exact (z.add (c.smul h.velocity)).eq (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)

lemma deviation :
    Tendsto (fun t => P.deviation (x t) (w t) (β j (v t))) atTop (𝓝 0) := by
  have hs : Tendsto (fun t => √(y (x t))) atTop (𝓝 0) := by simpa using h.zero.sqrt
  refine (((O.refl _ _).smul h.bounded_Y).trans_tendsto hs).congr' ?_
  filter_upwards [h.optical] with t o
  exact (P.deviation_eq _ _ o.pos).symm

end Tail
end Transport

public structure Ready (a : Arrival S) (W : ℝ → V 4) (bStar : ℝ) : Prop extends Test a W where
  positive : 0 < bStar
  ratio : Tendsto (a.ratio W) atTop (𝓝 bStar)
  deviation : Tendsto (fun t => a.start.deviation (a.x t) (a.w W t) (a.ratio W t)) atTop (𝓝 0)

/-! Now apply this to any test along our arrival. -/

variable {a : Arrival S} {W : ℝ → V 4}

open Transport in
public lemma Test.ready (h : Test a W) : ∃ bStar, Ready a W bStar := by
  obtain ⟨z, hn, hz⟩ := a.v_lim
  have hy := height_tendsto hz
  have hi := hy.inv₀ hn.ne
  have tail : Tail a.start a.x a.v (a.w W) (a.pair W 0) (rate S.c ∘ a.x) := by
    refine ⟨h.neg.ne, ?_, hy.eventually_lt_const hn, O.bd hz, O.bd hi, a.height_lim⟩
    filter_upwards [eventually_gt_atTop 0, a.source_final] with t ht hs
    exact h.step (mem_of_superset (Ici_mem_nhds ht) a.complete) hs
  -- Eventually β with the fixed pairing equals the measured ratio.
  have eq : (fun t => β (a.pair W 0) (a.v t)) =ᶠ[atTop] a.ratio W := by
    filter_upwards [a.mem_final] with t ht
    rw [Arrival.ratio, h.pair ht, div_eq_inv_mul]
    rfl
  refine ⟨β (a.pair W 0) z, h, mul_pos_of_neg_of_neg (inv_neg''.mpr hn) h.neg,
    (hi.mul_const _).congr' eq, tail.deviation.congr' ?_⟩
  exact eq.mono fun _ he => congrArg _ he

public lemma Arrival.height_pos (a : Arrival S) : ∀ᶠ t in atTop, 0 < a.height t :=
  a.source_final.mono fun _ hs => (a.start.optical (a.start.e.map_source hs)).pos

lemma Arrival.normal (a : Arrival S) :
    Tendsto (fun t => a.start.N (a.x t)) atTop (𝓝 (a.start.N (a.start.q 0))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (a.source_final.mono fun _ hs => (a.start.trace a.dom).modulus (a.start.e.map_source hs)) ?_
  simpa only [Real.sqrt_zero, add_zero, mul_zero] using
    (((tendsto_iff_norm_sub_tendsto_zero.mp a.x_lim).add a.height_lim.sqrt).const_mul a.start.C)

public lemma Ready.velocity {bStar} (h : Ready a W bStar) :
    Tendsto (a.w W) atTop (𝓝 (bStar • a.start.N (a.start.q 0))) := by
  have lim := (a.height_lim.sqrt.smul h.deviation).add (h.ratio.smul a.normal)
  rw [smul_zero, zero_add] at lim
  exact lim.congr' (a.height_pos.mono fun _ ht =>
    (a.start.resolve _ _ _ (Real.sqrt_pos_of_pos ht).ne').symm)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine
