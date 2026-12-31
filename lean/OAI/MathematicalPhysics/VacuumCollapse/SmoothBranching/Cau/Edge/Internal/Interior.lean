module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Edge.Internal.Control
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Expansion and energy estimates at infinity

Two estimates using the physical connection inside an edge chart
(the physical metric is `G`, in coordinates).

* Strict expansion in the outgoing direction L near the boundary:
  on unit spacelike vectors v orthogonal to L,
  G(L, Γ(v,v)) ≤ −1/(2y).
  This is the sign needed for a second-variation test.
* Energy estimate in the complementary direction X:
  along a causal geodesic with velocity v,
  the nonnegative energy −G(X,v) has derivative bounded above by
  O(energy · (u′−y′)), with a uniform constant up to the boundary.
  This is a minor variant of the argument of CLK W4a.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Edge.Internal

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith

open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix
attribute [local irreducible] Lor.inChart

variable {N : Mfd 4} {h : Lor N}

/-- The local bounds and conformal rescaling, at an interior point. -/
public structure Interior (E : Edge h) (G : V 4 → Mat 4 4) (x : V 4) (C : ℝ) : Prop
    extends E.Control x C where
  pos : 0 < x 1
  metric : Coord.IsMetricAt 1 G x
  conf : ∀ᶠ z in 𝓝 x, ∀ v w, (z 1)^2 * bil (G z) v w = bil (E.H z) v w

/-! ## Derivative tools -/

public lemma deriv_bil {A : ℝ → Mat 4 4} {A' : Mat 4 4} {u v : ℝ → V 4} {u' v' : V 4} {t : ℝ}
    (hA : HasDerivAt A A' t) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun t => bil (A t) (u t) (v t))
      (bil (A t) (u t) v' + bil A' (u t) (v t) + bil (A t) u' (v t)) t := by
  have h := ContinuousLinearMap.hasDerivAt_of_bilinear (B := mulVecB) (fun _ => hA) (fun _ => hv)
  have d := ContinuousLinearMap.hasDerivAt_of_bilinear (B := dotProductB) (fun _ => hu) (fun _ => h)
  simpa only [mulVecB_apply, dotProductB_apply, dotProduct_add, bil] using d

public lemma deriv_const_bil {A : ℝ → Mat 4 4} {A' : Mat 4 4} {t : ℝ}
    (hA : HasDerivAt A A' t) (u v : V 4) :
    HasDerivAt (fun t => bil (A t) u v) (bil A' u v) t := by
  simpa only [bil_zero_right, bil_zero_left, zero_add, add_zero] using
    deriv_bil hA (hasDerivAt_const t u) (hasDerivAt_const t v)

public lemma deriv_entry {A : ℝ → Mat 4 4} {A' : Mat 4 4} {t : ℝ}
    (hA : HasDerivAt A A' t) (i j : Fin 4) :
    HasDerivAt (fun t => A t i j) (A' i j) t := by
  simpa only [bil_single] using deriv_const_bil hA (Pi.single i 1) (Pi.single j 1)

/-- To compare derivatives along a line. -/
public lemma deriv_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 4 → F} {x : V 4} (hf : DifferentiableAt ℝ f x)
    {z : ℝ → V 4} {v : V 4} {t : ℝ} (hz : HasDerivAt z v t) (he : z t = x) :
    HasDerivAt (fun s => f (z s)) (fderiv ℝ f x v) t := by
  subst x
  exact hf.hasFDerivAt.comp_hasDerivAt t hz

public lemma deriv_line (x v : V 4) :
    HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

lemma bil_lower (A : Mat 4 4) (v w : V 4) :
    -(16 * ‖A‖ * ‖v‖ * ‖w‖) ≤ bil A v w := by
  have h := abs_bil_le A v w
  norm_num only [Nat.cast_ofNat, Nat.reducePow] at h
  rarith [(abs_le.mp h).1]

namespace Interior

variable {E : Edge h} {G : V 4 → Mat 4 4} {x : V 4} {C : ℝ}
variable (p : Interior E G x C)
include p

lemma cpos : 0 < C := zero_lt_one.trans_le p.one

lemma bound : BoundsAt E.X E.H x C := p.bounds p.pos.ne'

public lemma eq (v w : V 4) :
    (x 1)^2 * bil (G x) v w = bil (E.H x) v w :=
  p.conf.self_of_nhds v w

lemma diff : DifferentiableAt ℝ G x :=
  p.metric.contDiffAt.differentiableAt one_ne_zero

/-! ## Outgoing expansion -/

lemma mixed_zero (v : V 4) (hv : v 0 = 0) :
    bil (fderiv ℝ G x v) L v = 0 := by
  let z (s : ℝ) := x + s • v
  have hz : HasDerivAt z v 0 := deriv_line x v
  have he : z 0 = x := by simp [z]
  have ht : Tendsto z (𝓝 0) (𝓝 x) := he ▸ hz.continuousAt
  apply (deriv_const_bil (deriv_comp p.diff hz he) L v).unique
  refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
  refine ht.eventually (show ∀ᶠ w in 𝓝 x, bil (G w) L v = 0 from ?_)
  filter_upwards [p.conf, E.chart.open_target.mem_nhds p.target,
      (continuous_apply _).continuousAt.eventually_ne p.pos.ne'] with w hw hwt hw1
  have hh := hw L v
  rw [(E.rules w hwt).pair_L, hv, mul_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hw1)

lemma outgoing_deriv (v : V 4) (hv : v 0 = 0) (hv' : bil (G x) v v = 1) :
    (x 1)^2 * bil (fderiv ℝ G x L) v v =
      2 * x 1 + bil (fderiv ℝ E.H x L) (E.screen x v) (E.screen x v) := by
  let z (s : ℝ) := x + s • L
  have hz : HasDerivAt z L 0 := deriv_line x L
  have he : z 0 = x := by simp [z]
  have ht : Tendsto z (𝓝 0) (𝓝 x) := he ▸ hz.continuousAt
  have hy := hasDerivAt_pi.mp hz 1
  let w := E.screen x v
  -- Differentiate y² G(v,v) = H(w,w) holding v,w constant;
  -- v·du=0 makes w independent of chart position.
  have eqn : (fun t => z t 1 * z t 1 * bil (G (z t)) v v) =ᶠ[𝓝 0]
      fun t => bil (E.H (z t)) w w := by
    filter_upwards [ht.eventually p.conf,
        ht.eventually_mem (E.chart.open_target.mem_nhds p.target)] with t h ht
    have hw : E.screen (z t) v = w := by simp [w, screen, hv]
    rw [← sq, h, bil_screen ht, hw, hv, mul_zero, zero_mul, zero_add]
  have h₁ := (hy.mul hy).mul (deriv_const_bil (deriv_comp p.diff hz he) v v)
  have h₂ := deriv_const_bil (deriv_comp p.bound.diff hz he) w w
  have hd := h₁.unique (h₂.congr_of_eventuallyEq eqn)
  simp only [Pi.mul_apply, he, L_y, hv'] at hd
  rarith [hd]

/-- Strictly positive outgoing expansion, uniformly on screens. -/
public lemma expansion [CurvatureAPI]
    (hsmall : 16 * C^2 * √(x 1) ≤ 1)
    (v : V 4) (hv : v 0 = 0) (hv' : bil (G x) v v = 1) :
    x 1 * bil (G x) L (Coord.christApply G x v v) ≤ -(1 / 2) := by
  let w := E.screen x v
  have hw : ‖w‖^2 ≤ C * (x 1)^2 := by
    have hb := p.eq v v
    rw [hv', mul_one, bil_screen p.target, hv, mul_zero, zero_mul, zero_add] at hb
    rw [hb]
    exact p.elliptic w (screen_u p.target v) (screen_y p.target v)
  have hd := p.bound.d L
  rw [abs_of_pos p.pos, norm_L, mul_one] at hd
  have herr : - x 1 ≤ bil (fderiv ℝ E.H x L) w w := by
    -- √y · error ≥ −16 C² y² ≥ −y √y.
    have hr := Real.sqrt_pos.mpr p.pos
    apply le_of_mul_le_mul_left _ hr
    rarith [hr * bil_lower (fderiv ℝ E.H x L) w w,
      hd * sq_nonneg ‖w‖, p.cpos * hw,
      hsmall * p.pos * hr, Real.sq_sqrt p.pos.le * (C^2 * x 1)]
  rw [p.metric.bil_christApply, p.mixed_zero v hv]
  apply le_of_mul_le_mul_left _ p.pos
  rarith [p.outgoing_deriv v hv hv', herr]

/-! ## Energy -/

end Interior

/-- (Lie derivative of G along X)(v,v), written in coordinates. -/
@[expose] public def deform (G : V 4 → Mat 4 4) (X : V 4 → V 4) (x v : V 4) : ℝ :=
  bil (fderiv ℝ G x (X x)) v v + 2 * bil (G x) (fderiv ℝ X x v) v

public lemma deriv_energy [CurvatureAPI]
    {G : V 4 → Mat 4 4} {X : V 4 → V 4} {z v : ℝ → V 4} {t : ℝ}
    (hG : Coord.IsMetricAt 1 G (z t)) (hX : DifferentiableAt ℝ X (z t))
    (hz : HasDerivAt z (v t) t)
    (hv : HasDerivAt v (-Coord.christApply G (z t) (v t) (v t)) t) :
    HasDerivAt (fun t => -bil (G (z t)) (X (z t)) (v t))
      (-deform G X (z t) (v t) / 2) t := by
  have hd := hG.contDiffAt.differentiableAt one_ne_zero
  have he := deriv_bil (deriv_comp hd hz rfl) (deriv_comp hX hz rfl) hv
  rw [bil_neg_right, hG.bil_christApply] at he
  apply he.neg.congr_deriv
  unfold deform
  rarith

public lemma deriv_quad {A : ℝ → Mat 4 4} {A' : Mat 4 4} {t : ℝ} {v : ℝ → V 4} {v' : V 4}
    (hA : HasDerivAt A A' t) (hs : (A t).IsSymm) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun t => bil (A t) (v t) (v t))
      (bil A' (v t) (v t) + 2 * bil (A t) v' (v t)) t := by
  have h := deriv_bil hA hv hv
  rw [bil_comm hs] at h
  apply h.congr_deriv
  rarith

namespace Interior

variable {E : Edge h} {G : V 4 → Mat 4 4} {x : V 4} {C : ℝ}
variable (p : Interior E G x C)
include p

lemma dX_y (v : V 4) : fderiv ℝ E.X x v 1 = 0 := by
  let z (s : ℝ) := x + s • v
  have hz : HasDerivAt z v 0 := deriv_line x v
  have he : z 0 = x := by simp [z]
  have ht : Tendsto z (𝓝 0) (𝓝 x) := he ▸ hz.continuousAt
  apply (hasDerivAt_pi.mp (deriv_comp p.bound.diff_X hz he) 1).unique
  refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually_mem (E.chart.open_target.mem_nhds p.target)] with t ht
  exact (E.rules _ ht).X_y

/-- Crucial cancellation: removing any multiple of X before estimating
the strain changes it only by a term divisible by v·dy. -/
lemma deform_eq (v : V 4) (a : ℝ) :
    (x 1)^2 * deform G E.X x v =
      2 * a * v 1 * fderiv ℝ E.H x (E.X x) 1 0 +
      deform E.H E.X x (v - a • E.X x) := by
  -- Differentiate along X, letting vector fields move
  -- to first order by pushforward. Then subtraction of aX is also
  -- compatible with this motion.
  let z (s : ℝ) := x + s • E.X x
  let A := fderiv ℝ E.X x
  let u (s : ℝ) := v + s • A v
  let w (s : ℝ) := u s - a • E.X (z s)
  have hz : HasDerivAt z (E.X x) 0 := deriv_line _ _
  have hz0 : z 0 = x := by simp [z]
  have ht : Tendsto z (𝓝 0) (𝓝 x) := hz0 ▸ hz.continuousAt
  have hu : HasDerivAt u (A v) 0 := deriv_line _ _
  have hu0 : u 0 = v := by simp [u]
  have hw : HasDerivAt w (A (v - a • E.X x)) 0 := by
    rw [map_sub, map_smul]
    exact hu.sub ((deriv_comp p.bound.diff_X hz hz0).const_smul a)
  have hw0 : w 0 = v - a • E.X x := by simp only [w, hu0, hz0]
  have eqn : (fun s => (x 1)^2 * bil (G (z s)) (u s) (u s)) =ᶠ[𝓝 0]
      fun s => 2 * a * v 1 * E.f (z s) + bil (E.H (z s)) (w s) (w s) := by
    filter_upwards [ht.eventually p.conf,
        ht.eventually_mem (E.chart.open_target.mem_nhds p.target)] with s h hs
    have hy : z s 1 = x 1 := by simp [z, (E.rules x p.target).X_y]
    have hv : u s 1 = v 1 := by simp [u, A, p.dX_y v]
    have r := E.rules _ hs
    have sym := (good hs).isSymm
    dsimp only [w]
    rw [← hy, h, bil_sub_self sym, bil_smul_smul, bil_smul_right,
      bil_comm sym _ (E.X (z s)), r.pair_X, r.pair_X, r.X_y, hv]
    rarith
  have d₁ := deriv_quad (deriv_comp p.diff hz hz0)
    (by simpa only [hz0] using p.metric.isSymm) hu
  have dH := deriv_comp p.bound.diff hz hz0
  have d₂ := deriv_quad dH (by simpa only [hz0] using (good p.target).isSymm) hw
  rw [hu0, hz0] at d₁
  rw [hw0, hz0] at d₂
  exact (d₁.const_mul _).unique
    ((((deriv_entry dH 1 0).const_mul _).add d₂).congr_of_eventuallyEq eqn)

lemma dH_bound : ‖fderiv ℝ E.H x (E.X x)‖ ≤ C^2 := by
  have hd := p.bound.tang _ (E.rules _ p.target).X_y
  rarith [hd, p.cpos * p.X]

-- Coarse bound after removing the singular conformal weight.

lemma coarse (w : V 4) :
    -deform E.H E.X x w ≤ 48 * C^2 * ‖w‖^2 := by
  let D := fderiv ℝ E.H x (E.X x)
  let A := fderiv ℝ E.X x
  have ha : ‖A w‖ ≤ C * ‖w‖ :=
    (A.le_opNorm w).trans (mul_le_mul_of_nonneg_right p.bound.dX (norm_nonneg w))
  unfold deform
  rarith [bil_lower D w w, p.dH_bound * sq_nonneg ‖w‖,
    bil_lower (E.H x) (A w) w,
    p.H * norm_nonneg (A w) * norm_nonneg w,
    ha * p.cpos * norm_nonneg w]

-- v mod X is small when −v·dy is small, by the cone inequality.

lemma w_bound (v : V 4) (hv : E.k.causal x v) :
    ‖v - v 0 • E.X x‖^2 ≤ 2 * C * (-v 1) * (v 0 - v 1) := by
  obtain ⟨_, hy, hs⟩ := p.causal hv
  have hw := norm_sub_le (E.screen x v) (v 1 • L)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos hy, norm_L, mul_one] at hw
  rw [show v - v 0 • E.X x = E.screen x v - v 1 • L from
    (add_sub_cancel_right _ _).symm]
  apply (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans
  rarith [sq_nonneg (‖E.screen x v‖ + v 1), hs, p.one * sq_nonneg (v 1)]

-- Combine after the cancellation.

lemma fine (v : V 4) (hv : E.k.causal x v) :
    -((x 1)^2 * deform G E.X x v) ≤ 98 * C^3 * (-v 1) * (v 0 - v 1) := by
  obtain ⟨hu, hy, _⟩ := p.causal hv
  let D := fderiv ℝ E.H x (E.X x)
  have hd : D 1 0 ≤ C^2 := le_trans (le_abs_self _)
    (D.norm_entry_le_entrywise_sup_norm.trans p.dH_bound)
  have hc₂ := sq_nonneg C
  rw [p.deform_eq v (v 0)]
  rarith [p.coarse (v - v 0 • E.X x), hc₂ * p.w_bound v hv,
    hd * hu * hy, p.one * hc₂ * hu * hy, p.cpos * hc₂ * hy * hy]

lemma flux (v : V 4) (hv : E.k.causal x v) :
    let e := -bil (G x) (E.X x) v
    (-v 1) ≤ (x 1)^2 * (C * e) ∧
      -bil (G x) v v ≤ 2 * e * (v 0 - v 1) := by
  have h₁ := p.eq (E.X x) v
  rw [(E.rules x p.target).pair_X] at h₁
  have h₂ := p.eq v v
  rw [p.bil_screen] at h₂
  have hy := (p.causal hv).2.1
  have hw : 0 ≤ bil (E.H x) (E.screen x v) (E.screen x v) := by
    apply le_of_mul_le_mul_left _ p.cpos
    rw [mul_zero]
    exact (sq_nonneg _).trans (p.elliptic _ (screen_u p.target v) (screen_y p.target v))
  dsimp only
  constructor
  · have hc : 1 ≤ E.f x * C := (inv_le_iff_one_le_mul₀' p.f_pos).mp p.inv_f
    rarith [h₁ * C, hc * hy]
  · apply le_of_mul_le_mul_left _ (pow_pos p.pos 2)
    rarith [h₂, h₁ * (v 0 - v 1), hw, p.f_pos * sq_nonneg (v 1)]

lemma energy_ineq (v : V 4) (hv : E.k.causal x v) :
    -deform G E.X x v / 2 ≤
      (49 * C^4) * (-bil (G x) (E.X x) v) * (v 0 - v 1) := by
  obtain ⟨hu, hy, _⟩ := p.causal hv
  have ht := sub_nonneg.mpr (hy.trans hu)
  apply le_of_mul_le_mul_left _ (pow_pos p.pos 2)
  rarith [p.fine v hv, (p.flux v hv).1 * pow_pos p.cpos 3 * ht]

omit p in
/-- Differentiated quantities used along the final segment of a geodesic:
chart time u−y, radius 1/y, and energy. -/
public lemma rates [CurvatureAPI] {z v : ℝ → V 4} {t m : ℝ}
    (p : Interior E G (z t) C)
    (hz : HasDerivAt z (v t) t)
    (hv : HasDerivAt v (-Coord.christApply G (z t) (v t) (v t)) t)
    (hc : E.k.causal (z t) (v t))
    (hm : m = -bil (G (z t)) (v t) (v t)) :
    let e := fun t => -bil (G (z t)) (E.X (z t)) (v t)
    ∃ a b d, HasDerivAt (fun t => z t 0 - z t 1) a t ∧
      HasDerivAt (fun t => (z t 1)⁻¹) b t ∧ HasDerivAt e d t ∧
      0 ≤ a ∧ b ≤ C * e t ∧ d ≤ (49 * C^4) * e t * a ∧ m ≤ 2 * e t * a := by
  subst m
  have h := hasDerivAt_pi.mp hz
  obtain ⟨hu, hy, _⟩ := p.causal hc
  exact ⟨_, _, _, (h 0).sub (h 1), (h 1).inv p.pos.ne',
    deriv_energy p.metric p.bound.diff_X hz hv,
    sub_nonneg.mpr (hy.trans hu),
    (div_le_iff₀' (pow_pos p.pos 2)).mpr (p.flux _ hc).1,
    p.energy_ineq _ hc, (p.flux _ hc).2⟩

end Interior

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Edge.Internal
