module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Diagonal


open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Principal

open Analysis.AsymptoticField Set
open scoped Matrix Matrix.Norms.Elementwise FastCol Fast

set_option autoImplicit false

variable [Scale] {X ι : Type} [Fintype ι] [DecidableEq ι]

/-!
## Gauge transformation at the leaf

Push symbols through the shear, then through a scalar phase. Both
steps must include the phase or shear derivative times the primitive,
as we're writing a label equation. We show that this transformation

* preserves the divergence constraint,
* transforms the operator into a useful form (parent plus perturbation),
* doesn't cost much in tube bounds.
-/

open Packet Realm

variable {R : Realm X ι} {p : Packet R} {s : Stack R}

local notation "N" => s.N p.b
local notation "J" => s.J p.b

namespace Gauge
open Stack

variable (g : Gauge p s) (h : p.Layer s p.b)
local notation "D" => p.D p.b

/-- Change of variables, including the derivative term in both pushes. -/
def rotate (x : Vec R.A) :=
  let y := s.push p.b x
  g.U • (y + g.α • vec R.P y)

/-- The corresponding map on covectors (e.g. the forcing). -/
def dual (r : Vec R.A) := g.U • ((s.unshear p.b)ᵀ *ᵥ r)

/-- Square operator in the new variables. -/
def turned : VOp R :=
  (N).gram + (((N).B - Jᵀ * (N).G - g.α • (N).G).mulVecLin.restrictScalars 𝓒).comp (vec R.P)

theorem error (z) : (g.turned - (N).gram) z =
    (N).B *ᵥ vec R.P z - Jᵀ *ᵥ (N).G *ᵥ vec R.P z - g.α • ((N).G *ᵥ vec R.P z) := by
  rw [turned, add_sub_cancel_left]
  change ((N).B - Jᵀ * (N).G - g.α • (N).G) *ᵥ _ = _
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

theorem turned_eq (z) :
    g.turned z = (N).G *ᵥ z +
      ((N).B *ᵥ vec R.P z - Jᵀ *ᵥ (N).G *ᵥ vec R.P z - g.α • ((N).G *ᵥ vec R.P z)) := by
  rw [← g.error, LinearMap.sub_apply, Frame.gram_apply, add_sub_cancel]

theorem VU : g.V * g.U = 1 := (mul_comm ..).trans g.UV

theorem wave (a) :
    R.P (g.U * (a + g.α * R.P a)) = g.U * R.P a := by
  rw [mul_add, ← mul_assoc, mul_comm g.U g.α, g.movesU.product]

theorem wave_zero (a) :
    g.U * (a + g.α * R.P a) = 0 ↔ a = 0 := by
  refine ⟨fun z => ?_, by rintro rfl; simp⟩
  have e : g.U * R.P a = 0 := by rw [← g.wave, z, map_zero]
  rw [mul_add, mul_left_comm, e, mul_zero, add_zero] at z
  simpa only [← mul_assoc, g.VU, one_mul, mul_zero] using congrArg (g.V * ·) z

theorem prim_rotate (x) :
    vec R.P (g.rotate x) = g.U • vec R.P (s.push p.b x) :=
  funext fun _ => g.wave _

theorem undo (x) :
    s.push p.b x = g.V • (g.rotate x - g.α • vec R.P (g.rotate x)) := by
  rw [g.prim_rotate, rotate, smul_comm g.α g.U, ← smul_sub, add_sub_cancel_right,
    smul_smul, g.VU, one_smul]

/-! ### Exact algebra -/

theorem tilt_term {A : Mat R.A} {a}
    (ha : Aᵀ *ᵥ grad (p.D₀ p.b) a = 0) :
    Aᵀ *ᵥ grad D a = cI • (a • (Aᵀ *ᵥ p.ξ p.b)) := by
  rw [grad_split, Matrix.mulVec_add, ha, add_zero, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Gradient rule. Uses that the shear variation is tangent to the
unshifted aperture. -/
theorem gradient {a} (ha : R.free (p.b + 1) a) :
    grad D (g.U * a) = g.dual (grad D a) := by
  rw [dual, unshear, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec,
    Matrix.one_mulVec, tilt_term (g.tangentH a ha)]
  funext i
  simp only [grad_apply, D_mul, g.gradU, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, neg_smul,
    neg_mul, smul_mul_assoc, mul_sub, mul_smul_comm, mul_assoc]
  rw [mul_comm _ a, sub_eq_neg_add]

include h

theorem unshear_J : s.unshear p.b * J = J := by
  simp [unshear, sub_mul, h.vanish]

theorem dual_cancel (a) :
    (s.shear p.b)ᵀ *ᵥ g.dual a = g.U • a := by
  rw [dual, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    h.unshear_shear, Matrix.transpose_one, Matrix.one_mulVec]

theorem dual_injective : Function.Injective g.dual := by
  apply Function.LeftInverse.injective (g := fun r => g.V • ((s.shear p.b)ᵀ *ᵥ r))
  intro a
  dsimp only
  rw [g.dual_cancel h, smul_smul, g.VU, one_smul]

/-- Operator in the new variables. -/
theorem conjugate (x) : g.turned (g.rotate x) = g.dual ((s.N (p.b + 1)).act x) := by
  have e : J * s.unshear p.b = J := by simp [unshear, mul_sub, h.vanish]
  rw [dual, h.act, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    h.shear_unshear, Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, e, Frame.act_apply, g.turned_eq, g.prim_rotate, rotate]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, smul_comm g.α g.U, ← smul_sub, ← smul_add]
  congr 1
  abel

theorem div_shear {x} (hx : R.freeV (p.b + 1) x) :
    div D (s.shear p.b *ᵥ g.U • x) = g.U * div D x := by
  let y := g.U • x
  calc
    _ = ∑ i, ((s.shear p.b)ᵀ *ᵥ grad D (y i)) i := by
      rw [shear, Matrix.add_mulVec, Matrix.one_mulVec, map_add, h.rippleH.div_mul]
      simp only [div_apply, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mulVec,
        Matrix.one_mulVec, Pi.add_apply, grad_apply, Finset.sum_add_distrib, y]
    _ = _ := by
      simp only [y, Pi.smul_apply, smul_eq_mul, g.gradient (hx _), g.dual_cancel h,
        grad_apply, div_apply, Finset.mul_sum]

theorem div_J {y} (hy : R.freeV (p.b + 1) y) :
    div D (J *ᵥ g.U • y) = -g.U * ∑ i, p.D₀ p.b i g.α * y i := by
  rw [h.rippleJ.div_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, g.gradient (hy i), dual, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, ← Matrix.transpose_mul, unshear_J h,
    tilt_term (g.tangentJ _ (hy i)), g.gradα]
  simp only [Pi.smul_apply, smul_eq_mul, neg_smul, neg_mul, mul_neg, neg_neg, smul_mul_assoc]
  rw [mul_comm (y i)]

theorem free_dual {r} (hr : R.freeV (p.b + 1) r) : R.freeV (p.b + 1) (g.dual r) :=
  g.freeU.smulVec (h.free_unshear.transpose.mulVec hr)

/-- Divergence rule. The `J` term cancels the gradient of the phase rate. -/
theorem divergence {x} (hx : R.freeV (p.b + 1) x) :
    div D (g.rotate x) = g.U * (div D x + g.α * R.P (div D x)) := by
  let y := vec R.P x
  have eq : g.rotate x =
      s.shear p.b *ᵥ g.U • (x + g.α • y) + J *ᵥ g.U • y := by
    rw [rotate, h.prim_push, push_eq, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, ← smul_add, add_right_comm]
  have prod : div D (g.α • y) = ∑ i, p.D₀ p.b i g.α * y i + g.α * div D y := by
    simp only [div_apply, Pi.smul_apply, smul_eq_mul, D_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
  rw [eq, map_add, g.div_shear h (hx.add (g.freeα.smulVec hx.prim)), g.div_J h hx.prim,
    map_add, prod, map_divergence _ h.here.P_D]
  simp only [mul_add, neg_mul]
  abel

theorem free_rotate {x} (hx : R.freeV (p.b + 1) x) : R.freeV (p.b + 1) (g.rotate x) := by
  have hy := h.free_push hx
  exact g.freeU.smulVec (hy.add (g.freeα.smulVec hy.prim))

theorem rotate_Z {x} (hx : R.freeV (p.b + 1) x) : p.Z p.b (g.rotate x) ↔ p.Z p.b x := by
  have e := g.wave_zero (div D x)
  rw [← g.divergence h hx] at e
  exact ⟨fun hz => ⟨proj_leafV hx, e.mp hz.sol⟩,
    fun hz => ⟨proj_leafV (g.free_rotate h hx), e.mpr hz.sol⟩⟩

theorem rotate_surj {z} (hz : R.freeV (p.b + 1) z) :
    ∃ x, R.freeV (p.b + 1) x ∧ g.rotate x = z := by
  let y := g.V • (z - g.α • vec R.P z)
  have hy : R.freeV (p.b + 1) y := g.freeV.smulVec (hz.sub (g.freeα.smulVec hz.prim))
  have prim : vec R.P y = g.V • vec R.P z := by
    funext i
    simp only [y, vec_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, mul_comm g.V g.α, sub_eq_add_neg,
      ← neg_mul, ← neg_mul, g.movesV.product]
  refine ⟨_, h.free_lift hy, ?_⟩
  rw [rotate, h.push_lift, prim, smul_comm g.α g.V]
  unfold y
  rw [← smul_add, sub_add_cancel, smul_smul, g.UV, one_smul]

theorem through (z) (hz : R.freeV (p.b + 1) z) : R.freeV (p.b + 1) (g.turned z) := by
  obtain ⟨x, hx, rfl⟩ := g.rotate_surj h hz
  rw [g.conjugate h]
  exact g.free_dual h (h.child.free_act hx)

theorem closed_dual {r} (hr : R.freeV (p.b + 1) r) : ClosedFor D (g.dual r) ↔ ClosedFor D r := by
  constructor
  · intro hc
    obtain ⟨a, ha, eq⟩ := h.here.leaf_potential (g.free_dual h hr) hc
    have e : grad D (g.V * a) = r :=
      g.dual_injective h (by rw [← g.gradient (g.freeV.mul ha), ← mul_assoc, g.UV, one_mul, eq])
    exact e ▸ h.here.grad_closed _
  · intro hc
    obtain ⟨a, ha, rfl⟩ := h.here.leaf_potential hr hc
    rw [← g.gradient ha]
    exact h.here.grad_closed _

/-- Transformation of the equation modulo gradients. -/
theorem equation {x} (hx : R.freeV (p.b + 1) x) {r} (hr : R.freeV (p.b + 1) r) :
    ClosedFor D (g.dual r - g.turned (g.rotate x)) ↔
      ClosedFor D (r - (s.N (p.b + 1)).act x) := by
  rw [g.conjugate h, ← g.closed_dual h (hr.sub (h.child.free_act hx))]
  simp only [dual, Matrix.mulVec_sub, smul_sub]

theorem solver (hs : p.SlotSolver p.b g.turned) : p.SlotSolver p.b (s.N (p.b + 1)).act := by
  intro r hr
  obtain ⟨z, hz, hc⟩ := hs _ (g.free_dual h hr)
  obtain ⟨x, hx, rfl⟩ := g.rotate_surj h hz.free
  exact ⟨x, (g.rotate_Z h hx).mp hz, (g.equation h hx hr).mp hc⟩

/-! ### Cost and stability -/

section
variable {y : X} {θ : Θ ι} {M : ℝ}

theorem dual_le {r} (hr : ‖R.ve y θ r‖ ≤ M) :
    ‖R.ve y θ (g.dual r)‖ ≤ p.C ^ 4 * M := by
  rw [dual, ve_smul, ve_mulVec, me_transpose]
  trop [h.price, (eval_norm_le g.U y θ).trans g.boundU, h.at_unshear y θ, hr]

theorem upper {x}
    (hx : ‖R.ve y θ x‖ ≤ M) (hp : ‖R.ve y θ (vec R.P x)‖ ≤ M) :
    ‖R.ve y θ (g.rotate x)‖ ≤ p.C ^ 19 * M := by
  rw [rotate, h.prim_push, push, ve_smul, map_add, map_add, ve_smul, ve_mulVec,
    shear, map_add, map_one]
  trop [h.price, hx, hp, h.at_corr hx hp, h.sizeH y θ,
    (eval_norm_le g.U y θ).trans g.boundU, (eval_norm_le g.α y θ).trans g.boundα]

theorem lower {x}
    (hz : ‖R.ve y θ (g.rotate x)‖ ≤ M) (hp : ‖R.ve y θ (vec R.P (g.rotate x))‖ ≤ M) :
    ‖R.ve y θ x‖ ≤ p.C ^ 19 * M := by
  have hb := h.price
  have v := (eval_norm_le g.V y θ).trans g.boundV
  have u : ‖R.ve y θ (s.push p.b x)‖ ≤ p.C ^ 11 * M := by
    rw [g.undo, ve_smul, map_sub, ve_smul]
    trop [hb, v, hz, hp, (eval_norm_le g.α y θ).trans g.boundα]
  have w : ‖R.ve y θ (vec R.P (s.push p.b x))‖ ≤ p.C ^ 11 * M := by
    rw [← one_smul R.A (vec R.P _), ← g.VU, ← smul_smul, ← g.prim_rotate, ve_smul]
    trop [hb, v, hp]
  rw [← h.lift_push x, lift, map_sub]
  trop [hb, u, h.at_corr u w, hz]

end

/-- Stability from early kernel estimate plus late gain in the
transformed equation. Thus pay conversion costs outside the absorption. -/
theorem stable {T} (hT : T ∈ R.tubes) {f : Fiber p p.b T} {late δ}
    (he : f.Early (s.N (p.b + 1)) late)
    (gain : f.Gain late δ N g.turned)
    (w : T.Weight) :
    f.Stable w (s.N (p.b + 1)) := by
  intro x r fr hx eq M small
  have hp := h.price
  have hm := small.nonneg
  let B := p.C ^ 2300 * M
  have b₀ : 0 ≤ B := by unfold B; trop [hp, hm]
  have entering t (ht : t ∈ T.I) (out : t ∉ late) :
      f.Bound t (g.rotate x) (B * w.w t) := by
    intro θ hθ
    have past u (hu : u ∈ Icc T.o t) : ‖f.ve u θ x‖ ≤ p.C ^ 2200 * M * w.w t :=
      (he.estimate h.here hT h.child hx eq small (Tube.mem ht hu) (he.1 t ht out u hu) θ hθ).trans
        (mul_le_mul_of_nonneg_left (w.less ht hu) (by trop [hp, hm]))
    refine (g.upper h (past t (Tube.now ht)) (R.prim_le hT ht past)).trans ?_
    unfold B
    trop [hp, hm, w.pos t ht]
  have bound t (ht : t ∈ T.I) : ‖f.ve t f.center (g.rotate x)‖ ≤ p.C ^ 2200 * B * w.w t := by
    by_cases hl : t ∈ late
    · refine gain.estimate hp ((g.rotate_Z h hx.free).mpr hx) ((g.equation h hx.free fr).mpr eq)
        w b₀ ?_ (fun _ hu _ hv => entering _ (Tube.mem hu.1 hv)) t ⟨ht, hl⟩
      intro u hu θ _
      refine (g.dual_le h (small u hu.1 θ)).trans ?_
      unfold B
      trop [hp, hm, w.pos u hu.1]
    · trop [hp, b₀, w.pos t ht, entering t ht hl _ f.mem]
  intro t ht
  refine (g.lower h (bound t ht) (R.prim_le hT ht fun u hu =>
    (bound u (Tube.mem ht hu)).trans (mul_le_mul_of_nonneg_left (w.less ht hu)
      (by trop [hp, b₀])))).trans ?_
  unfold B
  trop [hp, hm, w.pos t ht]

end Gauge

/-!
## The tilt estimate

At a moderate leaf the longitudinal derivative L (slot-angle derivative
plus carrier offset) separates out at most one cheap frequency per
longitude. We don't count such frequencies. We estimate the shear error
directly:

* its L derivative is cheap modulo gradients;
* the error itself is cheap (modulo gradients) on input with L cheap,
  using a longitude primitive of the shear.
-/

variable {T : Tube X}

namespace Realm

variable (R)

/-- Modulated derivative. -/
def beat (i : ι) (η : 𝓒) : R.Op := R.d i + (cI * η) • LinearMap.id

variable (i : ι) (η : 𝓒)
local notation "L" => R.beat i η

theorem beat_apply (a) : L a = R.d i a + (cI * η) • a := rfl

theorem beat_mul (a b) : L (a * b) = R.d i a * b + a * L b := by
  rw [beat_apply, beat_apply, R.d_mul, mul_add, mul_smul_comm, add_assoc]

theorem beat_smul (a : R.A) (x) :
    vec L (a • x) = R.d i a • x + a • vec L x :=
  funext fun j => R.beat_mul i η a (x j)

theorem beat_dot (x y) :
    L (x ⬝ᵥ y) = vec (R.d i) x ⬝ᵥ y + x ⬝ᵥ vec L y := by
  simp only [dotProduct, map_sum, beat_mul, Finset.sum_add_distrib, vec_apply]

/-- Covector d times a scalar symbol. -/
def alongDir (d : Vec 𝓒) : R.A →ₗ[𝓒] Vec R.A :=
  LinearMap.pi fun i => d i • LinearMap.id

theorem ve_alongDir (x θ d a) : R.ve x θ (R.alongDir d a) = R.eval x θ a • d :=
  funext fun j => (map_smul (R.eval x θ) (d j) a).trans (mul_comm ..)

theorem beat_alongDir (d a) : vec L (R.alongDir d a) = R.alongDir d (L a) :=
  funext fun j => map_smul L (d j) a

end Realm

lemma Still.sum {ι' : Type} (S : Finset ι') {i} {a : ι' → R.A} (h : ∀ j ∈ S, Still i (a j)) :
    Still i (∑ j ∈ S, a j) := by
  rw [still_iff]
  exact Finset.sum_induction a (fun x => Sends mean i x 0)
    (fun _ _ h g => by simpa using h.add g) Sends.zero (fun j hj => still_iff.mp (h j hj))

namespace Fiber

variable {q : ℕ} {f : Fiber p q T} {t : 𝓡}

theorem beat_congr {i} (hi : R.lev i = q) (η : 𝓒) {x y}
    (eq : ∀ θ ∈ f.circle, f.ve t θ x = f.ve t θ y)
    {θ} (hθ : θ ∈ f.circle) :
    f.ve t θ (vec (R.beat i η) x) = f.ve t θ (vec (R.beat i η) y) := by
  funext j
  have e r hr : f.ev t r (x j) = f.ev t r (y j) := congrFun (eq r hr) j
  simp only [ve_apply, vec_apply, beat_apply, map_add, d_congr e hi hθ, map_smul, e θ hθ]

theorem Line.gradient {i k} (line : f.Line i k) (η : 𝓒)
    (h : p.Here q) (hT : T ∈ R.tubes) (ht : t ∈ T.I)
    {a} (ha : R.free (q + 1) a) {θ} (hθ : θ ∈ f.circle) :
    f.ve t θ (R.alongDir k (R.beat i η a)) =
      f.ve t θ (grad (p.D q) a - R.alongDir (cI • (f.xi - η • k)) a) := by
  rw [ve_alongDir, map_sub, ve_alongDir, line.ve_grad h hT ha ht hθ, beat_apply,
    map_add, map_smul, smul_eq_mul]
  module

/-! ### Rank-one estimates -/

/-- Physical bound on the rank-one multiplier d ⊗ b, taking a
physical vector to a label covector. -/
def RankOne (f : Fiber p q T) (n : Frame R) (t : 𝓡) (d : Vec 𝓒) (b : Vec R.A) (K : ℝ) :=
  ∀ θ ∈ f.circle, ‖f.me t θ n.C *ᵥ d‖ * ‖f.ve t θ b‖ ≤ K

section
variable {n : Frame R} {d : Vec 𝓒} {b : Vec R.A} {K : ℝ}

theorem RankOne.nonneg (r : f.RankOne n t d b K) : 0 ≤ K :=
  (by positivity : 0 ≤ ‖f.me t f.center n.C *ᵥ d‖ * ‖f.ve t f.center b‖).trans (r _ f.mem)

theorem RankOne.price (r : f.RankOne n t d b K)
    (h : p.Here q) (hn : p.Framed q n) (w) :
    f.Price n t (R.alongDir d (b ⬝ᵥ w)) (K * f.size t w) := by
  apply Price.of_size hn
  refine f.size_le h r.nonneg (fun θ hθ => ?_)
  rw [ve_mulVec, ve_alongDir, eval_dotProduct, Matrix.mulVec_smul]
  trop [r θ hθ, r.nonneg]

/-- Grazing: charge a longitudinal derivative at just the tilt error. -/
theorem Line.grazing {i k} (line : f.Line i k) {η : 𝓒}
    (h : p.Here q) (hn : p.Framed q n) (hT : T ∈ R.tubes) (ht : t ∈ T.I)
    (tilt : f.RankOne n t (cI • (f.xi - η • k)) b K)
    (hb : R.freeV (q + 1) b) {w} (hw : R.freeV (q + 1) w) :
    f.Price n t (R.alongDir k (R.beat i η (b ⬝ᵥ w))) (K * f.size t w) := by
  have pr := tilt.price h hn w
  have pg := closed_global (f := f) (t := t) (h.grad_closed (b ⬝ᵥ w))
  exact ((pg.free h pr.nonneg).sub pr).congr h (fun _ => line.gradient η h hT ht (hb.dot hw))

end

theorem primitive {i b} (bal : ∀ j, Still i (b j)) (hi : R.lev i = q)
    (hb : R.freeV (q + 1) b) {n} (hn : p.Framed q n) :
    ∃ a, R.freeV (q + 1) a ∧
      vec (R.d i) a = b ∧
      ∀ d K, f.RankOne n t d b K → f.RankOne n t d a K := by
  subst q
  choose a saw using fun j => (bal j).saw (hb j)
  refine ⟨a, fun j => (saw j).free, funext fun j => (saw j).slope, ?_⟩
  intro d K rank θ hθ
  have hk := rank.nonneg
  rw [f.matrix hn.freeC hθ]
  rcases (norm_nonneg (f.me t f.center n.C *ᵥ d)).eq_or_lt with e | pos
  · rwa [← e, zero_mul]
  rw [← le_div_iff₀' pos, pi_norm_le_iff_of_nonneg (div_nonneg hk pos.le)]
  intro j
  apply (saw j).bound
  intro r
  have hm := f.shift hθ (i := i) rfl r
  have h := rank _ hm
  rw [f.matrix hn.freeC hm] at h
  exact (norm_le_pi_norm (f.ve t (θ + r • axis i) b) j).trans
    ((le_div_iff₀' pos).mpr h)

end Fiber

namespace Fiber.Tilt

variable {f : Fiber p p.b T} {g : Gauge p s} {γ : ℝ} {i : ι} {k : Vec 𝓒}
  {η : 𝓒} {t : 𝓡}
  (tilt : f.Tilt g γ i k η t) (h : p.Layer s p.b)

local notation "L" => R.beat i η

include tilt h

/-- Factor out the covector k using one column of J, in physical units. -/
theorem column (hi : R.lev i = p.b) :
    ∃ b, R.freeV (p.b + 1) b ∧ (∀ j, Still i (b j)) ∧
      f.RankOne N t k b γ ∧
      f.RankOne N t (cI • (f.xi - η • k)) b (γ ^ 100)⁻¹ ∧
      ∀ x, ∀ θ ∈ f.circle, f.ve t θ (Jᵀ *ᵥ (N).G *ᵥ x) =
        f.ve t θ (R.alongDir k (b ⬝ᵥ (N).F *ᵥ x)) := by
  have free : R.freeV (p.b + 1) (Jᵀ 2) := fun j => h.rippleJ.free j 2
  refine ⟨_, h.parent.succ.freeF.mulVec free, fun j => ?_,
    fun θ hθ => ?_, fun θ hθ => ?_, fun x θ hθ => ?_⟩
  · rw [Matrix.mulVec, dotProduct]
    exact Still.sum Finset.univ (fun k _ => (tilt.mean k).times ((h.parent.freeF j k).mono hi.ge))
  · rw [ve_mulVec, mul_comm]
    exact (tilt.shear θ hθ).2.1
  · rw [ve_mulVec, Matrix.mulVec_smul, norm_smul, norm_cI, one_mul, mul_comm]
    exact (tilt.shear θ hθ).2.2
  · simp only [ve_mulVec, me_transpose, ve_alongDir, eval_dotProduct]
    conv_lhs => rw [(tilt.shear θ hθ).1]
    rw [Matrix.transpose_vecMulVec, outer_mulVec, (h.parent.point _ _).pair_gram]
    rfl

/-- Main tilt estimate. The differentiated price costs just the tiny tilt
error. For the base price an extra term remains, but involves the
differentiated input. -/
theorem shear_price (line : f.Line i k) (hT : T ∈ R.tubes) (ht : t ∈ T.I)
    {x} (hx : R.freeV (p.b + 1) x) :
    let w := (N).F *ᵥ x
    let y := Jᵀ *ᵥ (N).G *ᵥ x
    let tiny := (γ ^ 100)⁻¹ * f.size t w
    f.Price N t y (max tiny (γ * f.size t (vec L w))) ∧
    f.Price N t (vec L y) tiny := by
  intro w y tiny
  have hw : R.freeV (p.b + 1) w := h.parent.succ.freeF.mulVec hx
  obtain ⟨b, hb, bal, slope, error, eq⟩ := tilt.column h line.slot
  replace eq : ∀ θ ∈ f.circle,
    f.ve t θ y = f.ve t θ (R.alongDir k (b ⬝ᵥ w)) := eq x
  constructor
  · -- Solve for y using b = d a.
    obtain ⟨a, ha, deriv, rank⟩ := primitive bal line.slot hb h.parent
    have p₁ := line.grazing h.here h.parent hT ht (rank _ _ error) ha hw
    have p₂ := (rank _ _ slope).price h.here h.parent (vec L w)
    refine ((p₁.mono (le_max_left ..)).sub (p₂.mono (le_max_right ..))).congr h.here ?_
    intro θ hθ
    rw [beat_dot, map_add, add_sub_cancel_right, deriv, eq θ hθ]
  · -- Differentiate the local factorization.
    refine (line.grazing h.here h.parent hT ht error hb hw).congr h.here ?_
    intro θ hθ
    rw [beat_congr line.slot η eq hθ, beat_alongDir]

end Fiber.Tilt

/-!
## The gain estimate
-/

variable {q : ℕ}

section

variable {i : ι} {η : 𝓒}

theorem Realm.freeM.beat {A} (hA : R.freeM q A) (hi : R.lev i = q) (x) :
    vec (R.beat i η) (A *ᵥ x) = A *ᵥ vec (R.beat i η) x :=
  vec_mulVec _ (fun j k a => by rw [beat_mul, (hA j k).d_eq_zero hi.ge, zero_mul, zero_add]) x

theorem Realm.beat_prim (x) : vec (R.beat i η) (vec R.P x) = vec R.P (vec (R.beat i η) x) := by
  funext j
  simp only [vec_apply, beat_apply, map_add, R.P_d, map_smul]

theorem Packet.Here.beat_D (h : p.Here q) (j a) :
    R.beat i η (p.D q j a) = p.D q j (R.beat i η a) := by
  simp only [beat_apply, map_add, h.d_D, map_smul]

theorem Packet.Z.beat (h : p.Here q) {x} (hx : p.Z q x) : p.Z q (vec (R.beat i η) x) :=
  hx.map _ (fun j a => by simp only [beat_apply, map_add, map_smul, R.d_comm i]) h.beat_D

theorem Fiber.Bound.beat {f : Fiber p q T} {t x B} (hx : f.Bound t x B) (h : p.Here q)
    (hi : R.lev i = q) (hη : ‖η‖ ≤ p.C) :
    f.Bound t (vec (R.beat i η) x) (p.C * B) := by
  intro θ hθ
  have eq : vec (R.beat i η) x = vec (R.d i) x + (cI * η) • x := rfl
  rw [eq, map_add, map_smul]
  trop [hx θ hθ, hx.deriv hi θ hθ, hx.nonneg, h.rate_lt, R.one_le_rate q, hη]

theorem Fiber.Travels.primitive {f : Fiber p q T} {n late γ}
    (tr : f.Travels n late γ) (hg : 1 < γ)
    (h : p.Here q) (hn : p.Framed q n) (hT : T ∈ R.tubes) {t} (ht : t ∈ T.I ∩ late)
    {x B} (past : Past p T late t (fun u => f.size u (n.F *ᵥ x)) B) :
    f.size t (n.F *ᵥ vec R.P x) ≤ γ * B := by
  refine f.kernel h hT hn ht.1 _ _ _ (fun u hu => ?_)
  by_cases hl : u ∈ late
  · exact ⟨γ, tr t ht u ⟨Tube.mem ht.1 hu, hl⟩, by trop [hg, past.all u hu]⟩
  refine ⟨p.C ^ 3, fun θ _ => ?_, ?_⟩
  · trop [hn.sizeF (T.path t) θ, hn.sizeC (T.path u) θ]
  · trop [hg, past.nonneg, h.valid.price, past.entering u hu hl]

end

namespace Fiber

/-! ### Adapted energy and dual bounds -/

/-- Charge the physical size plus a high fee on the differentiated part. -/
def profile (f : Fiber p q T) (n : Frame R) (L : R.Op) (γ : ℝ) (x : Vec R.A) (t : 𝓡) :=
  max (f.size t (n.F *ᵥ x)) (γ ^ 20 * f.size t (n.F *ᵥ vec L x))

def TwoPrice (f : Fiber p q T) (n : Frame R) (L : R.Op) (γ : ℝ) (t : 𝓡) (x : Vec R.A) (M : ℝ) :=
  f.Price n t x M ∧ f.Price n t (vec L x) (M / γ ^ 20)

section

variable {f : Fiber p q T} {n : Frame R} {L : R.Op} {γ : ℝ} {late : Set 𝓡}
  {t : 𝓡} {x y : Vec R.A} {M : ℝ}

theorem Past.base (past : Past p T late t (f.profile n L γ x) M) :
    Past p T late t (fun u => f.size u (n.F *ᵥ x)) M :=
  ⟨past.nonneg, fun u hu => (le_max_left ..).trans (past.all u hu),
    fun u hu hl => (le_max_left ..).trans (past.entering u hu hl)⟩

theorem Past.high (past : Past p T late t (f.profile n L γ x) M) (hg : 1 < γ) :
    Past p T late t (fun u => f.size u (n.F *ᵥ vec L x)) (M / γ ^ 20) := by
  have pos : 0 < γ ^ 20 := by trop [hg]
  refine ⟨div_nonneg past.nonneg pos.le, fun u hu =>
    (le_div_iff₀' pos).mpr ((le_max_right ..).trans (past.all u hu)), fun u hu hl => ?_⟩
  rw [div_right_comm, le_div_iff₀' pos]
  exact (le_max_right ..).trans (past.entering u hu hl)

theorem TwoPrice.sub (hx : f.TwoPrice n L γ t x M) (hy : f.TwoPrice n L γ t y M) :
    f.TwoPrice n L γ t (x - y) M :=
  ⟨hx.1.sub hy.1, by rw [map_sub]; exact hx.2.sub hy.2⟩

variable {i : ι} {η : 𝓒} (h : p.Here q) (hn : p.Framed q n)
  (hg : γ ∈ Ioc 1 p.C) (hi : R.lev i = q)
include h hn hg hi

theorem TwoPrice.energy
    (hx : f.TwoPrice n (R.beat i η) γ t x M) {z} (hz : p.Z q z)
    (eq : ClosedFor (p.D q) (x - n.gram z)) :
    f.profile n (R.beat i η) γ z t ≤ M := by
  refine max_le ((hx.1.of_closed h eq).energy hn hz) ?_
  apply (le_div_iff₀' (by trop [hg.1])).mp
  have e := eq.map (R.beat i η) h.beat_D
  rw [map_sub, Frame.gram_apply, hn.freeG.beat hi] at e
  exact (hx.2.of_closed h e).energy hn (hz.beat h)

theorem Bound.profile (hx : f.Bound t x M) (hη : ‖η‖ ≤ p.C) :
    f.profile n (R.beat i η) γ x t ≤ p.C ^ 100 * M := by
  unfold Fiber.profile
  trop [hx.nonneg, hx.physical h hn, (hx.beat h hi hη).physical h hn, hg.1, hg.2]

theorem Bound.twoPrice (hx : f.Bound t x (M / p.C ^ 100)) (hη : ‖η‖ ≤ p.C) (hm : 0 ≤ M) :
    f.TwoPrice n (R.beat i η) γ t x (γ⁻¹ * M) :=
  ⟨(hx.price h hn).mono (by trop [hg.1, hg.2, hm]),
    ((hx.beat h hi hη).price h hn).mono (by trop [hg.1, hg.2, hm])⟩

end

/-! ### Costs of the perturbation terms -/

variable {f : Fiber p p.b T} {g : Gauge p s} {γ : ℝ} {late : Set 𝓡}
  (h : p.Layer s p.b) (hg : γ ∈ Ioc 1 p.C)

section

variable {i : ι} {k : Vec 𝓒} {η : 𝓒} {t : 𝓡} {M : ℝ} {x : Vec R.A}
local notation "L" => R.beat i η

include h hg

theorem cheap_scalar (hm : 0 ≤ M)
    {a} (ha : ∀ θ ∈ f.circle, ‖f.ev t θ a‖ ≤ (γ ^ 100)⁻¹)
    (hx : f.size t ((N).F *ᵥ x) ≤ γ * M) :
    f.Price N t (a • ((N).G *ᵥ x)) ((γ⁻¹ * M) / γ ^ 20) := by
  apply Price.of_size h.parent
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, h.parent.triad.co_gram]
  refine le_trans (f.size_le h.here (y := (N).F *ᵥ x)
    (by trop [hg.1] : 0 ≤ (γ ^ 100)⁻¹) ?_) (by trop [hg.1, hm, hx])
  intro θ hθ
  rw [ve_smul]
  trop [hg.1, ha θ hθ]

theorem Tilt.phase_price (tilt : f.Tilt g γ i k η t) (hi : R.lev i = p.b)
    (hm : 0 ≤ M)
    (low : f.size t ((N).F *ᵥ x) ≤ γ * M)
    (high : f.size t ((N).F *ᵥ vec L x) ≤ γ * (M / γ ^ 20)) :
    f.TwoPrice N L γ t (g.α • ((N).G *ᵥ x)) (γ⁻¹ * M) := by
  have a θ hθ := (tilt.phase θ hθ).1
  refine ⟨(cheap_scalar h hg hm a low).mono (by trop [hg.1, hm]), ?_⟩
  rw [beat_smul, h.parent.freeG.beat hi]
  exact (cheap_scalar h hg hm (fun θ hθ => (tilt.phase θ hθ).2) low).add
    (cheap_scalar h hg hm a (high.trans (by trop [hg.1, hm])))

/-- Error of the whole perturbation (`g.turned` relative to parent Gram),
given a profile bound through the past on its input; here
only testing at one time, though tilt is needed for all late times in `Moderate.gain`. -/
theorem Tilt.error (tilt : f.Tilt g γ i k η t)
    (hT : T ∈ R.tubes) (ht : t ∈ T.I ∩ late) (line : f.Line i k)
    (plan : f.Planar s) (tr : f.Travels N late γ)
    (hx : p.Z p.b x) (past : Past p T late t (f.profile N L γ x) M) :
    f.TwoPrice N L γ t ((g.turned - (N).gram) x) (γ⁻¹ * M) := by
  have low := tr.primitive hg.1 h.here h.parent hT ht past.base
  have high := tr.primitive hg.1 h.here h.parent hT ht (past.high hg.1)
  rw [← beat_prim] at high
  have hi := line.slot
  have hm := past.nonneg
  rw [g.error]
  refine TwoPrice.sub (TwoPrice.sub ?_ ?_) (tilt.phase_price h hg hi hm low high)
  · -- Parent skew term drops at both levels.
    constructor
    · exact (plan.price h hT ht.1 hx past.base.all).mono (by trop [hg.1, hg.2, hm])
    · rw [h.parent.freeB.beat hi, beat_prim]
      exact (plan.price h hT ht.1 (hx.beat h.here) (past.high hg.1).all).mono
        (by trop [hg.1, hg.2, hm])
  · -- Main shear error, by tilt.
    obtain ⟨base, deriv⟩ := tilt.shear_price h line hT ht.1 hx.free.prim
    refine ⟨base.mono ?_, deriv.mono (by trop [hg.1, hm, low])⟩
    rw [h.parent.freeF.beat hi]
    trop [hg.1, hm, low, high]

end

/-! ### Gain -/

include h hg

/-- The two-price profile is contracting. The choice of tilt offset `η`,
and thus the profile itself, is fixed for the whole fiber. -/
theorem Moderate.gain (mod : f.Moderate g late γ) (hT : T ∈ R.tubes) :
    f.Gain late γ⁻¹ N g.turned := by
  obtain ⟨i, k, η, line, hη, tilt⟩ := mod.tilted
  refine ⟨f.profile N (R.beat i η) γ, ⟨by trop [hg.1], by trop [hg.1]⟩,
    fun _ hx => hx.profile h.here h.parent hg line.slot hη, fun {t} _ x => ?_, ?_⟩
  · refine (physical_lower h.here h.parent t x).trans ?_
    unfold profile
    trop [h.price, hg.1]
  · intro t ht x z hx hz r eq M small past
    have err := (tilt t ht).error h hg hT ht line mod.planar mod.travels hx past
    have ok := small.twoPrice h.here h.parent hg line.slot hη past.nonneg
    exact (ok.sub err).energy h.here h.parent hg line.slot hz eq

public theorem Moderate.stable (mod : f.Moderate g late γ) (hT : T ∈ R.tubes)
    (he : f.Early (s.N (p.b + 1)) late) (w : T.Weight) :
    f.Stable w (s.N (p.b + 1)) :=
  g.stable h hT he (mod.gain h hg hT) w

public theorem moderate_solver [CompleteSpace R.A] (gramOK : p.SlotSolver p.b (N).gram)
    (mod : ∀ T ∈ R.tubes, ∀ f : Fiber p p.b T, f.Moderate g univ γ) :
    p.SlotSolver p.b (s.N (p.b + 1)).act :=
  g.solver h (gramOK.perturb h.price h.parent.succ (g.through h)
    ⟨by trop [hg.1], by trop [hg.1]⟩ (fun T hT f => (mod T hT f).gain h hg hT))

end Fiber

end PressureFeedback.Principal

end

end OAI.MathematicalPhysics.NavierStokes
