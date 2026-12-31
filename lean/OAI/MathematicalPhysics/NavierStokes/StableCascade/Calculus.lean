module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ribbon.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import OAI.Analysis.Calculus.RightDerivative.Calculus
public import OAI.Analysis.VectorCalculus.Adjugate
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameDefinition
public import OAI.Analysis.PotentialTheory.BiotSavart.NewtonianKernel
import OAI.Analysis.VectorCalculus.LieDerivative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral
import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Calculus in moving slot charts

* Diffusion operator and Lie differentiation under a change of chart.
* Differentiating in (nominal) time.
* Parabolic frames as charts; action on Biot–Savart.
-/

open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open scoped FastVector

/-! ## Spatial calculus -/

namespace Ribbon
open scoped Topology ContDiff
open Set Filter

namespace Seat

variable (p : Seat) {g : Wind} {x y : R3}

theorem hasFDerivAt_place (y : R3) : HasFDerivAt p.place p.lin y :=
  p.lin.hasFDerivAt.add_const _

theorem hasFDerivAt_home (x : R3) : HasFDerivAt p.home p.inv x := by
  rw [home_affine]
  exact p.inv.hasFDerivAt.const_add _

theorem hasFDerivAt_push (hg : DifferentiableAt ℝ g (p.home x)) :
    HasFDerivAt (p.push g) (p.coeff * (fderiv ℝ g (p.home x) * p.inv)) x :=
  p.coeff.hasFDerivAt.comp x (hg.hasFDerivAt.comp x (p.hasFDerivAt_home x))

theorem hasFDerivAt_turn (hg : DifferentiableAt ℝ g (p.place y)) :
    HasFDerivAt (p.turn g) (p.inv * (fderiv ℝ g (p.place y) * p.lin)) y :=
  p.inv.hasFDerivAt.comp y (hg.hasFDerivAt.comp y (p.hasFDerivAt_place y))

theorem divg_turn (hg : DifferentiableAt ℝ g (p.place y)) :
    coordDivergence (p.turn g) y = coordDivergence g (p.place y) := by
  change mtrace (fderiv ℝ (p.turn g) y) = mtrace (fderiv ℝ g (p.place y))
  rw [(p.hasFDerivAt_turn hg).fderiv, mtrace_mul, mul_assoc, p.lin_mul_inv, mul_one]

theorem divg_pull (hg : DifferentiableAt ℝ g (p.place y)) :
    coordDivergence (p.pull g) y = p.det * coordDivergence g (p.place y) := by
  rw [← p.divg_turn hg]
  change mtraceCLM ℝ (fderiv ℝ (p.det • p.turn g) y) = _
  rw [((p.hasFDerivAt_turn hg).const_smul p.det).fderiv, map_smul,
      ← (p.hasFDerivAt_turn hg).fderiv]
  rfl

theorem divg_push (hg : DifferentiableAt ℝ g (p.home x)) :
    coordDivergence (p.push g) x = p.det⁻¹ * coordDivergence g (p.home x) := by
  rw [← p.symm_pull, ← p.symm_det, ← p.symm_place]
  exact p.symm.divg_pull (by rw [p.symm_place]; exact hg)

theorem pd_push (hg : DifferentiableAt ℝ g (p.home x)) (i : Fin 3) :
    partialDeriv i (p.push g) x = p.coeff (fderiv ℝ g (p.home x) (p.inv (unitVec i))) := by
  rw [partialDeriv, (p.hasFDerivAt_push hg).fderiv]; rfl

theorem lap_push (hg : ContDiffAt ℝ 2 g (p.home x)) :
    coordLaplacian (p.push g) x = p.push (p.diffuse g) x := by
  rw [coordLaplacian, push, diffuse, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let L := ContinuousLinearMap.apply ℝ R3 (p.inv (unitVec i))
  have h : partialDeriv i (p.push g) =ᶠ[𝓝 x] p.push (L ∘ fderiv ℝ g) := by
    filter_upwards [(p.hasFDerivAt_home x).continuousAt.eventually
      (hg.eventually (by simp))] with y hy
    exact p.pd_push (hy.differentiableAt (by simp)) _
  have cd : ContDiffAt ℝ 1 (fderiv ℝ g) (p.home x) := hg.fderiv_right le_rfl
  have d := L.hasFDerivAt.comp (p.home x) (cd.differentiableAt one_ne_zero).hasFDerivAt
  rw [partialDeriv, h.fderiv_eq, ← partialDeriv, p.pd_push d.differentiableAt, d.fderiv]; rfl

theorem lieTwo_push {u : Wind}
    (hg : DifferentiableAt ℝ g (p.home x)) (hu : DifferentiableAt ℝ u x) :
    lieTwo u (p.push g) x = p.push (lieTwo (p.turn u) g) x := by
  have hu' : DifferentiableAt ℝ u (p.place (p.home x)) := p.place_home x |>.symm ▸ hu
  have hu2 : p.coeff (fderiv ℝ (p.turn u) (p.home x) (g (p.home x))) =
      fderiv ℝ u x (p.push g x) := by
    rw [(p.hasFDerivAt_turn hu').fderiv, p.place_home, push, coeff]
    simp only [mul_apply_eq_comp, smul_apply, p.lin_inv, map_smul]
  rw [lieTwo, lieBracket, advect_eq_fderiv, advect_eq_fderiv]
  conv_rhs =>
    rw [push, lieTwo, lieBracket, advect_eq_fderiv, advect_eq_fderiv, p.divg_turn hu', p.place_home,
        map_add, map_sub, map_smul, hu2]
  rw [(p.hasFDerivAt_push hg).fderiv, turn, p.place_home]; rfl

theorem diffuse_cross (g : Wind) (y : R3) :
    p.diffuse g y = ∑ i : Fin 3, fderiv ℝ (fderiv ℝ g) y (unitVec i)
      ((p.inv * transp p.inv) (unitVec i)) := by
  -- Expand first slot and sum on second.
  let D := fderiv ℝ (fderiv ℝ g) y
  have expand (x z : R3) : D x z = ∑ i, D (unitVec i) (x i • z) := by
    calc
      _ = D (∑ i, x i • unitVec i) z := by rw [sum_unitVec]
      _ = _ := by simp only [map_sum, map_smul, sum_apply, smul_apply]
  have e i j : p.inv (unitVec j) i = transp p.inv (unitVec i) j :=
    (mentry_transp p.inv j i).symm
  unfold diffuse
  conv_lhs => arg 2; ext; rw [expand]
  rw [Finset.sum_comm]
  simp only [← map_sum, ← map_smul, e, sum_unitVec]
  rfl

theorem diffuse_refl (hg : ContDiffAt ℝ 2 g y) : refl.diffuse g y = coordLaplacian g y := by
  rw [← refl_push g, lap_push (p := refl) (by simpa)]
  simp

theorem diffuse_similar (hg : ContDiffAt ℝ 2 g y) {r : ℝ}
    (hs : p.inv * transp p.inv = r • 1) :
    p.diffuse g y = r • coordLaplacian g y := by
  rw [p.diffuse_cross, hs, ← diffuse_refl hg]
  simp only [diffuse, smul_apply, map_smul, refl_inv, Finset.smul_sum]
  rfl

end Seat

namespace Ride

variable (p : Ride) {g u : Wind} {x y : R3}

theorem spin_place : p.spin (p.place y) = p.boost y := by rw [spin, p.home_place]

theorem hasFDerivAt_spin (x : R3) : HasFDerivAt p.spin (p.A' * p.inv) x :=
  (p.A'.hasFDerivAt.add_const _).comp x (p.hasFDerivAt_home x)

theorem hasFDerivAt_plan (hu : DifferentiableAt ℝ u (p.place y)) :
    HasFDerivAt (p.plan u) (p.inv * (fderiv ℝ u (p.place y) * p.lin - p.A')) y :=
  p.inv.hasFDerivAt.comp y ((hu.hasFDerivAt.comp y (p.hasFDerivAt_place y)).sub
    (p.A'.hasFDerivAt.add_const p.c'))

theorem plan_eq : p.plan u = p.turn (u - p.spin) := by
  funext y; rw [plan, Seat.turn, Pi.sub_apply, p.spin_place]

/-- The local equation contributes exactly its own defect in raw coordinates. -/
theorem defect (hg : ContDiffAt ℝ 2 g (p.home x)) (hu : DifferentiableAt ℝ u x)
    (μ : ℝ) (g' : Wind) :
    p.pushRate g g' x - (μ • coordLaplacian (p.push g) x - lieTwo u (p.push g) x) =
    p.push (g' - p.rate μ (p.plan u) g) x := by
  rw [pushRate, Pi.sub_apply, p.lap_push hg,
      show p.rate μ (p.plan u) g = μ • p.diffuse g - lieTwo (p.plan u) g from rfl,
      p.push_sub, p.push_sub, p.push_smul, p.plan_eq]
  simp only [Pi.sub_apply, Pi.smul_apply]
  have hs := (p.hasFDerivAt_spin x).differentiableAt
  rw [← p.lieTwo_push (hg.differentiableAt (by simp)) (hu.sub hs),
      lieTwo_op.sub_left_pi hu hs]
  abel

end Ride

end Ribbon

/-! ## Time calculus -/

namespace Ribbon
open Set

namespace Ride

variable {p q : ℝ → Ride} {I J : Set ℝ}

theorem moves_still (s : Seat) (I : Set ℝ) : Moves (fun _ => still s) I :=
  ⟨HasDerivR.const _ _, HasDerivR.const _ _⟩

theorem moves_refl (I : Set ℝ) : Moves (fun _ => refl) I := moves_still _ _

theorem Moves.mono (hp : Moves p I) (h : J ⊆ I) : Moves p J :=
  ⟨hp.lin.mono h, hp.c.mono h⟩

theorem Moves.congr (hp : Moves p I) (e : EqOn q p I) : Moves q I :=
  ⟨hp.lin.congr (fun _ h => by rw [e h]) (fun _ h => congrArg _ (e h)),
   hp.c.congr (fun _ h => by rw [e h]) (fun _ h => congrArg _ (e h))⟩

theorem Moves.follow (hp : Moves p I) {y y' : ℝ → R3} (hy : HasDerivR y y' I) :
    HasDerivR (fun t => (p t).place (y t))
      (fun t => (p t).boost (y t) + (p t).lin (y' t)) I where
  cont := (hp.lin.cont.clm_apply hy.cont).add hp.c.cont
  deriv t h := by
    rw [boost, add_right_comm]
    exact ((hp.lin.deriv t h).clm_apply (hy.deriv t h)).add (hp.c.deriv t h)

theorem Moves.place (hp : Moves p I) (y) :
    HasDerivR (fun t => (p t).place y) (fun t => (p t).boost y) I := by
  simpa using hp.follow (HasDerivR.const y I)

theorem Moves.trans (hp : Moves p I) (hq : Moves q I) :
    Moves (fun t => (p t).trans (q t)) I where
  lin :=
    ⟨(hq.lin.cont.clm_comp hp.lin.cont : _),
      fun t h => ((hq.lin.deriv t h).clm_comp (hp.lin.deriv t h) : _)⟩
  c := hq.follow hp.c

/-- Expansion matrix in raw coordinates. -/
def expansion (p : Ride) : Mat 3 3 := p.A' * p.inv

theorem expansion_lin (r : Ride) : r.expansion * r.lin = r.A' := by simp [expansion, mul_assoc]

theorem Moves.det (hp : Moves p I) :
    HasDerivR (fun t => (p t).det)
      (fun t => mtrace (p t).expansion * (p t).det) I where
  cont := ((differentiable_det (n := 3) (𝕜 := ℝ)).continuous.comp_continuousOn hp.lin.cont)
  deriv t h := hasDerivWithinAt_det_mul (by
    rw [expansion_lin]
    exact hp.lin.deriv t h)

theorem Moves.coeff (hp : Moves p I) :
    HasDerivR (fun t => (p t).coeff)
      (fun t => (p t).expansion * (p t).coeff - mtrace (p t).expansion • (p t).coeff) I where
  cont := (hp.det.cont.inv₀ (fun t _ => (p t).det_ne)).smul hp.lin.cont
  deriv t h := by
    have r := ((hp.det.deriv t h).inv (p t).det_ne).smul (hp.lin.deriv t h)
    rw [Seat.coeff, mul_smul_comm, smul_smul, sub_eq_add_neg, ← neg_smul]
    rw [expansion_lin, show -(mtrace (p t).expansion * (p t).det⁻¹) =
      -(mtrace (p t).expansion * (p t).det) / (p t).det ^ 2 by field_simp [(p t).det_ne]]
    exact r

private theorem inv_rate {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {f f' g : ℝ → R} (hf : HasDerivR f f' I) (h : ∀ t, f t * g t = 1) (k : ∀ t, g t * f t = 1) :
    HasDerivR g (fun t => -(g t * f' t * g t)) I := by
  let u (t) : Rˣ := ⟨_, _, h t, k t⟩
  have d (t) := hasFDerivAt_ringInverse (𝕜 := ℝ) (u t)
  conv => arg 1; rw [show g = Ring.inverse ∘ f from
    funext fun t => (Ring.inverse_unit (u t)).symm]
  exact ⟨fun t h => (d t).continuousAt.comp_continuousWithinAt (f := f) (hf.cont t h),
    fun t h => (d t).comp_hasDerivWithinAt t (hf.deriv t h)⟩

theorem Moves.inv (hp : Moves p I) :
    HasDerivR (fun t => (p t).inv)
      (fun t => -((p t).inv * (p t).A' * (p t).inv)) I :=
  inv_rate hp.lin (fun t => (p t).lin_mul_inv) (fun t => (p t).inv_mul_lin)

theorem Moves.home (hp : Moves p I) (x : R3) :
    HasDerivR (fun t => (p t).home x)
      (fun t => -((p t).inv ((p t).boost ((p t).home x)))) I where
  cont := hp.inv.cont.clm_apply (continuousOn_const.sub hp.c.cont)
  deriv t h := by
    have e := (hp.inv.deriv t h).clm_apply
      ((hasDerivWithinAt_const t _ x).sub (hp.c.deriv t h))
    rw [boost, map_add, neg_add, ← map_neg _ (p t).c']
    rw [neg_apply, zero_sub] at e
    exact e

end Ride
end Ribbon

/-! ## Frames as static charts -/

open Ribbon

theorem IsRot.det_one {R : R3 →L[ℝ] R3} (h : IsRot R) : R.det = 1 := by
  rw [mat_det_eq, ← h.cross, dot_eq_inner, h.inner, ← dot_eq_inner, triple_unitVec]

namespace Frame

variable (F G : Frame) (g : Wind) (x y : R3)

def seat : Seat where
  A := ContinuousLinearEquiv.equivOfInverse (F.l • F.R) (F.l⁻¹ • transp F.R)
        (fun x => by simp [F.rot.transpose_apply, F.ne])
        (fun x => by simp [F.rot.apply_transpose, F.ne])
  c := F.c

theorem seat_lin : F.seat.lin = F.l • F.R := rfl
theorem seat_inv : F.seat.inv = F.l⁻¹ • transp F.R := rfl
theorem seat_c : F.seat.c = F.c := rfl
theorem seat_place : F.seat.place = F.space := funext fun _ => add_comm ..

theorem seat_det : F.seat.det = F.l ^ 3 := by
  rw [Seat.det, seat_lin, mat_det_smul, F.rot.det_one, mul_one]

theorem seat_coeff : F.seat.coeff = F.l⁻¹ ^ 2 • F.R := by
  rw [Seat.coeff, seat_lin, seat_det, smul_smul]
  congr 1
  field_simp [F.ne]

@[simp] theorem seat_still : F.still.seat = F.seat := rfl

@[simp] theorem seat_refl : refl.seat = Seat.refl := by
  refine Seat.ext' _ _ ?_ rfl
  simp [seat_lin]

theorem seat_comp : (F.comp G).seat = G.seat.trans F.seat := by
  apply Seat.ext'
  · rw [Seat.trans_lin, seat_lin, seat_lin, seat_lin]
    ext x : 1
    simp [mul_smul, smul_comm F.l G.l]
  · rw [Seat.trans_c, seat_place, seat_c, seat_c, c_comp]

theorem seat_symm : F.symm.seat = F.seat.symm := by
  apply Seat.ext'
  · rw [Seat.symm_lin, seat_lin, seat_inv, l_symm, R_symm]
  · simp [seat_c, Seat.home, seat_inv]

theorem seat_home : F.seat.home = F.symm.space := by
  funext
  rw [← seat_place, seat_symm, Seat.symm_place]

theorem seat_pull : F.seat.pull = F.vort := by
  funext g x
  rw [Seat.pull, seat_det, seat_inv, seat_place, smul_smul]
  rw [show F.l ^ 3 * F.l⁻¹ = F.l ^ 2 by field_simp [F.ne]]
  rfl

theorem seat_push : F.seat.push = F.symm.vort := by
  funext
  rw [← seat_pull, seat_symm, Seat.symm_pull]

theorem seat_turn : F.seat.turn g = F.l⁻¹ ^ 2 • F.pull g := by
  funext
  rw [Seat.turn, seat_inv, smul_apply, seat_place,
    Pi.smul_apply, pull, smul_smul, show F.l⁻¹ ^ 2 * F.l = F.l⁻¹ by field_simp [F.ne]]

theorem seat_shape : F.seat.inv * transp F.seat.inv = F.l⁻¹ ^ 2 • 1 := by
  rw [seat_inv, transp_smul, transp_transp]
  ext x : 1
  rw [mul_apply_eq_comp, smul_apply, smul_apply, smul_apply,
    map_smul, smul_smul, sq, F.rot.transpose_apply]
  rfl

theorem seat_diffuse {g : Wind} {y : R3} (hg : ContDiffAt ℝ 2 g y) :
    F.seat.diffuse g y = F.l⁻¹ ^ 2 • coordLaplacian g y :=
  F.seat.diffuse_similar hg F.seat_shape

theorem norm_seat_lin : ‖F.seat.lin‖ = F.l := by
  rw [seat_lin, norm_smul, F.rot.op_norm, Real.norm_of_nonneg F.pos.le, mul_one]

theorem norm_seat_inv : ‖F.seat.inv‖ = F.l⁻¹ := by
  simpa only [seat_symm, Seat.symm_lin, l_symm] using F.symm.norm_seat_lin

theorem seat_bounds {P : ℝ} (h : F.l ≤ P) (hi : F.l⁻¹ ≤ P) (hc : ‖F.c‖ ≤ P) :
    F.seat.Bounds P :=
  ⟨F.norm_seat_lin.le.trans h, F.norm_seat_inv.le.trans hi, hc⟩

/-! ## Biot–Savart equivariance -/

open _root_.MeasureTheory

private def iso : R3 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometryEquiv.ofSurjective F.rot.linearIsometry F.rot.surjective

theorem integral_space {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 → E) :
    (∫ y, f y) = F.l ^ 3 • ∫ y, f (F.space y) := by
  have h (g : R3 → E) : (∫ y, g (F.R y)) = ∫ y, g y :=
    F.iso.measurePreserving.integral_comp F.iso.toHomeomorph.measurableEmbedding g
  unfold space
  rw [h (fun y => f (F.c + F.l • y)), volume.integral_comp_smul_of_nonneg
    (fun y => f (F.c + y)) F.l (hR := F.pos.le), finrank_euclideanSpace_fin,
    smul_inv_smul₀ (pow_ne_zero _ F.ne), integral_add_left_eq_self]

private theorem grad_rot (L) : grad (newtonKernel L) (F.R x) = F.R (grad (newtonKernel L) x) := by
  let R := F.iso.toContinuousLinearEquiv
  have h : newtonKernel L ∘ R = newtonKernel L := by
    funext y
    change newtonKernel L (F.R y) = _
    rw [newtonKernel, newtonKernel, F.rot.norm]
  apply ext_inner_right ℝ
  intro v
  obtain ⟨v, rfl⟩ := F.rot.surjective v
  rw [F.rot.inner, ← dot_eq_inner, ← dot_eq_inner, dot_grad_real, dot_grad_real]
  exact DFunLike.congr_fun ((R.comp_right_fderiv).symm.trans (by rw [h])) v

theorem grad_newtonKernel_space (L) :
    grad (newtonKernel (F.l * L)) (F.space x - F.space y) =
    F.l⁻¹ ^ 2 • F.R (grad (newtonKernel L) (x - y)) := by
  rw [space_sub_space, ← grad_rot, inv_pow]
  ext i
  exact partialDeriv_newtonKernel_scale F.pos L i _

private theorem bs_def (L) :
    biotSavart L g x = ∫ y, cross (grad (newtonKernel L) (x - y)) (g y) := rfl

theorem bs_scaled_seat_push (L) :
    biotSavart (F.l * L) (F.seat.push g) (F.space x) = F.l⁻¹ • F.R (biotSavart L g x) := by
  rw [bs_def, bs_def, F.integral_space, seat_push]
  simp_rw [grad_newtonKernel_space, vort_symm_space, cross_smul_left,
    cross_smul_right, ← F.rot.cross]
  rw [integral_smul, integral_smul, F.R.integral_comp_comm' F.rot.isometry.antilipschitzWith,
    smul_smul, smul_smul, show F.l ^ 3 * F.l⁻¹ ^ 2 * F.l⁻¹ ^ 2 = F.l⁻¹ by field_simp [F.ne]]

theorem bs_seat_push :
    biotSavart 0 (F.seat.push g) (F.space x) = F.l⁻¹ • F.R (biotSavart 0 g x) := by
  simpa only [mul_zero] using F.bs_scaled_seat_push g x 0

theorem bs_vort : biotSavart 0 (F.vort g) = F.pull (biotSavart 0 g) := by
  funext x
  simpa only [seat_push, symm_symm, l_symm, inv_inv, R_symm, space_symm_space, pull]
    using F.symm.bs_seat_push g (F.space x)

end Frame
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
