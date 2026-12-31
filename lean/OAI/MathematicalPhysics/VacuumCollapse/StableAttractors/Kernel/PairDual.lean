module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelTrace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone

/-!
# The physical pairing and its dual

Smooth algebraic duality used in adjoint kernels. The physical pairing
`stressPair` on metric variations and stress sources becomes a smoothly
invertible linear duality `pairDual`. To represent an acceleration
functional as a physical pairing, take the stress-to-acceleration
transpose then invert this duality (`dualOp`; see `dual_spec`).
This interface also serves to move the stress pairing to/from test
functions (e.g., `DarkVacuum`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel

set_option autoImplicit false

open scoped Accelerate FastAdditive

open ER

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth dependence of an operator follows by testing smoothness of
its effect (the operator itself is the derivative in the second slot). -/
theorem smooth_op {A : E → F →L[ℝ] G} {x : E}
    (h : CAt ⊤ (fun z : E × F => A z.1 z.2) (x, 0)) : CAt ⊤ A x := by
  simpa using ContDiffAt.fderiv (m := ↑(⊤ : ℕ∞))
    (f := fun x => ⇑(A x)) h (contDiffAt_const (c := (0 : F))) (by norm_cast)

end

local notation "T" => (Ten ℝ)

private theorem raw_linear (u w : T) : IsLinearMap ℝ (Raw.pair u w) := by
  constructor
  · intro h k
    simp only [Raw.pair, Raw.tr, unpack, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro c h
    simp only [Raw.pair, Raw.tr, unpack, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    simp_rw [mul_left_comm _ c]

lemma stressPair_comm (g w f : T) (t : ℝ) :
    stressPair g w f t = stressPair g f w t := by
  unfold stressPair
  rw [Raw.pair_comm]

private theorem linear (g w : T) (t : ℝ) :
    IsLinearMap ℝ (fun f => stressPair g w f t) := by
  constructor
  · intro h k
    simp only [stressPair, (raw_linear ..).map_add, mul_add]
  · intro c h
    simp only [stressPair, (raw_linear ..).map_smul, smul_eq_mul]
    ring

/-- Duality via stressPair. -/
def pairDual (g : T) (t : ℝ) : T →L[ℝ] T →L[ℝ] ℝ :=
  have left (f : T) : IsLinearMap ℝ (fun w => stressPair g w f t) := by
    rw [show (fun w => stressPair g w f t) = fun w => stressPair g f w t from
      funext fun w => stressPair_comm ..]
    exact linear ..
  LinearMap.toContinuousBilinearMap <|
    LinearMap.mk₂ ℝ (fun w f => stressPair g w f t)
      (fun _ _ f => (left f).map_add _ _) (fun _ _ f => (left f).map_smul _ _)
      (fun w => (linear g w t).map_add) (fun _ w => (linear g w t).map_smul _)

theorem pairDual_apply (g : T) (t : ℝ) (w f : T) :
    pairDual g t w f = stressPair g w f t := by rfl

private theorem pair_reg :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : T × T × T => Raw.pair z.1 z.2.1 z.2.2) := by
  simp only [Raw.pair, Raw.tr, unpack, Raw.raiseBoth_pair]
  fun_prop

theorem pairDual_reg {g : T} (hg : Temporal (unpack g)) (t : ℝ) :
    CAt ⊤ (Function.uncurry pairDual) (g, t) := by
  apply smooth_op
  apply smooth_op
  change CAt ⊤ (fun z : ((T × ℝ) × T) × T =>
    Real.exp (-2 * z.1.1.2) * density z.1.1.1 *
    Raw.pair (invTen z.1.1.1) z.1.2 z.2) _
  let z : ((T × ℝ) × T) × T := (((g, t), 0), 0)
  have h : CAt ⊤ (fun x => x) z := contDiffAt_id
  have a := (density_cAt hg.lorentz.det).comp z (f := fun y => y.1.1.1) h.fst.fst.fst
  have b := (invTen_cAt hg.lorentz.det).comp z (f := fun y => y.1.1.1) h.fst.fst.fst
  have d := pair_reg.contDiffAt.comp z (b.prodMk (h.fst.snd.prodMk h.snd))
  exact (((contDiffAt_const.mul h.fst.fst.snd).exp).mul a).mul d

/-- Effect on a pure tensor (in particular, an emission). -/
theorem pair_sq (g w : T) (q : X 4) :
    let l := Mat.mv (Mat.inv (unpack g)) q
    Raw.pair (invTen g) w (pack (fun i j => q i * q j)) = Mat.bil (unpack w) l l := by
  rw [← invTen_unpack]
  intro l
  let a := fun i j => q i * q j
  have hr i j : unpack (Raw.raiseBoth (invTen g) (pack a)) i j = l i * l j := by
    rw [unpack, Raw.raiseBoth_pair, unpack_pack_eq (fun _ _ => mul_comm ..)]
    dsimp [l, Mat.mv, a]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Raw.pair_comm, Raw.pair, Raw.tr, Mat.bil]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hr]
  ring

theorem pairDual_injective {g : T} (hg : Temporal (unpack g)) (t : ℝ) :
    Function.Injective (pairDual g t) := by
  intro h k he
  have hq (x : X 4) : Mat.bil (unpack h) x x = Mat.bil (unpack k) x x := by
    let q := Mat.mv (unpack g) x
    have hz := DFunLike.congr_fun he (pack (fun i j => q i * q j))
    rw [pairDual_apply, pairDual_apply, stressPair, stressPair,
      pair_sq, pair_sq, Mat.inv_mv_mv hg.lorentz.det] at hz
    exact mul_left_cancel₀
      (mul_ne_zero (Real.exp_pos _).ne' (density_pos hg.lorentz.det).ne') hz
  have he' : unpack h = unpack k := Mat.ext_bil fun x y => by
    have hxy := hq (x + y)
    simp only [Mat.bil_add_left, Mat.bil_add_right] at hxy
    rw [Mat.Symm.bil (unpack_swap h) y x, Mat.Symm.bil (unpack_swap k) y x, hq x, hq y] at hxy
    linarith only [hxy]
  rw [← pack_unpack h, ← pack_unpack k, he']

theorem pairDual_invertible {g : T} (hg : Temporal (unpack g)) (t : ℝ) :
    (pairDual g t).IsInvertible := by
  let A := pairDual g t
  have d : Module.finrank ℝ T = Module.finrank ℝ (T →L[ℝ] ℝ) := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq]
    exact (Subspace.dual_finrank_eq ..).symm
  exact ⟨(A.toLinearMap.linearEquivOfInjective
    (pairDual_injective hg t) d).toContinuousLinearEquiv, rfl⟩

private def acc (g : T) : T →L[ℝ] T :=
  LinearMap.toContinuousLinearMap (accel_linear g).mk'

/-- `(v,f) ↦ v ⬝ᵥ accel g f`. -/
private def accelPair (g : T) : T →L[ℝ] T →L[ℝ] ℝ :=
  ((dotCLM IdS).flip.comp (acc g)).flip

private theorem accelPair_reg {g : T} (hg : Temporal (unpack g)) :
    CAt ⊤ accelPair g := by
  have h : CAt ⊤ acc g :=
    smooth_op (accel_cAt hg.lorentz.det (left_ne_zero_of_mul_eq_one (mul_normalizer hg)) 0)
  apply smooth_op
  exact (((dotCLM IdS).contDiff.contDiffAt.comp (g, 0) contDiffAt_id.snd).clm_comp
    (h.comp (g, 0) contDiffAt_id.fst) :)

/-- Bundle `dual` as a linear map at temporal metrics. -/
def dualOp (g : T) (t : ℝ) : T →L[ℝ] T :=
  (pairDual g t).inverse.comp (accelPair g)

theorem dualOp_reg {g : T} (hg : Temporal (unpack g)) (t : ℝ) :
    CAt ⊤ (Function.uncurry dualOp) (g, t) := by
  have e := (pairDual_invertible hg t).contDiffAt_map_inverse.comp
    (f := Function.uncurry pairDual) (g, t) (pairDual_reg hg t)
  have a := (accelPair_reg hg).comp (g, t) contDiffAt_id.fst
  exact e.clm_comp a

private theorem dualOp_spec {g : T} (hg : Temporal (unpack g)) (t : ℝ) (v f : T) :
    stressPair g (dualOp g t v) f t = v ⬝ᵥ toAccel g f :=
  DFunLike.congr_fun ((pairDual_invertible hg t).self_apply_inverse (accelPair g v)) f

theorem dual_spec {g : T} (hg : Temporal (unpack g)) (v : T) (t : ℝ) (f : T) :
    stressPair g (dual g v t) f t = v ⬝ᵥ toAccel g f := by
  have e : ∃ w, ∀ f, stressPair g w f t = v ⬝ᵥ toAccel g f :=
    ⟨dualOp g t v, dualOp_spec hg t v⟩
  exact Classical.epsilon_spec e f

theorem dualOp_apply {g : T} (hg : Temporal (unpack g)) (t : ℝ) (v : T) :
    dualOp g t v = dual g v t :=
  pairDual_injective hg t <| ContinuousLinearMap.ext fun f =>
    (dualOp_spec hg t v f).trans (dual_spec hg v t f).symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel
