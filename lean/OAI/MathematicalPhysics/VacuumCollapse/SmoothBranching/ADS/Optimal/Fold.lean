module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIArena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APISilk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastActionEnergyDecode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy.Grades
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Height.EnergyEstimates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIAxis

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.OptimalAPITurn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.OptimalAPIBill
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.FormPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanTransformPull

/-!
# Folding a normalized reel across the equator

This is the Dirac reduction for the long-time energy. Compare §§8 and 19 of ADP.
We prove `TideAPI`, assuming in particular the doubled Dirac
estimate and gauge normalization.

1. Real-spin to complex-Dirac algebra, with symmetrizer and
   detuned dispersion.
2. From the raw equations to the doubled evolution. We use the
   normalized wall jets and invert one copy.
3. Unit-box estimates on each sheet and glue to the long-time
   bound, exploiting parity and elliptic recovery as needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Fold

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix RealLinear Ultra.Grow

open Ultra Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open Action Action.Height CEFE Sweep
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

section
open scoped PolyFamily VRing

/-!
# Dirac algebra for the long-time energy

Keep duality in view. Pack the real Dirac state as a complex vector of
dimension 12 so that duality is scalar multiplication by i. Use the
three spatial symbol matrices as a Clifford triple. For near-empty
coframes, after normalizing against the temporal symbol we get
deformed matrices `G` satisfying the quadratic dispersion relations
of `Plays`; no eigenvalue differentiations are involved.

On the physical states (Weyl and no auxiliary), the constant part of
the lower term is scalar thanks to duality. Conjugate by a pure phase,
periodic through the antipodal time, so that this scalar absorbs the
round-frame shift in the operator square. In this way the free system
can be used directly on all 12 components.

All symbols here coded as globally smooth functions, exact near the
empty coframe.
-/

/-! ## Duality -/

/-- Vector picture. -/
def pack : Spin ≃L[ℝ] Fiber := LinearEquiv.toContinuousLinearEquiv {
  toFun u := WithLp.toLp 2 (fun k => ⟨(u k.1).1 k.2, (u k.1).2 k.2⟩)
  invFun v i := (fun j => (v (i,j)).re, fun j => (v (i,j)).im)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := by ext; apply Complex.ext <;> simp <;> rfl
}

lemma pack_entry (u : Spin) (i : Fin 4) (j : Fin 3) :
    pack u (i,j) = ⟨(u i).1 j, (u i).2 j⟩ := rfl

def dual (u : Spin) : Spin := fun i => (u i).dual

lemma pack_dual (u : Spin) : pack (dual u) = Complex.I • pack u := by
  ext ⟨i,j⟩
  apply Complex.ext <;> simp [pack_entry] <;> rfl

lemma inner_re (u v : Spin) : (⟪pack u, pack v⟫_ℂ).re = Symbol.pairSpin u v := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Complex.re_sum, pack_entry,
    Symbol.pairSpin_formula, dot, sum3_eq, sum4_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [RCLike.inner_apply]
  ring

lemma exists_packOp :
    ∃ L : Op →L[ℝ] Endo, ∀ A, (∀ u, A (dual u) = dual (A u)) →
      ∀ u, L A (pack u) = pack (A u) := by
  let forget := (ContinuousLinearMap.restrictScalarsL ℂ Fiber Fiber ℝ ℝ).toLinearMap
  obtain ⟨F, hF⟩ := forget.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (fun _ _ e => DFunLike.ext _ _ fun v => DFunLike.congr_fun e v))
  refine ⟨F.toContinuousLinearMap.comp (pack.arrowCongr pack).toContinuousLinearMap,
    fun A hA u => ?_⟩
  let B := pack.arrowCongr pack A
  have e (x : Spin) : B (pack x) = pack (A x) := by
    simp [B, ContinuousLinearEquiv.arrowCongr_apply]
  have i (x : Fiber) : B (Complex.I • x) = Complex.I • B x := by
    obtain ⟨y,rfl⟩ := pack.surjective x
    rw [← pack_dual, e, hA, pack_dual, e]
  let C : Endo := {
    toFun := B
    map_add' := map_add B
    map_smul' := by
      intro c x
      change B (c • x) = c • B x
      rw [← Complex.re_add_im c]
      simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul, i]
    cont := B.continuous }
  have ec : F B = C := DFunLike.congr_fun hF C
  change F B (pack u) = _
  rw [ec]
  exact e u

/-- Complex operator (assuming commutation with duality). -/
def packOp := exists_packOp.choose

lemma packOp_apply (A : Op) (hA : ∀ u, A (dual u) = dual (A u)) (u) :
    packOp A (pack u) = pack (A u) :=
  exists_packOp.choose_spec A hA u

lemma endo_ext {A B : Endo} (h : ∀ u, A (pack u) = B (pack u)) : A = B :=
  DFunLike.ext _ _ (pack.surjective.forall.mpr h)

/-! ## Pauli algebra -/

open Sweep.Symbol (cliff coCliff)

def pauli := packOp.comp cliff

lemma pauli_pack (x : V 4) (u : Spin) :
    pauli x (pack u) = pack (cliff x u) := by
  refine packOp_apply (cliff x) (fun v => ?_) u
  simp only [Symbol.cliff_apply]
  vring

lemma pauli_symm (x : V 4) : IsSelfAdjoint (pauli x) := by
  have re (u v) : (⟪pauli x u, v⟫_ℂ).re = (⟪u, pauli x v⟫_ℂ).re := by
    obtain ⟨u,rfl⟩ := pack.surjective u
    obtain ⟨v,rfl⟩ := pack.surjective v
    rw [pauli_pack, pauli_pack, inner_re, inner_re, Symbol.cliff_symm]
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (fun u v => Complex.ext (re u v) ?_)
  simpa [inner_smul_right] using re u (Complex.I • v)

lemma pauli_time : pauli (ESU.leg 0) = 1 := by
  refine endo_ext fun u => ?_
  rw [pauli_pack, Height.cliff_time]
  rfl

lemma cliff_pair (u : Spin) :
    (fun i j : Fin 3 => cliff (ESU.leg i.succ) (cliff (ESU.leg j.succ) u)) = fun i j =>
      (if i = j then u else 0) -
      dual (sum3 fun k => eps3 i j k • cliff (ESU.leg k.succ) u) := by
  simp only [Symbol.cliff_apply]
  vring

/-- The fixed Clifford triple. -/
def triple : Clifford where
  γ i := pauli (ESU.leg i.succ)
  symm _ := pauli_symm _
  rule i j := by
    refine endo_ext fun u => ?_
    rw [mul_apply_eq_comp, pauli_pack, pauli_pack, congrFun (congrFun (cliff_pair u) i) j,
      sum3_eq, map_sub, pack_dual, map_sum, sub_apply, smul_apply, sum_apply]
    simp only [map_smul, smul_apply, pauli_pack]
    split <;> simp

/-! ## Principal coefficients

Given time and spatial covectors, normalize against time by the
adjugate. The speed shift comes from the mixed temporal-spatial
Lorentz component relative to the time-time component.
-/

section

variable {R : Type} [Ring R] [Algebra ℝ R] (P : V 4 → R)

def sharp (x : V 4) := P x - (2 * x 0) • (1 : R)

def undo (x : V 4) (η : ℝ) := η • sharp P x

def affine (x : V 4) (η : ℝ) (y : V 4) := undo P x η * P y

def speed (x : V 4) (η : ℝ) (y : V 4) := η * mdot x y

def wave (x : V 4) (η : ℝ) (y : V 4) := affine P x η y - speed x η y • (1 : R)

def dispersion (x : V 4) (η : ℝ) (y z : V 4) :=
  2 * speed x η y * speed x η z - η * (2 * mdot y z)

variable {P} (adjugate : ∀ x y, sharp P x * P y + sharp P y * P x =
    (2 * mdot x y) • (1 : R))

include adjugate

lemma sharp_pauli (x : V 4) : sharp P x * P x = mdot x x • (1 : R) := by
  have h := congrArg ((1 / 2 : ℝ) • ·) (adjugate x x)
  rw [← two_smul ℝ, smul_smul, smul_smul, ← mul_assoc] at h
  norm_num at h
  exact h

lemma pauli_sharp (x : V 4) : P x * sharp P x = mdot x x • (1 : R) := by
  rw [← sharp_pauli adjugate, sharp, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul]

lemma undo_left {x : V 4} {η : ℝ} (h : η * mdot x x = 1) :
    undo P x η * P x = 1 := by
  rw [undo, smul_mul_assoc, sharp_pauli adjugate, smul_smul, h, one_smul]

lemma undo_right {x : V 4} {η : ℝ} (h : η * mdot x x = 1) :
    P x * undo P x η = 1 := by
  rw [undo, mul_smul_comm, pauli_sharp adjugate, smul_smul, h, one_smul]

lemma pauli_affine {x : V 4} {η : ℝ} (h : η * mdot x x = 1) (y) :
    P x * affine P x η y = P y := by
  rw [affine, ← mul_assoc, undo_right adjugate h, one_mul]

lemma quadratic {x : V 4} {η : ℝ} (h : η * mdot x x = 1) (y z : V 4) :
    wave P x η y * wave P x η z + wave P x η z * wave P x η y =
      dispersion x η y z • (1 : R) := by
  have prod (y z : V 4) :
      affine P x η y * affine P x η z =
        (2 * speed x η y) • affine P x η z - η • (sharp P y * P z) := by
    rw [affine, undo, smul_mul_assoc, eq_sub_of_add_eq (adjugate x y), smul_mul_assoc,
      sub_mul, smul_mul_assoc, one_mul, mul_assoc, pauli_affine adjugate h, smul_sub, smul_smul,
      mul_left_comm η, speed]
  rw [wave, wave, sub_mul, sub_mul]
  simp only [mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, prod]
  rw [eq_sub_of_add_eq (adjugate y z), dispersion]
  module

end

lemma sharp_pack (x : V 4) (u : Spin) :
    sharp pauli x (pack u) = pack (coCliff x u) := by
  rw [Symbol.coCliff_apply, map_sub, map_smul, ← pauli_pack]
  rfl

lemma adjugate (x y : V 4) :
    sharp pauli x * pauli y + sharp pauli y * pauli x = (2 * mdot x y) • (1 : Endo) := by
  refine endo_ext fun u => ?_
  rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, pauli_pack, pauli_pack, sharp_pack,
    sharp_pack, ← map_add, smul_apply, one_apply_eq_self, ← map_smul]
  congr 1
  have h := Symbol.co_spin_add 1 x y
  simp only [Symbol.co_eq, Symbol.spin_eq, Symbol.g_eq, Symbol.frame_apply,
    inv_one, Matrix.transpose_one, Matrix.one_mulVec] at h
  exact DFunLike.congr_fun h u

/-! ## Working over solder variables

`gFn` etc. are functions used with a **solder-only** or
**lower-only** gap as argument. We can thus appeal to finite-order
vanishing on the equator later.
-/

open scoped Topology

def row (i : Fin 4) (a : Gap) : V 4 := ei a i

lemma row_zero (i) : row i 0 = ESU.leg i := by
  rw [row, valid_zero.inv, e_zero, inv_one]
  funext j
  simp [Matrix.one_apply, ESU.leg, Pi.single_apply, eq_comm]

lemma cd_row (i) : ContDiff ℝ ∞ (row i) :=
  contDiff_pi.mp smooth_ei i

def quad (i j : Fin 4) (a : Gap) := mdot (row i a) (row j a)

lemma cd_quad (i j) : ContDiff ℝ ∞ (quad i j) := by
  have h : ContDiff ℝ ∞ (Function.uncurry mdot) := by poly_fam
  exact h.comp ((cd_row i).prodMk (cd_row j))

lemma quad_t : quad 0 0 0 = -1 := by rw [quad, row_zero]; vring

lemma quad_ne : ∀ᶠ a in 𝓝 0, quad 0 0 a ≠ 0 :=
  (cd_quad 0 0).continuous.continuousAt.eventually_ne (by rw [quad_t]; norm_num)

lemma inv_exists : ∃ f, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 0] fun a => (quad 0 0 a)⁻¹ :=
  extend_zero (quad_ne.mono fun _ ha => (cd_quad 0 0).contDiffAt.inv ha)

def recip := inv_exists.choose

lemma cd_recip : ContDiff ℝ ∞ recip := inv_exists.choose_spec.1

def Right (a : Gap) : Prop := recip a * mdot (row 0 a) (row 0 a) = 1

lemma right_zero : ∀ᶠ a in 𝓝 0, Right a := by
  filter_upwards [inv_exists.choose_spec.2, quad_ne] with a ha h
  change recip a * quad 0 0 a = 1
  rw [recip, ha, inv_mul_cancel₀ h]

lemma recip_zero : recip 0 = -1 := by
  simp [recip, inv_exists.choose_spec.2.self_of_nhds, quad_t]

def α (i : Fin 4) (a : Gap) := pauli (row i a)

def un (a : Gap) := undo pauli (row 0 a) (recip a)

def spd (i : Fin 3) (a : Gap) := speed (row 0 a) (recip a) (row i.succ a)

def gFn (i : Fin 3) (a : Gap) := un a * α i.succ a - triple.γ i

def sFn (a : Gap) := α 0 a - 1

def rFn (i : Fin 3) (a : Gap) : ℂ := spd i a

def disp (i j : Fin 3) (a : Gap) :=
  dispersion (row 0 a) (recip a) (row i.succ a) (row j.succ a)

def eFn (i j : Fin 3) (a : Gap) : ℂ :=
  ↑(disp i j a - (if i = j then 2 else 0))

lemma cd_α (i) : ContDiff ℝ ∞ (α i) := pauli.contDiff.comp (cd_row i)

lemma cd_un : ContDiff ℝ ∞ un :=
  cd_recip.smul ((cd_α 0).sub
    ((contDiff_const.mul (contDiff_pi.mp (cd_row 0) 0)).smul contDiff_const))

lemma cd_spd (i) : ContDiff ℝ ∞ (spd i) :=
  cd_recip.mul (cd_quad 0 i.succ)

lemma cd_disp (i j) : ContDiff ℝ ∞ (disp i j) :=
  ((contDiff_const.mul (cd_spd i)).mul (cd_spd j)).sub
    (cd_recip.mul (contDiff_const.mul (cd_quad i.succ j.succ)))

lemma spd_zero (i) : spd i 0 = 0 := by
  rw [spd, speed, row_zero, row_zero]
  fin_cases i <;> vring

lemma square_zero (i j : Fin 3) :
    mdot (ESU.leg i.succ) (ESU.leg j.succ) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> vring

lemma disp_zero (i j) : disp i j 0 = if i = j then 2 else 0 := by
  rw [disp, dispersion, ← spd, spd_zero, recip_zero, row_zero, row_zero, row_zero,
    square_zero]
  split <;> ring

lemma un_zero : un 0 = 1 := by
  have h := undo_left adjugate right_zero.self_of_nhds
  change un 0 * _ = _ at h
  rwa [row_zero, pauli_time, mul_one] at h

structure Offset {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Gap → E) : Prop where
  cd : ContDiff ℝ ∞ F
  zero : F 0 = 0

lemma offset_g (i) : Offset (gFn i) :=
  ⟨(cd_un.mul (cd_α i.succ)).sub contDiff_const,
   by rw [gFn, un_zero, one_mul, α, row_zero]; exact sub_self _⟩

lemma offset_s : Offset sFn :=
  ⟨(cd_α 0).sub contDiff_const, by rw [sFn, α, row_zero, pauli_time, sub_self]⟩

lemma offset_r (i) : Offset (rFn i) :=
  ⟨Complex.ofRealCLM.contDiff.comp (cd_spd i), by rw [rFn, spd_zero, Complex.ofReal_zero]⟩

lemma offset_e (i j) : Offset (eFn i j) :=
  ⟨Complex.ofRealCLM.contDiff.comp ((cd_disp i j).sub contDiff_const),
    by rw [eFn, disp_zero, sub_self, Complex.ofReal_zero]⟩

lemma add_g (i a) : triple.γ i + gFn i a = un a * α i.succ a :=
  add_sub_cancel _ _

lemma add_s (a) : 1 + sFn a = α 0 a := add_sub_cancel _ _

lemma wave_id (i a) :
    triple.γ i + gFn i a - rFn i a • (1 : Endo) =
      wave pauli (row 0 a) (recip a) (row i.succ a) := by
  rw [add_g, rFn]
  rfl

lemma herm (a) : IsSelfAdjoint (1 + sFn a) := by rw [add_s]; exact pauli_symm _

lemma symm {a} (h : Right a) (i) :
    IsSelfAdjoint ((1 + sFn a) * (triple.γ i + gFn i a)) := by
  rw [add_s, add_g, ← mul_assoc, α, un, undo_right adjugate h, one_mul]
  exact pauli_symm _

lemma square {a} (h : Right a) (i j) :
    let k := fun l => triple.γ l + gFn l a - rFn l a • (1 : Endo)
    k i * k j + k j * k i =
      (if i = j then 2 else 0) + eFn i j a • (1 : Endo) := by
  dsimp only
  rw [wave_id, wave_id, quadratic adjugate h]
  change disp i j a • _ = _ +
    (disp i j a - (if i = j then 2 else 0)) • (1 : Endo)
  rw [sub_smul]
  split
  · rw [two_smul, one_add_one_eq_two, add_sub_cancel]
  · rw [zero_smul ℝ (1 : Endo), sub_zero, zero_add]

/-! ## Lower coefficients -/

def keepEOne (a : TAlg) : TAlg := (0,a.e,0,0)

def dropPOne (a : TAlg) : TAlg := (a.lam,a.e,0,a.γ)

/-- Forget everything but solder. -/
def keepE : Gap →L[ℝ] Gap :=
  (plin% (fun a : Gap => fun i => keepEOne (a i))).mk'.toContinuousLinearMap

/-- Forget p. -/
def dropP : Gap →L[ℝ] Gap :=
  (plin% (fun a : Gap => fun i => dropPOne (a i))).mk'.toContinuousLinearMap

lemma keepE_pull (m a) : keepE (pull₁ m a) = pull₁ m (keepE a) :=
  Cov.pull₁_map _ (plin% keepEOne) _

lemma dropP_pull (m a) : dropP (pull₁ m a) = pull₁ m (dropP a) :=
  Cov.pull₁_map _ (plin% dropPOne) _

lemma keepE_dropP (a) : keepE (dropP a) = keepE a := rfl

lemma e_keepE (a) : Height.e (keepE a) = Height.e a := rfl

structure Ready (a : Gap) : Prop where
  valid : Valid a
  keepEValid : Valid (keepE a)
  right : Right (keepE a)

lemma ready_zero : ∀ᶠ a in 𝓝 0, Ready a := by
  have t : Tendsto keepE (𝓝 0) (𝓝 0) := (map_zero keepE) ▸ keepE.continuous.continuousAt
  filter_upwards [valid_zero.near, t.eventually valid_zero.near, t.eventually right_zero]
    with a v s r using ⟨v,s,r⟩

lemma Ready.ei {a} (h : Ready a) : ei (keepE a) = ei a := by
  rw [h.keepEValid.inv, h.valid.inv, e_keepE]

def lower (a : Gap) := advection (ei a) (ESU.A₀ + a)

lemma cd_lower : ContDiff ℝ ∞ lower :=
  (smooth_advection.comp smooth_ei).clm_apply (contDiff_const.add contDiff_id)

def beta (a : Gap) :=
  packOp (advection (ei (keepE a)) (ESU.A₀ + a))

def fFn (a : Gap) :=
  Complex.I • (un (keepE a) * beta a - beta 0)

lemma offset_f : Offset fFn := by
  have h : ContDiff ℝ ∞ beta :=
    packOp.contDiff.comp ((smooth_advection.comp (smooth_ei.comp keepE.contDiff)).clm_apply
      (contDiff_const.add contDiff_id))
  exact ⟨(((cd_un.comp keepE.contDiff).mul h).sub contDiff_const).const_smul Complex.I,
    by rw [fFn, map_zero, un_zero, one_mul, sub_self, smul_zero]⟩

lemma via_dual (a u) : via a (dual u) = dual (via a u) := by vring

lemma via_dropP (a u) : via (dropP a) u = via a u := rfl

lemma adv_dropP (m a) :
    advection m (ESU.A₀ + dropP a) = advection m (ESU.A₀ + a) := by
  refine DFunLike.ext _ _ fun u => ?_
  change via (pull₁ m _) u = via (pull₁ m _) u
  rw [← via_dropP, dropP_pull, show dropP (_+dropP a) = dropP (ESU.A₀+a) from rfl, ← dropP_pull,
    via_dropP]

lemma beta_pack {a} (h : Ready a) (u) :
    beta (dropP a) (pack u) = pack (lower a u) := by
  rw [beta, keepE_dropP, h.ei, adv_dropP]
  exact packOp_apply _ (fun _ => via_dual _ _) _

lemma beta_zero (u) : beta 0 (pack u) = pack (lower 0 u) := by
  simpa only [map_zero] using beta_pack ready_zero.self_of_nhds u

lemma α_pack {a} (h : Ready a) (i u) :
    α i (keepE a) (pack u) = pack (letter a i u) := by
  rw [α, pauli_pack, row, h.ei, letter]

/-! ## The scalar shift

Physical states form the Weyl subspace. On these, the constant part
of the lower term is pure phase. Thus the lower coefficient `fFn`
really is lower order *and* small, with remaining scalar offset
-1 in i times the evolution.
-/

def Physical (u : Spin) : Prop :=
  u 0 = 0 ∧ hWedge ESU.leg (diagonal (tail u)) = 0

lemma mass {u : Spin} (p : Physical u) :
    lower 0 u = (3 : ℝ) • dual u := by
  change via (pull₁ (ei 0) (ESU.A₀ + 0)) u = _
  rw [add_zero, valid_zero.inv, e_zero, inv_one, pull₁_one]
  vring_mod [p.1, p.2]

lemma mass_complex {u : Spin} (p : Physical u) :
    beta 0 (pack u) = (3 * Complex.I) • pack u := by
  rw [beta_zero, mass p, map_smul, pack_dual, mul_smul]
  rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num]
  rfl

def G (a : Gap) (i : Fin 3) := triple.γ i + gFn i (keepE a)

def F (a : Gap) := fFn (dropP a)

/-- Equation before detuning. -/
def RealDirac (a : Gap) (u : Spin) (v : Frm Spin) :=
  ∑ i, letter a i (v i) = lower a u

lemma pack_dirac {a} (h : Ready a) {u v} (eqn : RealDirac a u v) :
    pack (v 0) + (∑ i, G a i (pack (v i.succ))) =
      (un (keepE a) * beta (dropP a)) (pack u) := by
  rw [mul_apply_eq_comp, beta_pack h, ← eqn, map_sum, map_sum]
  simp_rw [← α_pack h, ← mul_apply_eq_comp]
  symm
  rw [Fin.sum_univ_succ]
  have ht : un (keepE a) * α 0 (keepE a) = 1 := undo_left adjugate h.right
  simp only [G, add_g, ht, one_apply_eq_self]

lemma F_pack {u : Spin} (p : Physical u) (a) :
    F a (pack u) =
      Complex.I • (un (keepE a) * beta (dropP a)) (pack u) + (3 : ℂ) • pack u := by
  rw [F, fFn, keepE_dropP, smul_apply, sub_apply, smul_sub, mass_complex p, smul_smul,
    mul_left_comm Complex.I (3 : ℂ), Complex.I_mul_I, mul_neg_one, neg_smul, sub_neg_eq_add]

lemma detune {a} (h : Ready a) {u v} (p : Physical u) (eqn : RealDirac a u v) (c : ℂ) :
    Complex.I • (c • pack (v 0) + (-2 * Complex.I * c) • pack u) =
      (∑ i, G a i ((-Complex.I) • c • pack (v i.succ))) -
        c • pack u + F a (c • pack u) := by
  simp_rw [map_smul, ← Finset.smul_sum]
  rw [F_pack p, ← pack_dirac h eqn, smul_add Complex.I (c • _),
    smul_smul Complex.I (-2 * Complex.I * c), ← mul_assoc,
    mul_left_comm Complex.I (-2 : ℂ), Complex.I_mul_I]
  module

/-! ## Clock rotations -/

def osc (k : ℂ) (p : ESU) := Complex.exp (k * p.1)

lemma osc_cancel (k p) : osc (-k) p * osc k p = 1 := by
  rw [osc, osc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]

lemma osc_norm {k : ℂ} (hk : k.re = 0) (p) : ‖osc k p‖ = 1 := by
  simp [osc, Complex.norm_exp, hk]

lemma cm_osc (k) : Cm ESU ∞ (osc k) :=
  ESU.cm_fst.postcomp (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

lemma ed_osc (k : ℂ) (i p) :
    Ederiv i (osc k) p = (if i = 0 then k else 0) * osc k p := by
  have h : HasDerivAt (fun t : ℝ => Complex.exp (k*t)) (osc k p * k) p.1 := by
    simpa [osc] using ((Complex.ofRealCLM.hasDerivAt (x := p.1)).const_mul k).cexp
  refine (frD_postcomp _ (ESU.cm_fst p) h.differentiableAt i).trans ?_
  rw [h.hasFDerivAt.fderiv, ← Ederiv, Ederiv_fst]
  split
  · simp [mul_comm]
  · simp

def rate : ℂ := -2 * Complex.I

lemma rate_re : rate.re = 0 := by simp [rate]

lemma osc_ahead (p) : osc rate (ahead p) = osc rate p := by
  simp only [osc, ahead, rate, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [show -2 * Complex.I * ↑Real.pi = -(2 * (Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

variable {u : ESU → Spin}

def twist (k : ℂ) (f : ESU → Fiber) (p : ESU) := osc k p • f p

lemma cm_twist {f : ESU → Fiber} (h : Cm ESU ∞ f) (k) : Cm ESU ∞ (twist k f) :=
  (cm_osc k).smul h

lemma ed_twist {f : ESU → Fiber} (h : Cm ESU ∞ f) (k i p) :
    Ederiv i (twist k f) p = twist k (Ederiv i f) p +
      (if i = 0 then k else 0) • twist k f p := by
  refine (frD_smul _ (cm1 (cm_osc k) p) (cm1 h p) i).trans ?_
  rw [← Ederiv, ed_osc, mul_smul, add_comm]
  rfl

def tune (u : ESU → Spin) := twist rate (pack ∘ u)

lemma cm_tune (h : Cm ESU ∞ u) : Cm ESU ∞ (tune u) := cm_twist (h.postcomp pack.contDiff) _

lemma ed_tune (h : Cm ESU ∞ u) (i p) :
    Ederiv i (tune u) p = osc rate p • pack (Ederiv i u p) +
      ((if i = 0 then rate else 0) * osc rate p) • pack (u p) := by
  have e : Ederiv i (pack ∘ u) p = pack (Ederiv i u p) :=
    ed_map pack.toContinuousLinearMap h i p
  rw [tune, ed_twist (h.postcomp pack.contDiff), twist, e, mul_smul]
  rfl

lemma tune_undo (u : ESU → Spin) :
    pack.symm ∘ twist (-rate) (tune u) = u := by
  funext p
  simp only [Function.comp_apply, tune, twist, smul_smul, osc_cancel, one_smul,
    ContinuousLinearEquiv.symm_apply_apply]

lemma tune_turn (u v : ESU → Spin) :
    tune (u + v ∘ ahead) = tune u + tune v ∘ ahead := by
  funext p
  simp [tune, twist, osc_ahead, smul_add]

lemma wave_tune (hu : Cm ESU ∞ u) {p a} (h : Ready a) (ph : Physical (u p))
    (eqn : RealDirac a (u p) (Ed u p)) :
    Complex.I • Ederiv 0 (tune u) p =
      (∑ i, G a i ((-Complex.I) • Ederiv i.succ (tune u) p)) -
        tune u p + F a (tune u p) := by
  simp only [ed_tune hu, ↓reduceIte, Fin.succ_ne_zero, zero_mul, zero_smul, add_zero]
  exact detune h ph eqn _

/-!
# Folding the evolution

## Encode a raw reel

Wedge constraint gives exact recovery. Then the Bianchi relation
and the connection equation give the first order system. (We invoke
the cylinder Dirac identity, a decomposition of the Bianchi
residual even off-shell; by using it we naturally avoid bookkeeping
of connection terms when changing to the coframe components.)
-/

def put (a : Gap) := codex (ei a)

def read (a : Gap) := reconstruct (Height.e a)

lemma cd_put : ContDiff ℝ ∞ put := smooth_codex.comp smooth_ei

lemma cd_read : ContDiff ℝ ∞ read := smooth_reconstruct.comp smooth_e

def spin (g : Reel) (p : ESU) := put (conn g p) (weyl g p)

def spinZ (g : Reel) := tune (spin g)

def correction (g : Reel) : Reel := fun p =>
  ((g p).I, (g p).A, read (conn g p) (spin g p))

lemma raw_a (g : Reel) (p) : ESU.A₀ + conn g p = (g p).A := add_sub_cancel ..

lemma raw_e (g : Reel) (p) : Height.e (conn g p) = (g p).cof := by
  rw [Height.e, raw_a]; rfl

lemma raw_r (g : Reel) (p) :
    read (conn g p) (spin g p) = Sweep.curvature (g p).cof (spin g p) := by
  rw [read, raw_e]; rfl

variable {g : Reel} {a b : ℝ} {p : ESU}

lemma spin_aux (g : Reel) (p) : spin g p 0 = 0 := rfl

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Flat (k : ℕ) (p : ESU) (f : ESU → E) : Prop where
  smooth : Cm ESU ∞ f
  jet : ∀ w : List (Fin 4), w.length ≤ k → Ederivs w f p = 0

end

/-- Wall vanishing condition; see `seamJet` from `EvenJet`. -/
structure SeamJet (g : Reel) (p : ESU) : Prop where
  zero : conn g p = 0
  keepE : Flat 2 p (Fold.keepE ∘ conn g)
  dropP : Flat 1 p (Fold.dropP ∘ conn g)

/-- Normalized solution on an interval, with connection in pointwise band. -/
structure Prepared (a b : ℝ) (g : Reel) : Prop extends Live a b g where
  lt : a < b
  ready : ∀ p ∈ iSlab (Icc a b), Ready (conn g p)
  even : ∀ p : ESU, p.1 ∈ Icc a b → ESU.z p = 0 → SeamJet g p

open Action.Adapter

namespace Prepared

variable (h : Prepared a b g)
include h

lemma wedge (hp : p ∈ iSlab (Icc a b)) :
    hWedge (colegs (Height.e (conn g p))) (weyl g p) = 0 := by
  rw [raw_e]; exact (defects_H g p).symm.trans (congrArg Res.H (h.actual p hp))

lemma reading (hp : p ∈ iSlab (Icc a b)) :
    read (conn g p) (spin g p) = weyl g p := by
  have v := (h.ready p hp).valid
  symm
  rw [read, spin, put, v.inv, ← sub_eq_zero, ← extract_wedge v.det, h.wedge hp, extract_zero]

lemma weyl_eq (hp : p ∈ iSlab (Icc a b)) :
    weyl g p = Sweep.curvature (Height.e (conn g p)) (spin g p) :=
  (h.reading hp).symm

lemma physical (hp : p ∈ iSlab (Icc a b)) : Physical (spin g p) := by
  refine ⟨spin_aux .., ?_⟩
  have v := (h.ready p hp).valid
  let e := Height.e (conn g p)
  have w : hWedge (pull₁ e⁻¹ (colegs e)) (pull₂ e⁻¹ (weyl g p)) = 0 := by
    rw [hWedge_pull, h.wedge hp]
    exact (TwoForm.pull₃L e⁻¹).map_zero
  rw [pull₁_colegs_inv v.det, h.weyl_eq hp, Sweep.curvature, ← pull₂_mul,
    mat_mul_inv v.det, pull₂_one] at w
  rw [show ESU.leg = flatLegs by vring]
  exact w

lemma correction_eq (hp : p ∈ iSlab (Icc a b)) :
    correction g p = g p :=
  Prod.ext rfl (Prod.ext rfl (h.reading hp))

lemma trace (ht : p.1 ∈ Icc a b) (hz : ESU.z p = 0) : traceTwo p (weyl g p) := by
  have t : traceTwo p (weyl g p - 0) := (h.wall p ht hz).trace
  rwa [sub_zero] at t

lemma mirror [GeoExterior] [EdgeAPI] (hp : p ∈ iSlab (Icc a b)) :
    Wall p (spin g p) := by
  intro hz
  have ha := adapted hz
  have al : Symbol.Aligned (Height.e (conn g p)) (ESU.I₀ p).n (normal p) := by
    refine ⟨ha.unit, 1, ?_⟩
    rw [Symbol.frame_apply, (h.even p hp.1 hz).zero, e_zero, inv_one, Matrix.transpose_one,
      Matrix.one_mulVec, one_smul, ← Parity.normal4_tx, normal, Parity.normal4_tail ha]
  refine Symbol.odd_zero.mp (odd_of_tang_insert_zero ha (h.ready p hp).valid.det al
    (spin_aux g p) ?_)
  have t := (EdgeAPI.traceTwo_iff hz _).mp (h.trace hp.1 hz)
  rw [EdgeAPI.tangent_eq hz, h.weyl_eq hp] at t
  exact t

variable [StillAPI]

lemma cm_spin : Cm ESU ∞ (spin g) :=
  ((cm_conn h.smooth).postcomp cd_put).clm_apply (cm_weyl h.smooth)

lemma cm_correction : Cm ESU ∞ (correction g) :=
  h.smooth.fst.prodMk (h.smooth.snd.fst.prodMk
    (((cm_conn h.smooth).postcomp cd_read).clm_apply h.cm_spin))

variable [GeoExterior]

lemma defects_zero (hp : p ∈ iSlab (Icc a b)) : defects (correction g) p = 0 :=
  (Splitting.rawError_eq (cm1 h.cm_correction p) (cm1 h.smooth p)
    (SlabLaw.thick_iSlab (by rw [interior_Icc, closure_Ioo h.lt.ne]) hp)
    (fun _ hx => h.correction_eq hx) _).trans (h.actual p hp)

lemma dirac [RawAPI] (hp : p ∈ iSlab (Icc a b)) :
    RealDirac (conn g p) (spin g p) (Ed (spin g) p) := by
  have v := (h.ready p hp).valid
  have frame : (correction g p).cof * ei (conn g p) = 1 := by
    rw [h.correction_eq hp, v.inv, ← raw_e, mat_mul_inv v.det]
  have sol := cylinder_G h.cm_spin h.cm_correction (raw_r g) (spin_aux g) frame
  rw [h.defects_zero hp, forcing_zero, h.correction_eq hp] at sol
  let := model
  have L := model_ok.toLaws
  rw [L.principal, L.sym_eq] at sol
  rw [RealDirac, lower, advection_eq v _ rfl, raw_a]
  exact eq_neg_of_add_eq_zero_left sol

end Prepared

/-! ## Sewing on the equator -/

section

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f v : ESU → E} {k : ℕ}

lemma of_cm (cf : Cm ESU ∞ f) (k : ℕ) (p) : CmAt ESU k f p :=
  (cf p).of_le (by exact_mod_cast le_top)

lemma word_clm (L : E →L[ℝ] H) (hf : Cm ESU ∞ f) (w) :
    Ederivs w (L ∘ f) = L ∘ Ederivs w f :=
  funext fun _ => ESU.isDFrame.frDs_clm w (of_cm hf _ _) L

lemma word_add (hf : Cm ESU ∞ f) (hv : Cm ESU ∞ v) (w) :
    Ederivs w (f+v) = Ederivs w f + Ederivs w v :=
  funext fun _ => ESU.isDFrame.frDs_add w (of_cm hf _ _) (of_cm hv _ _)

namespace Flat

lemma vanishes (h : Flat k p f) : frNorm ESU ESU.frame k f p = 0 :=
  le_antisymm (frNorm_le_iff.mpr fun w hw =>
    show ‖Ederivs w f p‖ ≤ 0 by rw [h.jet w hw, norm_zero]) frNorm_nonneg

lemma make (cf : Cm ESU ∞ f) (hz : eNorm k f p ≤ 0) : Flat k p f :=
  ⟨cf, fun w hw => norm_le_zero_iff.mp (frNorm_le_iff.mp hz w hw)⟩

lemma app (h : Flat k p f) {L : ESU → E →L[ℝ] H} (hL : Cm ESU ∞ L) :
    Flat k p (fun x => L x (f x)) :=
  make (hL.clm_apply h.smooth)
    ((ESU.isDFrame.frNorm_clm_apply (of_cm hL _ _) (of_cm h.smooth _ _)).trans
      (by rw [h.vanishes, mul_zero]))

lemma post (h : Flat k p f) {ϕ : E → H} (c : ContDiff ℝ ∞ ϕ) (z : ϕ 0 = 0) :
    Flat k p (ϕ ∘ f) := by
  refine ⟨h.smooth.postcomp c, fun w hw => ?_⟩
  induction w using List.reverseRecOn with
  | nil =>
    have hp : f p = 0 := h.jet [] (by simp)
    exact (congrArg _ hp).trans z
  | append_singleton w i =>
    have flat : Flat w.length p (Ederiv i f) :=
      ⟨h.smooth.Ederiv i, fun l hl => by
        rw [← Fine.snoc]
        exact h.jet _ ((by simpa using hl : (l ++ [i]).length ≤ (w ++ [i]).length).trans hw)⟩
    have e : Ederiv i (ϕ ∘ f) = fun x => fderiv ℝ ϕ (f x) (Ederiv i f x) :=
      funext fun x => frD_postcomp _ (cm1 h.smooth x) (c.differentiable (by decide) _) i
    rw [Fine.snoc, e]
    exact (flat.app (h.smooth.postcomp (c.fderiv_right (by simp)))).jet w le_rfl

end Flat

end

lemma seamJet [StillAPI] (cm : Cm ESU ∞ g) (even : EvenJet g p) : SeamJet g p := by
  have c := cm_conn cm
  refine ⟨even.zero, ⟨cm_map keepE c, fun w hw => ?_⟩, ⟨cm_map dropP c, ?_⟩⟩
  · rw [word_clm _ c]
    exact funext fun i => Prod.ext rfl
      (Prod.ext (congrFun (even.solder w hw) i) rfl)
  intro w hw
  rw [word_clm _ c, Function.comp_apply]
  match w with
  | [] => rw [Ederivs_nil, even.zero, map_zero]
  | [j] =>
    funext i
    have low := congrFun (even.lower j) i
    exact Prod.ext (have h := congrArg Prod.fst low; h)
      (Prod.ext (congrFun (even.solder [j] (by simp)) i)
        (Prod.ext rfl (have h := congrArg Prod.snd low; h)))
  | _::_::_ => simp at hw

lemma anti_wall (p : ESU) (hz : ESU.z p = 0) : ESU.z (Optimal.anti p) = 0 := by
  change -ESU.z p = 0
  exact neg_eq_zero.mpr hz

/-- Operation producing both sides of a stitched field by the same rule. -/
def twice {E : Type} (Φ : Reel → ESU → E) (G : Bool → Reel) : Side E :=
  fun s => Φ (G s)

def both {E : Type} (Φ : Gap → E) : (Bool → Reel) → Side E :=
  twice (fun g => Φ ∘ conn g)

structure Stitching (a b : ℝ) (H : Bool → Reel) : Prop where
  rehearsal (s) : Prepared a b (H s)
  seam : Seam (Icc a b) (twice spin H)

/-- The doubled evolution, as a Dirac game. -/
def play (H : Bool → Reel) : Play where
  g i := both (gFn i ∘ keepE) H
  s := both (sFn ∘ keepE) H
  r i := both (rFn i ∘ keepE) H
  e i j := both (eFn i j ∘ keepE) H
  f := both (fFn ∘ dropP) H
  z := twice spinZ H

namespace Stitching

variable [StillAPI] {H : Bool → Reel} (h : Stitching a b H)
include h

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Φ : Gap → E}

lemma stitched {k} (L : Gap →L[ℝ] Gap)
    (jet : ∀ {g : Reel} {p}, SeamJet g p → Flat k p (L ∘ conn g))
    (off : Offset Φ) : Stitched k (Icc a b) (both (Φ ∘ L) H) := by
  refine ⟨fun s => (cm_conn (h.rehearsal s).smooth).postcomp (off.cd.comp L.contDiff),
    fun w hw s p ht hz => ?_⟩
  have van (s p) (ht : p.1 ∈ Icc a b) (hz : ESU.z p = 0) :
      dw w (both (Φ ∘ L) H) s p = 0 :=
    ((jet ((h.rehearsal s).even p ht hz)).post off.cd off.zero).jet w hw
  exact (van s p ht hz).trans (van _ (Optimal.anti p) ht (anti_wall p hz)).symm

end

lemma stitch_z : Stitched 0 (Icc a b) (play H).z := by
  refine ⟨fun s => cm_tune (h.rehearsal s).cm_spin, fun w hw s p ht hz => ?_⟩
  cases w with
  | nil => exact congrArg (fun x => osc rate p • pack x) (h.seam s p ht hz)
  | cons => simp at hw

lemma plays [GeoExterior] [RawAPI] : Plays triple (Icc a b) (play H) where
  g i := h.stitched keepE SeamJet.keepE (offset_g i)
  s := h.stitched keepE SeamJet.keepE offset_s
  r i := h.stitched keepE SeamJet.keepE (offset_r i)
  e i j := h.stitched keepE SeamJet.keepE (offset_e i j)
  f := h.stitched dropP SeamJet.dropP offset_f
  z := h.stitch_z
  herm s p _ := Fold.herm (keepE (conn (H s) p))
  symm i s p hp := Fold.symm ((h.rehearsal s).ready p hp).right i
  square i j s p hp := Fold.square ((h.rehearsal s).ready p hp).right i j
  wave s p hp :=
    let r := h.rehearsal s
    wave_tune r.cm_spin (r.ready p hp) (r.physical hp) (r.dirac hp)

end Stitching

/-! ## Spatial inversion

Use two reels, the original and its spatial inverse. Viewed
antipodally, they represent the two sheets of a doubled system.
The wall equation will identify their traces. It matters to use
inversion as *full* geometric symmetry; it acts on solution space
with no gauge condition required.
-/

open Reflection

open Action.ReflectionAPI Action.CovarianceAPI

abbrev ix := inversion.map

abbrev turnW := turnTwo turnLor

abbrev turnA := turnOne turnAlg

/-- Spatial inverse. -/
def verso (g : Reel) : Reel := fun p =>
  (ESU.I₀ p, ESU.A₀ + inversion.pull turnA (conn g) p,
    inversion.pull turnW (weyl g) p)

lemma weyl_verso (g) : weyl (verso g) = inversion.pull turnW (weyl g) := rfl

lemma conn_verso (g) : conn (verso g) = inversion.pull turnA (conn g) :=
  funext fun _ => add_sub_cancel_left ..

/-! ### Covariance of residuals -/

lemma res_curv [GeoExterior] (cm : Cm ESU ∞ (conn g)) (p) :
    (defects g p).F =
      connDiff (conn g) p + tSquare (conn g p) -
      CEFE.map₂ (insertJ (g p).I) (weyl g p) := by
  have e : (fun x => (g x).A) = (fun _ => ESU.A₀) + conn g :=
    funext fun x => (raw_a g x).symm
  apply congrArg (· - _)
  change Ed₁ (fun x => (g x).A) p + tSquare (g p).A = _
  rw [← raw_a, e, Ed₁_add cmAt_const (cm1 cm p), tSquare_add, ← add_assoc,
    connDiff, add_add_add_comm, flat_A₀, zero_add]

lemma res_high (g : Reel) (p) :
    (defects g p).G =
      highDiff₂ (weyl g) p + opWedge (conn g p) (weyl g p) := by
  change resG _ _ _ _ _ = _
  rw [← raw_a, resG,
    (plin% (gSource _)).map_zero,
    (plin% (fun x => opWedge x _)).map_add, add_zero, ← add_assoc]
  rfl

lemma through_cyc {E H : Type} [AddCommGroup E] [AddCommGroup H]
    (T : E → H) (m : ∀ x y, T (x + y) = T x + T y) (f) :
    (fun i => T (cyc f i)) = cyc (fun i j k => T (f i j k)) := by
  funext i
  fin_cases i <;> exact ((m _ _).trans (congrArg (· + _) (m _ _)))

variable [ReflectionAPI]

lemma turns_turnW : Action.Turns turnW 6 := turnTwo_turns turnLor_unit.toTurns

lemma turns_turnA : Action.Turns turnA 4 := turnOne_turns turnAlg_unit.toTurns

lemma ix_z (p) : ESU.z (ix p) = ESU.z p := by
  rw [ix, map_z, connSign, one_mul]

lemma ix_slab {I} (hp : p ∈ iSlab I) : ix p ∈ iSlab I :=
  ⟨hp.1, le_trans hp.2 (ix_z p).symm.le⟩

lemma cm_verso [GeoExterior] [StillAPI] (cm : Cm ESU ∞ g) : Cm ESU ∞ (verso g) :=
  cm_I₀.prodMk ((cm_const.add (fun _ =>
    pull_smooth le_rfl turns_turnA _ (cm_conn cm _))).prodMk (fun _ =>
      pull_smooth le_rfl turns_turnW _ (cm_weyl cm _)))

section

variable [CovarianceAPI]

lemma op_turn (q X Y) :
    opWedge (turnA q X) (turnW q Y) = turnTri turnLor q (opWedge X Y) := by
  rw [turnA, turnOne, turnW, turnTwo, turnTri]
  change w12 TAlg.op _ _ = _
  rw [w12_pull _ (by poly_fam), w12, opWedge,
    through_cyc _ (turnLor_unit.lin q).map_add]
  simp only [FormCalc.get_map (turnLor_unit.lin q), CovarianceAPI.op_turn]

lemma leg_turn (q x) :
    colegs (Height.e (turnA q x)) = turnOne turnLeg q (colegs (Height.e x)) := by
  have e (y) : Height.e y = 1 + legPart y := by vring
  have t (m) : colegs (turnSolder q m) = turnOne turnLeg q (colegs m) := by
    unfold turnSolder turnOne turnLeg
    generalize rot4 q = U
    vring
  rw [e, e, ← t, turnA, legPart_turn, turnSolder, turnSolder, mul_add, add_mul,
    mul_one, rot4_orth]

lemma wedge_turn (q x y) :
    hWedge (turnOne turnLeg q x) (turnW q y) = turnTri turnHP q (hWedge x y) := by
  have neg (u : LorAlg) (w) : (-u).act w = -u.act w := by vring
  simp only [turnOne, turnW, turnTwo, turnTri, hWedge_pull]
  simp only [hWedge, through_cyc _ (turnHP_turns.lin q).map_add,
    FormCalc.get_map (turnLor_unit.lin q), dual_turn, neg, lorAct_turn]
  rfl

omit [ReflectionAPI] in
lemma good_verso (good : RawGood (ix p) (g (ix p))) :
    RawGood p (verso g p) := by
  refine ⟨rfl, ?_⟩
  change ∀ i, Fixes p (conn (verso g) p i)
  rw [conn_verso]
  exact (fixes_turn inversion p _).mpr good.fixes

variable [GeoExterior] [StillAPI]

lemma clean_verso (cm : Cm ESU ∞ g) (good : RawGood (ix p) (g (ix p)))
    (zero : defects g (ix p) = 0) : defects (verso g) p = 0 := by
  have gd := good_verso good
  have cx : defects g (inversion.map p) = 0 := zero
  have eq : (g (inversion.map p)).I = _ := good.infEq
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change par (ESU.I₀ p) (verso g p).A (Ed ESU.I₀ p) = 0
    have v : tAct (conn (verso g) p) (ESU.I₀ p) = 0 := funext gd.fixes
    rw [← raw_a, par, (plin% (fun x => tAct x _)).map_add, v, add_zero]
    exact par_I₀ p
  · change (defects _ _).F = 0
    rw [res_curv (cm_conn (cm_verso cm)), gd.infEq, conn_verso, weyl_verso,
      connDiff_reflect _ (cm1 (cm_conn cm) _)]
    let L := (turnTwo_turns turnAlg_unit.toTurns).lin p.2
    simp only [Reflection.pull, turnA, turnW, tSquare_turn, insertJ_two_turn inversion,
      connSign, one_smul]
    rw [← eq, ← L.map_add, ← L.map_sub, ← res_curv (cm_conn cm), cx]
    exact L.map_zero
  · change (defects _ _).G = 0
    rw [res_high, weyl_verso, conn_verso, highDiff₂_reflect _ (cm1 (cm_weyl cm) _)]
    let L := (turnTri_turns turnLor_unit.toTurns).lin p.2
    simp only [Reflection.pull, op_turn, ← L.map_add, ← res_high, cx]
    exact L.map_zero
  · have e (f q) : (defects f q).H =
        hWedge (colegs (Height.e (conn f q))) (weyl f q) := by
      rw [defects_H, raw_e]; rfl
    change (defects _ _).H = 0
    rw [e, conn_verso, weyl_verso, Reflection.pull, Reflection.pull, leg_turn, wedge_turn, ← e, cx]
    exact ((turnTri_turns turnHP_turns).lin _).map_zero

end

/-! ### The trace fixes the Weyl tensor

At unit solder, the wall-tangential components suffice on the full
Weyl subspace: they see the normal component of the self-dual vector
through two spatial legs, and tangential components through the time leg.
-/

def arcs (x : Two LorAlg) : Two LorAlg :=
  Sweep.diagonal (fun i => x.2 i - (x.1 i).dual)

def ClearWedge (x : Two LorAlg) :=
  hWedge (colegs (Height.e 0)) x = 0

omit [ReflectionAPI] in
lemma ClearWedge.shape {x} (h : ClearWedge x) : Sweep.diagonal x.2 = x := by
  rw [ClearWedge, e_zero] at h
  vring_mod [h]

section

variable [GeoExterior] [EdgeAPI]

omit [ReflectionAPI] in
lemma ClearWedge.take {x} (h : ClearWedge x) (hz : ESU.z p = 0) :
    arcs (pull₂ (tangent p) x) = x := by
  have e (n : V 3) (u : dot n n = 1) (v) :
      arcs (pull₂ (Parity.plane (Parity.normal4 n)) (Sweep.diagonal v)) =
        Sweep.diagonal v := by vring_mod [u]
  rw [← h.shape, EdgeAPI.tangent_eq hz, ← Parity.normal4_tail (adapted hz)]
  exact e _ (adapted hz).unit _

variable [CovarianceAPI]

omit [GeoExterior] [EdgeAPI] in
lemma ClearWedge.turned {x} (h : ClearWedge x) (q) : ClearWedge (turnW q x) := by
  have z := (turns_turnA.lin q).map_zero
  rw [ClearWedge, ← z, leg_turn, wedge_turn, h]
  exact ((turnTri_turns turnHP_turns).lin q).map_zero

lemma ClearWedge.fixed {x} (h : ClearWedge x) (hz : ESU.z p = 0) (t : traceTwo p x) :
    turnW p.2 x = x := by
  rw [← (h.turned _).take hz, turnW, ← t]
  exact h.take hz

/-- On the empty Weyl subspace, the wall trace condition gives *full*
fixedness under reflection. -/
public theorem turnW_fixed (hz : ESU.z p = 0) {x : Two LorAlg}
    (h : hWedge flatLegs x = 0) (t : traceTwo p x) :
    turnTwo turnLor p.2 x = x := by
  refine ClearWedge.fixed ?_ hz t
  rw [ClearWedge, e_zero]
  exact h

omit [GeoExterior] [EdgeAPI] [CovarianceAPI] in
lemma ix_wall (hz : ESU.z p = 0) : ix p = Optimal.anti p := by
  have e : -p.2⁻¹ = p.2 := congrArg Prod.snd (fixed hz)
  refine Prod.ext rfl ?_
  change p.2⁻¹ = -p.2
  conv_rhs => rw [← e]
  apply Subtype.ext
  exact (neg_neg _).symm

namespace Prepared

variable (h : Prepared a b g)
include h

lemma weyl_wall (ht : p.1 ∈ Icc a b) (hz : ESU.z p = 0) :
    turnW p.2 (weyl g (ix p)) = weyl g (ix p) := by
  have hp : ix p ∈ iSlab (Icc a b) := ix_slab ⟨ht, hz.ge⟩
  have z := (ix_z p).trans hz
  have w : ClearWedge (weyl g (ix p)) := by
    rw [ClearWedge, ← (h.even _ hp.1 z).zero]
    exact h.wedge hp
  exact (congrArg (turnW p.2) (w.fixed z (h.trace hp.1 z)).symm).trans
    (turns_turnW.inv inversion p.2 _)

omit [GeoExterior] [EdgeAPI] [CovarianceAPI] in
lemma conn_wall (ht : p.1 ∈ Icc a b) (hz : ESU.z p = 0) :
    conn (verso g) p = 0 := by
  rw [conn_verso]
  change turnA p.2 (conn g (ix p)) = _
  rw [(h.even (ix p) ht ((ix_z p).trans hz)).zero]
  exact (turns_turnA.lin _).map_zero

lemma spin_wall (ht : p.1 ∈ Icc a b) (hz : ESU.z p = 0) :
    spin (verso g) p = spin g (Optimal.anti p) := by
  rw [spin, spin, h.conn_wall ht hz, (h.even (Optimal.anti p) ht (anti_wall p hz)).zero,
    ← ix_wall hz]
  exact congrArg _ (h.weyl_wall ht hz)

lemma edge_wall (ht : p.1 ∈ Icc a b) (hz : ESU.z p = 0) :
    RawEdge p (verso g p - still p) := by
  have w := h.weyl_wall ht hz
  constructor
  · change pull₁ _ (conn (verso g) p) = 0
    rw [h.conn_wall ht hz]
    exact (plin% (pull₁ (E := TAlg) _)).map_zero
  · change traceTwo p (turnW p.2 (weyl g (ix p)) - 0)
    rw [w, sub_zero]
    exact congrArg (pull₂ (tangent p)) w.symm

lemma verso_live [StillAPI] : Live a b (verso g) where
  smooth := cm_verso h.smooth
  good _ hp := good_verso (h.good _ (ix_slab hp))
  actual _ hp :=
    clean_verso h.smooth (h.good _ (ix_slab hp)) (h.actual _ (ix_slab hp))
  wall _ := h.edge_wall

end Prepared

end

/-! ### Inverting normalized jets -/

namespace Flat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {f : ESU → E}

lemma pre (h : Flat k (ix p) f) : Flat k p (f ∘ ix) := by
  have cr := map_smooth inversion
  refine make (h.smooth.comp cr) ((ESU.isDFrame.frNorm_comp ESU.isDFrame
    ((cr p).of_le (by exact_mod_cast le_top)) (of_cm h.smooth _ _)).trans ?_)
  rw [h.vanishes, mul_zero]

variable [FiniteDimensional ℝ E]

lemma turn (h : Flat k (ix p) f) {T : S3 → E → E} {d}
    (t : Action.Turns T d) :
    Flat k p (inversion.pull T f) :=
  h.pre.app (L := fun x => Energy.linear _ (t.lin x.2)) fun x =>
    cmAt_of_apply_CLM fun v => (t.smooth v).comp (cd_snd S3.reg) x

end Flat

omit [ReflectionAPI] in
lemma keepE_turnA (q x) : keepE (turnA q x) = turnA q (keepE x) := by
  rw [turnA, turnOne, turnOne, keepE_pull]
  refine congrArg _ (funext fun i => ?_)
  change keepEOne (turnAlg q (x i)) = turnAlg q (keepEOne (x i))
  unfold turnAlg turnLor
  generalize rot4 q = U, rotT q = V
  vring

omit [ReflectionAPI] in
lemma dropP_turnA (q x) : dropP (turnA q x) = turnA q (dropP x) := by
  rw [turnA, turnOne, turnOne, dropP_pull]
  refine congrArg _ (funext fun i => ?_)
  change dropPOne (turnAlg q (x i)) = turnAlg q (dropPOne (x i))
  unfold turnAlg turnLor
  generalize rot4 q = U, rotT q = V
  vring

lemma jet_verso (h : SeamJet g (ix p)) : SeamJet (verso g) p := by
  constructor
  · rw [conn_verso]
    change turnA p.2 (conn g (ix p)) = 0
    rw [h.zero]
    exact (turns_turnA.lin _).map_zero
  · rw [conn_verso]
    exact (show keepE ∘ inversion.pull turnA (conn g) =
      inversion.pull turnA (keepE ∘ conn g) from funext fun _ => keepE_turnA ..).symm ▸
        h.keepE.turn turns_turnA
  · rw [conn_verso]
    exact (show dropP ∘ inversion.pull turnA (conn g) =
      inversion.pull turnA (dropP ∘ conn g) from funext fun _ => dropP_turnA ..).symm ▸
        h.dropP.turn turns_turnA

/-- The two sheets. -/
def pages (g : Reel) : Bool → Reel
  | false => g
  | true => verso g

variable [GeoExterior] [CovarianceAPI] [EdgeAPI] [StillAPI]

lemma stitching (h : Prepared a b g)
    (r : ∀ p ∈ iSlab (Icc a b), Ready (conn (verso g) p)) :
    Stitching a b (pages g) := by
  constructor
  · rintro (_|_)
    · exact h
    · exact ⟨h.verso_live, h.lt, r,
        fun p ht hz => jet_verso (h.even (ix p) ht ((ix_z p).trans hz))⟩
  · rintro (_|_) p ht hz
    · have e : Optimal.anti (Optimal.anti p) = p := Prod.ext rfl (Subtype.ext (neg_neg _))
      exact ((h.spin_wall (p := Optimal.anti p) ht (anti_wall p hz)).trans
        (congrArg (spin g) e)).symm
    · exact h.spin_wall ht hz

end

open Action.Energy

/-!
# Paying for the doubled evolution

We prove persistence of small curvature in `TideAPI`, assuming the
Dirac estimate and wall-gauge normalization.

* Reduce to smooth normalized reels solving Dirac on a closed interval.
* Control full Sobolev costs on unit boxes by *temporal* derivatives
  and empty Dirac error, for spin fields satisfying the wall condition.
* Empty Dirac and linearized reconstruction errors are quadratic.
  Hence we can also pass from temporal parity costs (one order down)
  to full Sobolev parity costs for curvature.
* Transfer through normalization, recover gauge-variable parity
  by the turning property, and transfer back. Thus Dirac coefficient
  parity comes as required, closing the gate.

No endpoint extension arguments are needed here: the estimates eat a
fixed amount of space at each end of a long interval.
-/

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {t ε r : Hy ℝ} {σ : Strength} {j k d : ℕ}

/-! ## Trading temporal costs for full Sobolev costs -/

/-- Cost on a unit box. -/
abbrev Tab (σ : Strength) (t : Hy ℝ) := Cost (E := E) σ (unit t)

/-- Temporal costs. -/
def Tick (σ : Strength) (t : Hy ℝ) (k : ℕ) (u : Hy (ESU → E)) (r : Hy ℝ) :=
  ∀ j ≤ k, Tab σ t 0 (Ederivs (dt j) u) r

variable {u : Hy (ESU → E)}

lemma tick (h : Tab σ t k u r) : Tick σ t k u r :=
  fun j hj => h.eds _ (by simpa [dt])

lemma Tick.base (h : Tick σ t k u r) : Tab σ t 0 u r := h 0 (Nat.zero_le _)

lemma Tick.map (h : Tick σ t k u r) (L : E →L[ℝ] F) : Tick σ t k (L ∘ u) r :=
  fun j hj => ((h j hj).clm L).congr (Ev.mono h.base.sm fun c => (word_clm L c _).symm)

section

variable {v : Hy (ESU → Fiber)} {s : ℂ}

lemma twist_zero (hs : s.re = 0) (h : Tab σ t 0 v r) :
    Tab σ t 0 (twist s v) r := by
  refine h.of_le (Ev.mono h.sm fun c => cm_twist c s) (Ev.mono h.sm ?_)
  intro _ c
  rw [Box.fee, Box.fee, dNorm_zero, dNorm_zero,
    ← lpNorm_norm (cm_twist c s).continuous.aestronglyMeasurable,
    ← lpNorm_norm c.continuous.aestronglyMeasurable]
  simp [twist, norm_smul, osc_norm hs]

open List (Sublist)

lemma twist_word (hs : s.re = 0) (w)
    (h : ∀ w', Sublist w' w → Tab σ t 0 (Ederivs w' v) r) :
    Tab σ t 0 (Ederivs w (twist s v)) r := by
  induction w using List.reverseRecOn generalizing v with
  | nil => exact twist_zero hs (h [] (by simp))
  | append_singleton w i ih =>
    have cv : Smooth v := (h [] (by simp)).sm
    let L : Fiber →L[ℝ] Fiber :=
      (if i = 0 then s else 0) • ContinuousLinearMap.id ℝ _
    have top := ih (v := Ederiv i v) fun w' sub =>
      (h (w' ++ [i]) (sub.append_right _)).congr (Ev.of_forall (Fine.snoc ..))
    have low := ih (v := v) fun _ sub => h _ (sub.trans (List.sublist_append_left ..))
    refine (top.add (low.clm L)).congr (Ev.mono cv ?_)
    intro _ c
    have a := cm_twist (c.Ederiv i) s
    have b := cm_twist c s
    rw [Fine.snoc, ← word_clm _ b]
    refine (word_add a (cm_map L b) w).symm.trans ?_
    exact congrArg _ (funext (ed_twist c s i)).symm

lemma tick_twist (hs : s.re = 0) (h : Tick σ t k v r) : Tick σ t k (twist s v) r := by
  intro j hj
  refine twist_word hs _ fun w sub => ?_
  obtain ⟨l,hl,rfl⟩ := List.sublist_replicate_iff.mp sub
  exact h l (hl.trans hj)

lemma tab_twist (hs : s.re = 0) (h : Tab σ t k v r) : Tab σ t k (twist s v) r :=
  .of_eds (Ev.mono h.sm fun c => cm_twist c s) fun _ hw =>
    twist_word hs _ fun _ sub => h.eds _ (by simpa using sub.length_le.trans hw)

end

variable {z : Hy (ESU → Spin)}

lemma tune_tab (h : Tab σ t k z r) : Tab σ t k (tune z) r :=
  tab_twist rate_re (h.clm pack.toContinuousLinearMap)

lemma tick_untune (h : Tick σ t k (tune z) r) : Tick σ t k z r :=
  let g := (tick_twist (s := -rate) (by simp [rate_re]) h).map pack.symm.toContinuousLinearMap
  fun j hj => (g j hj).congr (Ev.of_forall (congrArg _ (tune_undo _)))

/-- Empty Dirac defect. -/
def miss (u : ESU → Spin) (p : ESU) :=
  (∑ i, letter 0 i (Ederiv i u p)) - lower 0 (u p)

lemma miss_add {u v : ESU → Spin} (cu : Cm ESU ∞ u) (cv : Cm ESU ∞ v) :
    miss (u+v) = miss u + miss v := by
  funext p
  have e (i) : Ederiv i (u+v) p = Ederiv i u p + Ederiv i v p := ed_add cu cv i p
  simp only [miss, Pi.add_apply, e, map_add, Finset.sum_add_distrib]
  abel

lemma ed_ahead (u : ESU → E) (i p) :
    Ederiv i (u ∘ ahead) p = Ederiv i u (ahead p) :=
  Ederiv_shift Real.pi ..

lemma miss_ahead (u) : miss (u ∘ ahead) = miss u ∘ ahead := by
  funext p
  simp only [miss, ed_ahead u, Function.comp_apply]

lemma cm_miss {u : ESU → Spin} (cu : Cm ESU ∞ u) : Cm ESU ∞ (miss u) :=
  (Cm.sum fun _ _ => cm_map _ (cu.Ederiv _)).sub (cm_map (lower 0) cu)

def Reflects (p : ESU) (s : Spin) := s 0 = 0 ∧ Wall p s

lemma Reflects.add {p x y} (hx : Reflects p x) (hy : Reflects p y) :
    Reflects p (x+y) :=
  ⟨by rw [Pi.add_apply, hx.1, hy.1, zero_add],
    fun hz => by rw [map_add, hx.2 hz, hy.2 hz]⟩

def Reflected (t : Hy ℝ) (z : Hy (ESU → Spin)) :=
  Ev (∀ p ∈ (unit t).S, Reflects p (z p))

lemma Reflected.add {z' : Hy (ESU → Spin)} (h : Reflected t z) (h' : Reflected t z') :
    Reflected t (z+z') := Ev.mono (h.and h') fun hx p hp => (hx.1 p hp).add (hx.2 p hp)

lemma Reflected.ahead (h : Reflected (t+Real.pi) z) :
    Reflected t (z ∘ ahead) := by
  refine Ev.mono h fun hx p hp => hx (Optimal.ahead p) ⟨?_, hp.2⟩
  rcases hp with ⟨⟨l,r⟩,_⟩
  constructor <;> dsimp [unit, Optimal.ahead] at * <;> rlinear [l,r]

lemma empty_fee (x : ℝ) (k) (f : ESU → E) :
    Height.cost k (Icc x x) f = 0 := by
  have m : iSlabVol (Icc x x) = 0 := by
    rw [iSlabVol, Measure.restrict_eq_zero]
    change (volume.prod area3) (Icc x x ×ˢ north) = 0
    rw [Measure.prod_prod]
    simp
  rw [Height.cost, m]
  simp [dNorm]

section

variable [System] [API]

lemma control (x : ℝ) (k) : Control k 0 x (x+1) 0 :=
  ⟨by rlinear, cm_const, fun _ _ => by simpa using API.band_pos.le,
    by simp [Height.cost, dNorm, Ederivs, frDs_zero]⟩

variable [Plus]

/-- Uniform empty Dirac estimate: recover full cost using temporal costs, reflecting
wall condition and equation error one order lower. Applied to both the main field
and the (two-page) parity sum. -/
lemma tab_back (hz : Reflected t z) (tick : Tick σ t k z r)
    (error : Tab σ t (k-1) (miss z) r) : Tab σ t k z r := by
  induction k with
  | zero => exact tick.base
  | succ k ih =>
    have low := ih (fun j hj => tick j (hj.trans k.le_succ)) (error.down (by omega))
    have flux : Tab σ t k (Height.dir 0 z) r := by
      refine (error.add (low.clm (lower 0))).congr (Ev.of_forall ?_)
      intro; funext p
      simp [miss, Height.dir, Plus.chosen.sym_eq]
    obtain ⟨C,_,estimate⟩ := API.spatial (k := k+12) (by omega) 0
    let n := (unit t)
    let R : Hy ℝ := n.fee 0 (Ederivs (dt (k+1)) z) + n.fee k z + n.fee k (Height.dir 0 z)
    have rhs : σ.rel R r := ((tick _ le_rfl).fee.add low.fee).add flux.fee
    refine ⟨low.sm, rhs.pre (Bound.trans (y := C*R) (.of_le (n.nn ..) ?_) (by ugrow []))⟩
    filter_upwards [hz, low.sm] with i h hi
    have le := estimate k (by omega) (control (t : ℝ) _) hi _ le_rfl (by rlinear)
      (by rw [Plus.chosen.pec_eq]; exact h)
    rw [empty_fee, add_zero] at le
    exact le

end

/-! ## Estimates independent of gauge recovery -/

structure Scale (d : ℕ) (ε : Hy ℝ) : Prop where
  high : 1000 ≤ d
  pos : Ev (0 < (ε : ℝ))
  tiny : ε ≺ 1

lemma Scale.nz (s : Scale d ε) : Ev ((ε : ℝ) ≠ 0) := Ev.mono s.pos fun h => h.ne'

lemma Scale.earn (s : Scale d ε) : ε ^ 2 ≺ ε := by ugrow [s.pos, s.tiny]

/-- Real-spin field on one box; estimates at the scale; reconstruction and wall condition. -/
structure Piece (d : ℕ) (ε t : Hy ℝ) (g : Hy Reel) : Prop where
  scale : Scale d ε
  c : Tab .big t (d+1) (conn g) ε
  w : Tab .big t d (weyl g) ε
  back : Reflected t (spin g)
  read : Ev (EqOn (fun p => read (conn g p) (spin g p)) (weyl g) (unit t).S)
  dir : Ev (∀ p ∈ (unit t).S, RealDirac (conn g p) (spin g p) (Ed (spin g) p))

/-- Linearized reconstruction error. -/
def slip (g : Reel) := weyl g - read 0 ∘ spin g

/-- Centered difference. -/
def dev (Φ : Gap → E) (a) := Φ a - Φ 0

def topSym (i : Fin 4) (a) := letter a i

lemma cd_topSym (i) : ContDiff ℝ ∞ (topSym i) :=
  (contDiff_apply _ _ i).comp smooth_letter

lemma miss_eq {u : ESU → Spin} {p a} (h : RealDirac a (u p) (Ed u p)) :
    miss u p = dev lower a (u p) - ∑ i, dev (topSym i) a (Ed u p i) := by
  simp only [miss, dev, topSym, sub_apply, Finset.sum_sub_distrib]
  rw [h]
  change (∑ i, letter 0 i (Ed u p i)) - _ = _
  abel

variable {g g' : Hy Reel}

namespace Piece

variable [RM.LocalPWAPI] (h : Piece d ε t g)
include h

lemma offset [FiniteDimensional ℝ E] {Φ : Gap → E} (off : Offset Φ) :
    Tab .big t (d+1) (Φ ∘ conn g) ε :=
  h.c.comp unit_wide (by have := h.scale.high; omega) h.scale.tiny.bound off.cd off.zero

variable [System] [API]

lemma second [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {L : Gap → E →L[ℝ] F} (cd : ContDiff ℝ ∞ L) {j} (hj : j ≤ d)
    (v : Tab σ t j u ε) :
    Tab σ t j (fun p => dev L (conn g p) (u p)) (ε^2) :=
  ((h.offset (Φ := dev L) ⟨cd.sub contDiff_const, sub_self _⟩).act v unit_wide
    (by have := h.scale.high; omega) (by omega)).pay (by simp only [sq]; exact Bound.rfl)

lemma spin_of (w : Tab σ t d (weyl g) ε) : Tab σ t d (spin g) ε := by
  have diff := h.second cd_put le_rfl w
  refine ((diff.pay h.scale.earn.bound).add (w.clm (put 0))).congr (Ev.of_forall ?_)
  intro; funext p
  simp [dev, spin]

lemma spins : Tab .big t d (spin g) ε := h.spin_of h.w

lemma tuned : Tab .big t d (spinZ g) ε := tune_tab h.spins

lemma first (w : Tab .little t d (weyl g) ε) : Tick .little t d (spinZ g) ε :=
  tick (tune_tab (h.spin_of w))

lemma slips : Tab .big t d (slip g) (ε^2) := by
  refine (h.second cd_read le_rfl h.spins).eqOn (h.w.sm.sub (h.spins.clm (Fold.read 0)).sm)
    (Ev.mono h.read ?_)
  intro _ eq p hp
  simp only [dev, slip, sub_apply, Pi.sub_apply, Function.comp_apply, eq hp]

lemma error : Tab .big t (d-1) (miss (spin g)) (ε^2) := by
  have hj := Nat.sub_le d 1
  have cost : Tab .big t (d-1)
      (fun p => ∑ i, dev (topSym i) (conn g p) (Ederiv i (spin g) p)) (ε^2) :=
    Cost.sum _ fun i => h.second (cd_topSym i) hj (h.spins.eds [i] (by
      simpa using (show d-1+1 ≤ d by have := h.scale.high; omega)))
  refine ((h.second cd_lower hj (h.spins.down hj)).sub cost).eqOn
    (Ev.mono h.spins.sm cm_miss) (Ev.mono h.dir ?_)
  exact fun eq _ hp => (miss_eq (eq _ hp)).symm

lemma last [Plus] (time : Tick .little t d (spinZ g) ε) :
    Tab .little t d (weyl g) ε := by
  have s := tab_back h.back (tick_untune time) (h.error.save h.scale.earn.little)
  exact ((h.slips.save h.scale.earn.little).add (s.clm (Fold.read 0))).congr
    (Ev.of_forall (sub_add_cancel ..))

end Piece

open Reflection Action.ReflectionAPI

/-! ### Parity costs -/

def ParityConn (d : ℕ) (ε t : Hy ℝ) (g g' : Hy Reel) :=
  Tab .big t d (conn g + conn g' ∘ ahead) (ε^2)

/-- Temporal defect test. -/
def ParityTime (d : ℕ) (ε t : Hy ℝ) (g g' : Hy Reel) :=
  Tick .big t (d-1) (spinZ g + spinZ g' ∘ ahead) (ε^2)

namespace Piece

variable [RM.LocalPWAPI] [System] [API]
  (h : Piece d ε t g) (h' : Piece d ε (t+Real.pi) g')

include h h'

lemma odd_coeff [FiniteDimensional ℝ E] (ans : ParityConn d ε t g g')
    {Φ : Gap → E} (off : Offset Φ) :
    Tab .big t d (Φ ∘ conn g + (Φ ∘ conn g') ∘ ahead) (ε^2) :=
  (h.c.down d.le_succ).odd_comp (h'.c.down d.le_succ).ahead ans unit_wide
    (by have := h.scale.high; omega) h.scale.tiny.bound off.cd off.zero

variable [Plus] (testTime : ParityTime d ε t g g')
include testTime

lemma odd_spin :
    Tab .big t (d-1) (spin g + spin g' ∘ ahead) (ε^2) := by
  refine tab_back (h.back.add h'.back.ahead) (tick_untune ?_) ?_
  · exact fun j hj => (testTime j hj).congr (Ev.of_forall (congrArg _ (tune_turn _ _).symm))
  · refine ((h.error.add h'.error.ahead).down (Nat.sub_le _ _)).congr
      (Ev.mono (h.spins.sm.and h'.spins.ahead.sm) ?_)
    intro i cs
    rw [miss_add cs.1 cs.2, miss_ahead]

lemma odd_spinZ :
    Tab .big t (d-1) (spinZ g + spinZ g' ∘ ahead) (ε^2) :=
  (tune_tab (h.odd_spin h' testTime)).congr (Ev.of_forall (tune_turn ..))

lemma odd_weyl :
    Tab .big t (d-1) (weyl g + weyl g' ∘ ahead) (ε^2) := by
  have slip := (h.slips.add h'.slips.ahead).down (Nat.sub_le d 1)
  refine (slip.add ((h.odd_spin h' testTime).clm (Fold.read 0))).congr (Ev.of_forall ?_)
  intro; funext p
  simp only [Fold.slip, Function.comp_apply, Pi.add_apply, Pi.sub_apply, map_add]
  abel

end Piece

/-! ### The two-sheet game -/

def Duo (d : ℕ) (ε t : Hy ℝ) (g : Hy Reel) :=
  ∀ s, Piece d ε t (pages g s)

/-- Weak parity test on temporal derivatives. -/
def GateTest (d : ℕ) (ε t : Hy ℝ) (g : Hy Reel) :=
  ∀ j < d, Pay 0 t (ε^2) (time j (Δ (play (pages g)).z))

lemma Offset.pre {Φ : Gap → E} (off : Offset Φ) (L : Gap →L[ℝ] Gap) :
    Offset (Φ ∘ L) :=
  ⟨off.cd.comp L.contDiff, by rw [Function.comp_apply, map_zero, off.zero]⟩

local instance : FiniteDimensional ℝ Endo := FiniteDimensional.trans ℝ ℂ Endo

namespace Duo

variable [RM.LocalPWAPI] (h : Duo d ε t g)
include h

lemma pay [FiniteDimensional ℝ E] {Φ : Gap → E} (off : Offset Φ) :
    Pay (d+1) t ε (both Φ (pages g)) :=
  fun s => ((h s).offset off).ample

variable [System] [API]

lemma gentle : Gentle d t ε (play (pages g)) := by
  constructor <;> simp only [play]
  · exact fun i => h.pay ((offset_g i).pre keepE)
  · exact h.pay (offset_s.pre keepE)
  · exact fun i => h.pay ((offset_r i).pre keepE)
  · exact fun i j => h.pay ((offset_e i j).pre keepE)
  · exact h.pay (offset_f.pre dropP)
  · exact fun s => (h s).tuned.ample

lemma first [ReflectionAPI] (left : Optimal.cost d t (weyl g) ≺ ε) :
    Small d t ε (play (pages g)).z := by
  intro j hj s
  have low : Tab .little t d (weyl g) ε := ⟨(h false).w.sm, left.little⟩
  have low' : Tab .little t d (weyl (pages g s)) ε := by
    cases s
    · exact low
    · exact low.pull turns_turnW
  exact ((h s).first low' j hj).small.strict (h s).scale.nz

lemma last [Plus] (right : Small d t ε (play (pages g)).z) : Optimal.cost d t (weyl g) ≺ ε :=
  ((h false).last fun j hj => ⟨(h false).tuned.sm.eds _, (right j hj false).little⟩).small.strict
    (h false).scale.nz

variable (h' : Duo d ε (t+Real.pi) g)

include h'

/-- Obtain temporal defect test on each page. -/
lemma testTime (test : GateTest d ε t g) (s) : ParityTime d ε t (pages g s) (pages g (!s)) := by
  intro j hj
  have hd := (h s).scale.high
  exact ⟨((h s).tuned.sm.add (h' (!s)).tuned.ahead.sm).eds _, test j (by omega) s⟩

lemma delta [Plus] (test : GateTest d ε t g) :
    Tab .big t (d-1) (Δweyl g) (ε^2) :=
  (h false).odd_weyl (h' true) (h.testTime h' test false)

lemma flip [FiniteDimensional ℝ E]
    (ans : ∀ s, ParityConn d ε t (pages g s) (pages g (!s))) {Φ : Gap → E} (off : Offset Φ) :
    Pay d t (ε^2) (Δ (both Φ (pages g))) :=
  fun s => ((h s).odd_coeff (h' (!s)) (ans s) off).ample

lemma turns [Plus] (test : GateTest d ε t g)
    (ans : ∀ s, ParityConn d ε t (pages g s) (pages g (!s))) :
    TurnsOver d t ε (play (pages g)) := by
  constructor <;> simp only [play]
  · exact fun i => h.flip h' ans ((offset_g i).pre keepE)
  · exact h.flip h' ans (offset_s.pre keepE)
  · exact h.flip h' ans (offset_f.pre dropP)
  · exact fun s => ((h s).odd_spinZ (h' (!s)) (h.testTime h' test s)).ample

end Duo

lemma delta_cost (g t) (d) :
    Optimal.cost d t (conn g + conn (verso g) ∘ ahead) = Optimal.cost d t (Δconn g) := by
  rw [conn_verso]
  rfl

variable [ReflectionAPI]

lemma reverse (g) :
    inversion.pull turnA (conn g + conn (verso g) ∘ ahead) =
      conn (verso g) + conn g ∘ ahead := by
  rw [conn_verso]
  funext p
  refine ((turns_turnA.lin p.2).map_add _ _).trans (congrArg₂ (· + ·) rfl ?_)
  exact congrFun (ReflectionAPI.pull_inv turns_turnA inversion (conn g ∘ ahead)) p

lemma parity_conn
    (h : Duo d ε t g) (h' : Duo d ε (t+Real.pi) g)
    (delta : Optimal.cost d t (Δconn g) ≲ ε^2) (s) :
    ParityConn d ε t (pages g s) (pages g (!s)) := by
  have top : Tab .big t d (conn g + conn (verso g) ∘ ahead) (ε^2) := by
    refine ⟨(h false).c.sm.add (h' true).c.ahead.sm,
      Bound.trans (.of_ev_eq (Ev.of_forall (delta_cost ..))) delta⟩
  cases s
  · exact top
  · exact (top.pull turns_turnA).congr (Ev.of_forall (reverse _))

/-! ## Persistence in a normalized reel -/

/-- Data for the long evolution lemma, including parity recovery hypothesis. -/
structure StageReady (d : ℕ) (ε a b : Hy ℝ) (g : Hy Reel) : Prop extends Scale d ε where
  wide : Ev ((a : ℝ) + 20000 ≤ b)
  duration : (b-a) * ε^2 ≺ 1
  live : Ev (Live a b g)
  even : Ev (∀ p : ESU, p.1 ∈ Icc a b → ESU.z p = 0 → EvenJet g p)
  cool : Cool d ε a b g
  parity :
    (∀ t : Hy ℝ, Ev (Fits (a+100) (b-100) t) →
      Tab .big t (d-1) (Δweyl g) (ε^2)) →
    ∀ t : Hy ℝ, Ev (Fits (a+1000) (b-1000) t) →
      Optimal.cost d t (Δconn g) ≲ ε^2

variable [StillAPI] [RM.LocalPWAPI] {a b : Hy ℝ}

namespace StageReady

variable (h : StageReady d ε a b g)
include h

omit [RM.LocalPWAPI] in
lemma c (fit : Ev (Fits a b t)) (s) :
    Tab .big t (d+1) (conn (pages g s)) ε := by
  have top : Tab .big t (d+1) (conn g) ε :=
    ⟨Ev.mono h.live fun l => cm_conn l.smooth, h.cool.connection t fit⟩
  cases s
  · exact top
  · exact (top.pull turns_turnA).congr (Ev.of_forall (conn_verso _).symm)

omit [RM.LocalPWAPI] in
lemma w (fit : Ev (Fits a b t)) (s) :
    Tab .big t d (weyl (pages g s)) ε := by
  have top : Tab .big t d (weyl g) ε :=
    ⟨Ev.mono h.live fun l => cm_weyl l.smooth, h.cool.curvature t fit⟩
  cases s
  · exact top
  · exact top.pull turns_turnW

lemma ready (s) : Ev (∀ p ∈ iSlab (Icc a b), Ready (conn (pages g s) p)) := by
  obtain ⟨δ,hδ,ok⟩ := Metric.eventually_nhds_iff.mp ready_zero
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  let t : Hy ℝ := min (p : ESU).1 (b-1)
  have loc : Ev (Fits a b t ∧ p ∈ (unit t).S) := by
    filter_upwards [hp, h.wide] with i hi len
    refine ⟨?_, ?_, hi.2⟩ <;>
      dsimp [t, unit, Box.I] <;> rlinear (expand := [Fits, Slab]) [hi.1, len]
  obtain ⟨R,hr,cap⟩ := (h.c (Ev.mono loc And.left) s).cap unit_wide
    (by have := h.high; omega)
  have lt : Ev (R < δ) := by ugrow [hr, hδ, h.tiny]
  filter_upwards [cap, loc, lt] with i hcap hl hlt
  apply ok
  rw [dist_zero_right]
  exact (hcap _ hl.2).trans_lt hlt

variable [GeoExterior] [EdgeAPI] [CovarianceAPI]

lemma double : Ev (Stitching a b (pages g)) := by
  filter_upwards [h.live, h.wide, h.even, h.ready false, h.ready true] with i l len e rt rv
  exact stitching ⟨l, by rlinear [len], rt,
    fun p ht hz => seamJet l.smooth (e p ht hz)⟩ rv

variable [Adapter.RawAPI]

lemma duo (fit : Ev (Fits a b t)) : Duo d ε t g := by
  intro s
  refine ⟨h.toScale, h.c fit s, h.w fit s, ?_, ?_, ?_⟩
  · exact Ev.mono (h.double.and fit) fun hf p hp =>
      ⟨spin_aux .., (hf.1.rehearsal s).mirror ⟨hf.2.sub hp.1, hp.2⟩⟩
  · exact Ev.mono (h.double.and fit) fun hf _ hp =>
      (hf.1.rehearsal s).reading ⟨hf.2.sub hp.1, hp.2⟩
  · exact Ev.mono (h.double.and fit) fun hf _ hp =>
      (hf.1.rehearsal s).dirac ⟨hf.2.sub hp.1, hp.2⟩

lemma duet (fit : Ev (Fits (a+100) (b-100) t)) :
    Duo d ε t g ∧ Duo d ε (t+Real.pi) g := by
  constructor
  · exact h.duo (Ev.mono fit fun hx => by rlinear (expand := [Fits]) [hx])
  · exact h.duo (Ev.mono fit fun hx => by
      rlinear (expand := [Fits]) [hx, Real.pi_pos, Real.pi_le_four])

variable [System] [API] [Plus]

lemma setup : Setup triple d ε a b (play (pages g)) where
  high := h.high
  pos := h.pos
  tiny := h.tiny
  wide := h.wide
  duration := h.duration
  plays := Ev.mono h.double fun r => r.plays
  gentle _ fit := (h.duo fit).gentle
  gate test t fit := by
    have fit' : Ev (Fits (a+100) (b-100) t) :=
      Ev.mono fit fun hx => by rlinear (expand := [Fits]) [hx]
    obtain ⟨i,j⟩ := h.duet fit'
    refine i.turns j (test t fit') (parity_conn i j (h.parity (fun s hs => ?_) t fit))
    exact (h.duet hs).1.delta (h.duet hs).2 (test s hs)

lemma persist [ArenaAPI] (left : Thin d ε a (a+5000) g) :
    Thin d ε (a+5000) (b-5000) g := by
  intro t fit
  have top : Ev (Fits a b t) := Ev.mono fit fun hx => by rlinear (expand := [Fits]) [hx]
  refine (h.duo top).last (ArenaAPI.keep h.setup (fun s hs => ?_) t fit)
  have w : Ev (Fits a b s) := Ev.mono (hs.and h.wide) fun hx => by
    rlinear (expand := [Fits]) [hx]
  exact (h.duo w).first (left s hs)

end StageReady

/-! ## Normalization -/

structure Normalization (d : ℕ) (ε a b : Hy ℝ) (g g' : Hy Reel) : Prop
    extends Scale d ε, Trim d ε a b g g' where
  wide : Ev ((a : ℝ) + 30000 ≤ b)
  duration : (b-a) * ε^2 ≺ 1
  turnsBase : Turns d ε a b g
  liveBase : Ev (Live a b g)

namespace Normalization

variable (h : Normalization d ε a b g g')
include h

omit [ReflectionAPI] [RM.LocalPWAPI] in
lemma near (fit : Ev (Fits (a+100) (b-100) t)) :
    Tab .big t (d-1) (weyl g' - weyl g) (ε^2) :=
  ⟨Ev.mono (h.live.and h.liveBase) fun i => (cm_weyl i.1.smooth).sub (cm_weyl i.2.smooth),
    h.close t fit⟩

omit [RM.LocalPWAPI] in
lemma transfer (fit : Ev (Fits (a+200) (b-200) t))
    (delta : Tab .big t (d-1) (Δweyl g') (ε^2)) :
    Optimal.cost (d-1) t (Δweyl g) ≲ ε^2 := by
  have first : Ev (Fits (a+100) (b-100) t) :=
    Ev.mono fit fun hx => by rlinear (expand := [Fits]) [hx]
  have next : Ev (Fits (a+100) (b-100) (t+Real.pi)) :=
    Ev.mono fit fun hx => by rlinear (expand := [Fits]) [hx, Real.pi_pos, Real.pi_le_four]
  have now := delta.sub ((h.near first).add ((h.near next).around turns_turnW))
  suffices Tab .big t (d-1) (Δweyl g) (ε^2) from this.ample
  refine now.congr (Ev.of_forall ?_)
  intro; funext p
  simp only [Δweyl, Pi.add_apply, Pi.sub_apply, Reflection.pull, Function.comp_apply]
  rw [(turns_turnW.lin _).map_sub]
  unfold turnW
  abel

omit [RM.LocalPWAPI] in
lemma normalized : StageReady d ε (a+200) (b-200) g' where
  toScale := h.toScale
  wide := Ev.mono h.wide fun hx => by rlinear [hx]
  duration :=
    (Bound.of_le (Ev.mono h.wide fun hx => mul_nonneg (by rlinear [hx]) (sq_nonneg _))
      (Ev.of_forall (mul_le_mul_of_nonneg_right (by rlinear) (sq_nonneg _)))).trans_strict
        h.duration
  live := Ev.mono h.live fun l => l.mono (by rlinear) (by rlinear)
  even := Ev.mono h.even fun e p hp => e p (by rlinear [hp])
  cool := h.cool.mono (Ev.of_forall (by intro; rlinear)) (Ev.of_forall (by intro; rlinear))
  parity test t fit := by
    refine h.turns ?_ fun s hs => h.turnsBase s ?_ fun u hu => h.transfer ?_ (test u ?_)
    · exact Ev.mono fit fun hx => by rlinear (expand := [Fits]) [hx]
    · exact Ev.mono (fit.and hs) fun hx => by rlinear (expand := [Fits]) [hx]
    · exact Ev.mono ((fit.and hs).and hu) fun hx => by rlinear (expand := [Fits]) [hx]
    · exact Ev.mono ((fit.and hs).and hu) fun hx => by rlinear (expand := [Fits]) [hx]

omit [RM.LocalPWAPI] [ReflectionAPI] [StillAPI] in
lemma left (l : Thin d ε a (a+10000) g) :
    Thin d ε (a+200) (a+200+5000) g' := by
  intro t fit
  refine h.thin ?_ fun s hs => l s ?_
  · exact Ev.mono (fit.and h.wide) fun hx => by rlinear (expand := [Fits]) [hx]
  · exact Ev.mono (fit.and hs) fun hx => by rlinear (expand := [Fits]) [hx]

omit [RM.LocalPWAPI] [ReflectionAPI] [StillAPI] in
lemma right (r : Thin d ε (a+200+5000) (b-200-5000) g') :
    Thin d ε (a+10000) (b-10000) g := by
  intro t fit
  refine h.untrim ?_ fun s hs => r s ?_
  · exact Ev.mono fit fun hx => by rlinear (expand := [Fits]) [hx]
  · exact Ev.mono (fit.and hs) fun hx => by rlinear (expand := [Fits]) [hx]

end Normalization

public theorem tide [GeoExterior] [EdgeAPI] [CovarianceAPI] [Adapter.RawAPI]
    [System] [API] [Plus] [SilkAPI] [ArenaAPI] : TideAPI where
  long := by
    intro d hd ε a b g pos tiny width len live cool turn left
    obtain ⟨_,tr⟩ := SilkAPI.trim hd pos tiny width live cool
    have h : Normalization _ _ _ _ _ _ := ⟨⟨hd,pos,tiny⟩, tr, width, len, turn, live⟩
    exact h.right (h.normalized.persist (h.left left))

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Optimal.Fold.tide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Fold
