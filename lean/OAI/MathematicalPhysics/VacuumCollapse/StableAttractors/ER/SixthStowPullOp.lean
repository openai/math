module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings
import Mathlib.Analysis.Calculus.Deriv.Abs -- internal
import Mathlib.MeasureTheory.Function.Jacobian -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra

-- internal

/-!
# More pullback operations

* Pulling the sensor test along a diffeomorphism.
* Pullbacks through echo maps.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

open scoped Accelerate FastAdditive
set_option autoImplicit false

open Set Filter Topology MeasureTheory

/-! ## Sensors -/

variable {φ : VecF} {k : ℕ∞} {x : X 4}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Dual sensor pullback. `P x` takes pulled components to old components. -/
@[expose] def pullSensor (φ : VecF) (P : X 4 → (ι → ℝ) → ι → ℝ)
    (s : X 4 → ι → ℝ) (x : X 4) (i : ι) : ℝ :=
  |(jac φ x).det| * ∑ j, s (φ x) j * P x (Pi.single i 1) j

end

@[expose] def pullTenSensor (φ : VecF) : TenF → TenF :=
  pullSensor φ (fun x => pullSym (jac φ x).inv)

variable {E F : Type}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {P : X 4 → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}

lemma pullSensor_apply (φ : VecF) (x : X 4) (v : ι → ℝ) (s : X 4 → ι → ℝ) :
    ∑ i, pullSensor φ (fun y => P y) s x i * v i =
      |(jac φ x).det| * ∑ j, s (φ x) j * P x v j := /-impl-/ by
  have hv : P x v = ∑ i, v i • P x (Pi.single i 1) := by
    simp_rw [← map_smul, ← map_sum]
    congr 1
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [hv, pullSensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ac_rfl

lemma read_pullSensor (hd : Differentiable ℝ φ) (hb : Function.Bijective φ)
    {c : Channel ι E} {d : Channel ι F}
    (hs : d.sensor = pullSensor φ (fun y => P y) c.sensor)
    {u v : X 4 → ι → ℝ}
    (hu : ∀ x, φ x ∈ tsupport c.sensor → P x (v x) = u (φ x)) :
    d.read v = c.read u := /-impl-/ by
  let f := fun y => ∑ i, c.sensor y i * u y i
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt) hb.injective.injOn f
  rw [image_univ, hb.surjective.range_eq, setIntegral_univ, setIntegral_univ] at h
  change _ = ∫ y, f y
  rw [h]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [f]
  rw [hs, pullSensor_apply, fderiv_det_eq, smul_eq_mul]
  by_cases hx : φ x ∈ tsupport c.sensor
  · rw [hu x hx]
  · simp [image_eq_zero_of_notMem_tsupport hx]

lemma cAt_pullSensor {P : X 4 → (ι → ℝ) → ι → ℝ} {s : X 4 → ι → ℝ}
    (hφ : CAt (k + 1) φ x) (hj : (jac φ x).det ≠ 0)
    (hP : ∀ c, CAt k (fun y => P y c) x)
    (hs : CAt k s (φ x)) :
    CAt k (pullSensor φ P s) x := /-impl-/
  CAt.pi_iff.mpr fun _ =>
    (ContDiffAt.abs (jac_reg hφ).det hj).mul (ContDiffAt.sum fun j _ =>
      (CAt.pi_iff.mp (hs.chain (hφ.lower le_self_add)) j).mul (CAt.pi_iff.mp (hP _) j))

end

lemma cAt_pullTenSensor {s : TenF} (hφ : CAt (k + 1) φ x) (hj : (jac φ x).det ≠ 0)
    (hs : CAt k s (φ x)) :
    CAt k (pullTenSensor φ s) x := /-impl-/
  cAt_pullSensor hφ hj (fun c => by
    simp only [pullSym_apply]
    exact (CAt.pull (g := fun _ => unpack c) contDiffAt_const ((jac_reg hφ).matInv hj)).pack) hs

lemma read_pullTenSensor (hd : Differentiable ℝ φ) (hb : Function.Bijective φ)
    (hj : ∀ x, (jac φ x).det ≠ 0)
    {c : Channel IdS E} {d : Channel IdS F}
    (hs : d.sensor = pullTenSensor φ c.sensor)
    {u v : TenF}
    (hu : ∀ x, φ x ∈ tsupport c.sensor → v x = pullTen φ u x) :
    d.read v = c.read u := /-impl-/ by
  apply read_pullSensor (P := fun x => pullSym (jac φ x).inv) hd hb hs
  intro x hx
  rw [hu x hx]
  rw [pullTen_eq, pullSym_inv (hj x)]

/-! ## Echo equivariance -/

section
open Extensions
variable {a b : ℝ}
  (he : ∀ y, φ (y + X.cons a 0) = φ y + X.cons b 0)
include he

lemma jac_echo (x : X 4) :
    jac φ (x + X.cons a 0) = jac φ x := /-impl-/
  jac_of_shift he x

lemma hes_echo (x : X 4) :
    hes4 φ (x + X.cons a 0) = hes4 φ x := /-impl-/ by
  funext i j
  have hp : Function.Periodic (pd j φ) (X.cons a 0) := by
    intro y; rw [pd, pd, fderiv_of_shift he]
  exact hp.pd i x

lemma shift_pullCov (u : VecF) :
    shift a (pullCov φ u) = pullCov φ (shift b u) := /-impl-/ by
  funext x
  simp only [shift, pullCov, jac_echo he, he]

lemma shift_pullVec (u : VecF) :
    shift a (pullVec φ u) = pullVec φ (shift b u) := /-impl-/ by
  funext x
  simp only [shift, pullVec, jac_echo he, he]

lemma shift_pullTen (u : TenF) :
    shift a (pullTen φ u) = pullTen φ (shift b u) := /-impl-/ by
  funext x
  simp only [shift, pullTen_eq, jac_echo he, he]

lemma shift_pullConn (u : ConnF) :
    shift a (pullConn φ u) = pullConn φ (shift b u) := /-impl-/ by
  funext x k
  simp only [shift, pullConn, jac_echo he, hes_echo he, he]

lemma shift_pullAux (u : AuxF) :
    shift a (pullAux φ u) = pullAux φ (shift b u) := /-impl-/ by
  ext x j
  cases j with
  | z i => exact congrFun (congrFun (shift_pullCov he (Raw.z ∘ u)) x) i
  | conn k i => exact congrFun (congrFun (congrFun (shift_pullConn he (Raw.conn ∘ u)) x) k) i
  | T i => exact congrFun (congrFun (shift_pullVec he (Raw.T ∘ u)) x) i
  | b i => exact congrFun (congrFun (shift_pullCov he (Raw.b ∘ u)) x) i

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
