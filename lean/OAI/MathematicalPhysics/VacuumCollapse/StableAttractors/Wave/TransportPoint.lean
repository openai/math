module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- end internal

/-!
# Hamiltonian ray equations and transport, infinitesimally

[V] A5 and variants for beam/WKB uses.

The full phase velocity `hamVec` has time component normalized to one;
we also give the force before normalization. `liftCov` inserts the
time and its dual frequency, mapping reduced to full phase space.
We relate the amplitude generator `gen` to the subprincipal drift
before time normalization (`waveDrift`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

open CAt.Extensions
open scoped TensRing

open Ray (Phase event)
open scoped Matrix.Norms.Elementwise

variable {ι : Type}

section
variable (q : X 4 → WP) (x ζ : X 4)

/-- Vertical component for Hamiltonian `ℓ(ζ,ζ)/2`. -/
def force4 : X 4 := fun i => -(ellDer q i x).bil ζ ζ / 2

/-- Hamiltonian velocity, parametrized by time. -/
def hamVec : Phase 4 :=
  let v := (q x).ell.mv ζ
  (v 0)⁻¹ • (v, force4 q x ζ)

/-- Reduced-to-full phase space lift. -/
def liftCov (e : Bool) (t : ℝ) (z : Phase 3) : Phase 4 :=
  let p := event t z
  (p, cov (q p) e z.2)

/-- Full quadratic symbol (twice the Hamiltonian). -/
def fullQuadratic (q : X 4 → WP) (p : Phase 4) := (q p.1).ell.bil p.2 p.2

end

/-- Subprincipal transport before time normalization, for an operator
`G : ∂∂ − b·∂ + potential`. -/
def waveDrift [DecidableEq ι] (G : X 4 → Mat 4) (x : X 4)
    (b : Fin 4 → Matrix ι ι ℝ) (ζ : X 4) : Matrix ι ι ℝ :=
  (2:ℝ)⁻¹ • (((∑ i, (pd i G x).mv ζ i) : ℝ) • (1 : Matrix ι ι ℝ)
    + ∑ i, ζ i • b i)

/-! ## Regularity of the Hamiltonian -/

section
open Extensions
variable {q : X 4 → WP} {x ζ : X 4} {k : ℕ∞}
variable {t : ℝ} {z : Phase 3}

theorem cAt_ham (hq : CAt k q (event t z)) (hz : 0 < (q (event t z)).quad z.2) (e : Bool) :
    CAt k (Function.uncurry (ham q e)) (t, z) := /-impl-/ by
  have h := (Ray.event_reg t z).lower (show k ≤ _ from le_top)
  exact ((h.thenPost hq).prodMk contDiffAt_snd.snd).thenPost ((cAt_root hz e).lower le_top)

theorem cAt_hamil (hq : CAt (k+1) q (event t z)) (hz : 0 < (q (event t z)).quad z.2)
    (e : Bool) :
    CAt k (fun u : ℝ × Phase 3 => Ray.hamil (ham q e u.1) u.2) (t, z) := /-impl-/ by
  have hp := cAt_ham hq hz e
  have hd (i) := hp.pd_snd i le_rfl
  exact ((CAt.pi_iff.mpr fun i => hd (.inr i)).prodMk
    (CAt.pi_iff.mpr fun i => (hd (.inl i)).neg) : _)

theorem cAt_liftCov (hq : CAt k q (event t z)) (hz : 0 < (q (event t z)).quad z.2) (e : Bool) :
    CAt k (Function.uncurry (liftCov q e)) (t, z) := /-impl-/ by
  exact ((Ray.event_reg t z).lower le_top).prodMk
    ((cAt_ham hq hz e).neg.xcons contDiffAt_snd.snd)

/-! ## Full phase space -/

theorem hamVec_time (hv : (q x).ell.mv ζ 0 ≠ 0) : (hamVec q x ζ).1 0 = 1 := /-impl-/
  inv_mul_cancel₀ hv

-- begin internal

/-- Component form. -/
private theorem fderiv_X {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X 4 → E) (x v : X 4) :
    fderiv ℝ f x v = ∑ i, v i • pd i f x :=
  fderiv_eq_sum f x v

private theorem diff_ell (hq : DifferentiableAt ℝ q x) :
    DifferentiableAt ℝ (fun y => (q y).ell) x :=
  hq.thenPost ((WP.cAt_ell _).diff le_top)

private theorem diff_mv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Mat 4} {v : E → X 4} {y : E} (hA : DifferentiableAt ℝ A y)
    (hv : DifferentiableAt ℝ v y) :
    DifferentiableAt ℝ (fun p => (A p).mv (v p)) y :=
  (hA.prodMk hv).thenPost (Mat.smooth_mv.differentiable (by simp) _)

open PathEst

/-- Speed variation along the Hamiltonian vector. -/
private theorem move_speed (hq : DifferentiableAt ℝ q x) :
    Moves (fun p : Phase 4 => (q p.1).ell.mv p.2 0) (x, ζ) (hamVec q x ζ)
      ((q x).ell.mv ζ 0) (speedDer q x ζ) := by
  have i := Moves.id (x, ζ) (hamVec q x ζ)
  have e := i.fst.trans (.of_diff (diff_ell hq))
  refine ((moves_mv e i.snd).apply 0).change rfl ?_
  rw [fderiv_X]
  unfold hamVec force4 speedDer ellDer
  simp only [Prod.smul_fst, Prod.smul_snd, Mat.mv, Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
  tens_ring

private theorem move_quadratic (hq : DifferentiableAt ℝ q x) (hg : (q x).Good)
    (hv : (q x).ell.mv ζ 0 ≠ 0) (u : Phase 4) :
    Moves (fullQuadratic q) (x, ζ) u (fullQuadratic q (x, ζ))
      (2 * (q x).ell.mv ζ 0 * Ray.omega u (hamVec q x ζ)) := by
  have i := Moves.id (x, ζ) u
  have e := i.fst.trans (.of_diff (diff_ell hq))
  refine (moves_bil e i.snd i.snd).change rfl ?_
  rw [fderiv_X]
  rw [mul_assoc, ← Ray.omega_smul_R, hamVec, smul_inv_smul₀ hv]
  simp only [Ray.omega, Ray.taut, dotProduct, Mat.mv, force4, Mat.bil, Finset.sum_apply,
    Pi.smul_apply, ellDer]
  tens_ring [hg.ell_symm]

-- end internal

/-- The time velocity differentiates to the explicit formula in `gen`. -/
theorem fderiv_speed (hq : DifferentiableAt ℝ q x) :
    fderiv ℝ (fun p : Phase 4 => (q p.1).ell.mv p.2 0) (x, ζ) (hamVec q x ζ) =
      speedDer q x ζ := /-impl-/
  (move_speed hq).velocity

theorem diff_fullQuadratic (hq : DifferentiableAt ℝ q x) :
    DifferentiableAt ℝ (fullQuadratic q) (x, ζ) := /-impl-/ by
  have i := Moves.id (x, ζ) 0
  exact (moves_bil (i.fst.trans (.of_diff (diff_ell hq))) i.snd i.snd).diff

/-- Hamiltonian vector via the symplectic pairing. -/
theorem fderiv_fullQuadratic (hq : DifferentiableAt ℝ q x) (hg : (q x).Good)
    (hv : (q x).ell.mv ζ 0 ≠ 0) (u : Phase 4) :
    fderiv ℝ (fullQuadratic q) (x, ζ) u =
      2 * (q x).ell.mv ζ 0 * Ray.omega u (hamVec q x ζ) := /-impl-/
  (move_quadratic hq hg hv u).velocity

/-! ## Relation to the two reduced Hamiltonian fields -/

variable (hq : DifferentiableAt ℝ q (event t z)) (hg : (q (event t z)).Good) (hz : z.2 ≠ 0)
include hq hg hz

-- begin internal

open _root_.Filter Topology _root_.Function

omit hg hz in
private theorem diff_pack :
    DifferentiableAt ℝ (fun u : ℝ × Phase 3 => (q (event u.1 u.2), u.2.2)) (t, z) :=
  ((((Ray.event_reg t z).diff le_top).thenPost hq).prodMk differentiableAt_snd.snd : _)

private theorem diff_ham (e : Bool) :
    DifferentiableAt ℝ (uncurry (ham q e)) (t, z) :=
  (diff_pack hq).thenPost ((cAt_root (hg.2 _ hz) e).diff le_top)

private theorem lift_moves (e : Bool) (w : ℝ × Phase 3) :
    Moves (uncurry (liftCov q e)) (t, z) w (liftCov q e t z)
      (event w.1 w.2, X.cons (-(fderiv ℝ (uncurry (ham q e)) (t, z) w)) w.2.2) := by
  have i := Moves.id (t, z) w
  exact ((i.fst.cons i.snd.fst).pair
    ((Moves.of_diff (diff_ham hq hg hz e)).neg.cons i.snd.snd) : _)

/-- Tangents to the characteristic graph are symplectically orthogonal
to the Hamiltonian vector. Solve this for dh. -/
private theorem ham_graph (e : Bool) (w : ℝ × Phase 3) :
    let V := hamVec q (event t z) (liftCov q e t z).2
    fderiv ℝ (uncurry (ham q e)) (t, z) w =
      Ray.omega w.2 (V.1.tail, V.2.tail) - V.2 0 * w.1 := by
  intro V
  have he : (fun u => fullQuadratic q (uncurry (liftCov q e) u)) =ᶠ[𝓝 (t, z)] fun _ => 0 := by
    have d := (diff_pack hq).continuousAt.thenPost WP.continuous_quad.continuousAt
    filter_upwards [d.eventually (lt_mem_nhds (hg.2 _ hz))]
      with u hu using WP.null_ell (le_of_lt hu) e

  have hv := hg.speed_ne e hz
  have ht : V.1 0 = 1 := hamVec_time hv
  have hm := lift_moves hq hg hz e w
  have h0 := (hm.trans (move_quadratic hq hg hv _)).eq (.const _ _ _) he
  have h1 : Ray.omega _ V = 0 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero hv)
  unfold Ray.omega Ray.taut at h1 ⊢
  rw [X.dot_tail _ V.1, X.dot_tail V.2, ht] at h1
  simp only [event, X.cons_zero, X.tail_cons] at h1
  linear_combination -h1

-- end internal

/-- Reduced to full phase space velocity. -/
theorem hamil_eq (e : Bool) :
    let p := liftCov q e t z
    let v := hamVec q p.1 p.2
    Ray.hamil (ham q e t) z = (v.1.tail, v.2.tail) := /-impl-/ by
  intro p V
  apply Ray.omega_ext
  intro w
  rw [Ray.omega_hamil]
  exact (fderiv_right (diff_ham hq hg hz e) w).trans
    (by simpa only [mul_zero, sub_zero] using! ham_graph hq hg hz e (0, w))

-- begin internal

private theorem cons_hamil (e : Bool) :
    X.cons 1 (Ray.hamil (ham q e t) z).1 =
      (hamVec q (event t z) (liftCov q e t z).2).1 := by
  rw [hamil_eq hq hg hz]
  exact X.ext_tail (hamVec_time (hg.speed_ne e hz)).symm rfl

private theorem lift_ray (e : Bool) :
    Moves (uncurry (liftCov q e)) (t, z) (1, Ray.hamil (ham q e t) z)
      (liftCov q e t z) (hamVec q (event t z) (liftCov q e t z).2) := by
  refine (lift_moves hq hg hz e _).change rfl ?_
  rw [ham_graph hq hg hz]
  refine Prod.ext (cons_hamil hq hg hz e) ?_
  let V := hamVec q (event t z) (liftCov q e t z).2
  rw [hamil_eq hq hg hz]
  change X.cons (-(Ray.omega (V.1.tail, V.2.tail) (V.1.tail, V.2.tail) - V.2 0 * 1)) V.2.tail = V.2
  rw [Ray.omega_self, mul_one, zero_sub, neg_neg, X.cons_tail]

-- end internal

theorem hamil_lightlike (e : Bool) :
    Lightlike (q (event t z)).metric dtCov (X.cons 1 (Ray.hamil (ham q e t) z).1) := /-impl-/ by
  rw [cons_hamil hq hg hz]
  exact hg.lightlike e hz

/-- The reduced ray lifts to a ray in full phase space. -/
theorem fderiv_liftCov (e : Bool) :
    fderiv ℝ (Function.uncurry (liftCov q e)) (t, z)
      (1, Ray.hamil (ham q e t) z) =
      hamVec q (event t z) (liftCov q e t z).2 := /-impl-/
  (lift_ray hq hg hz e).velocity

end

/-! ## Generator -/

/-- Covariance under multiplying operator by a scalar. -/
theorem waveDrift_smul [DecidableEq ι] {G : X 4 → Mat 4} {x : X 4}
    (hG : DifferentiableAt ℝ G x) {a : X 4 → ℝ} (ha : DifferentiableAt ℝ a x)
    (b : Fin 4 → Matrix ι ι ℝ) (ζ : X 4) :
    waveDrift (fun y => a y • G y) x (a x • b) ζ =
      a x • waveDrift G x b ζ +
        (fderiv ℝ a x ((G x).mv ζ) / 2) • (1 : Matrix ι ι ℝ) := /-impl-/ by
  ext r s
  simp only [waveDrift, pd_smul _ ha hG, Mat.add_mv, Mat.smul_mv, Pi.add_apply, Pi.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, fderiv_X]
  tens_ring

variable [DecidableEq ι] {L : LinearEq ι} {x ζ : X 4} {k : ℕ∞}

/-- Drift to generator. -/
theorem gen_eq (hv : (L.prin x).ell.mv ζ 0 ≠ 0) :
    ((L.prin x).ell.mv ζ 0) • gen L x ζ =
      waveDrift (fun y => (L.prin y).ell) x (L x).b ζ -
        (speedDer L.prin x ζ / 2) • (1 : Matrix ι ι ℝ) := /-impl-/ by
  ext i j
  unfold LinearEq.prin at hv
  simp only [gen, waveDrift, ellDer, LinearEq.prin, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, mul_inv_rev]
  tens_ring [mul_inv_cancel₀ hv]

theorem gen_smul (L : LinearEq ι) (x ζ : X 4) {c : ℝ} (hc : c ≠ 0) :
    gen L x (c • ζ) = gen L x ζ := /-impl-/ by
  have h : speedDer L.prin x (c • ζ) = c * speedDer L.prin x ζ := by
    simp only [speedDer, Mat.mv_smul, Mat.bil_smul_left, Mat.bil_smul_right, Pi.smul_apply,
      smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
    tens_ring [mul_inv_cancel₀ hc]
  ext i j
  simp only [gen, h, Mat.mv_smul, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, mul_inv_rev]
  tens_ring [mul_inv_cancel₀ hc]

section
variable [Fintype ι]

theorem cAt_gen (hL : CAt k L x) (hp : CAt (k+1) L.prin x)
    (hv : (L.prin x).ell.mv ζ 0 ≠ 0) :
    CAt k (Function.uncurry (gen L)) (x, ζ) := /-impl-/ by
  have he : CAt (k+1) (fun y => (L.prin y).ell) x := hp.thenPost ((WP.cAt_ell _).lower le_top)
  have hf : CAt k Prod.fst (x, ζ) := contDiffAt_fst
  have hell : CAt k (fun p => (L.prin p.1).ell) (x, ζ) := hf.thenPost (he.lower le_self_add)
  have hd (i) : CAt k (fun p => ellDer L.prin i p.1) (x, ζ) := hf.thenPost (he.pd i le_rfl)
  have h : CAt k Prod.snd (x, ζ) := contDiffAt_snd
  have hm := CAt.pi_iff.mp (hell.mv h)
  have hd' i := CAt.pi_iff.mp ((hd i).mv h)
  have hb (i : Fin 4) : CAt k (fun p : Phase 4 => (L p.1).b i) (x, ζ) :=
    (contDiffAt_pi.mp (hf.thenPost hL).snd (some i) : _)

  have hs : CAt k (Function.uncurry (speedDer L.prin)) (x, ζ) :=
    ContDiffAt.fun_div (ContDiffAt.sum fun i _ =>
      ((hm i).mul (hd' i 0)).sub (((hell.entry 0 i).mul ((hd i).bil h h)).div_const _))
      (hm 0) hv
  exact (((CAt.const (2:ℝ)).mul (hm 0)).fun_inv (mul_ne_zero two_ne_zero hv)).smul
    ((((ContDiffAt.sum fun i _ => hd' i i).sub hs).smul contDiffAt_const).add
      (ContDiffAt.sum fun i _ => (CAt.pi_iff.mp h i).smul (hb i)))

theorem cAt_bmat {t : ℝ} {z : Phase 3} (hL : CAt k L (event t z))
    (hp : CAt (k+1) L.prin (event t z))
    (hz : 0 < (L.prin (event t z)).quad z.2) (e : Bool) :
    CAt k (Function.uncurry (bmat L e)) (t, z) := /-impl-/ by
  have hv : (L.prin (event t z)).ell.mv (liftCov L.prin e t z).2 0 ≠ 0 := by
    change (L.prin (event t z)).ell.mv (cov _ _ _) 0 ≠ 0
    rw [WP.speed]
    exact mul_ne_zero (by cases e <;> simp [sign]) (Real.sqrt_pos.2 hz).ne'
  exact (cAt_liftCov (hp.lower le_self_add) hz e).thenPost (cAt_gen hL hp hv)

end

open Filter

/-! ## WKB -/

section

/-- Phase gradient (`gradCov`). -/
def phaseCov (φ : X 4 → ℝ) (y : X 4) : X 4 := fun i => pd i φ y

/-- Base velocity on the phase-gradient graph. -/
def phaseVel (q : X 4 → WP) (φ : X 4 → ℝ) (y : X 4) : X 4 :=
  let v := (q y).ell.mv (phaseCov φ y)
  (v 0)⁻¹ • v

def divSpace (v : X 4 → X 4) (x : X 4) : ℝ :=
  ∑ i : Fin 3, pd i.succ v x i.succ

-- begin internal

open Topology

private theorem diff_phaseCov {φ : X 4 → ℝ} (hφ : CAt 2 φ x) :
    DifferentiableAt ℝ (phaseCov φ) x :=
  differentiableAt_pi.mpr fun i => (hφ.pd i (l := 1) le_rfl).diff1

private theorem pd_phaseCov {φ : X 4 → ℝ} (hφ : CAt 2 φ x) (i j) :
    pd i (phaseCov φ) x j = pds [i, j] φ x :=
  (pd_apply i (diff_phaseCov hφ) j).symm

private def divAll (v : X 4 → X 4) (x : X 4) := ∑ i, pd i v x i

private theorem divAll_space {v : X 4 → X 4} (hv : DifferentiableAt ℝ v x)
    (hv0 : ∀ᶠ y in 𝓝 x, v y 0 = 1) :
    divAll v x = divSpace v x := by
  have he : (fun y => v y 0) =ᶠ[𝓝 x] fun _ => 1 := hv0
  rw [divAll, Fin.sum_univ_succ, ← pd_apply _ hv, pd_congr _ he, pd_const, zero_add]
  rfl

private theorem divAll_mv {q : X 4 → WP} {v : X 4 → X 4}
    (hq : DifferentiableAt ℝ q x) (hv : DifferentiableAt ℝ v x) :
    divAll (fun y => (q y).ell.mv (v y)) x =
      (∑ i, (ellDer q i x).mv (v x) i) + ∑ i, ∑ j, (q x).ell i j * pd i v x j := by
  simp only [divAll, pd_mv _ (diff_ell hq) hv, Pi.add_apply, Finset.sum_add_distrib]
  rfl

private theorem divAll_vel {v V : X 4 → X 4}
    (hv : DifferentiableAt ℝ v x) (hV : DifferentiableAt ℝ V x)
    (hnt : v x 0 ≠ 0) (he : ∀ y, V y = (v y 0)⁻¹ • v y) :
    divAll v x = fderiv ℝ (fun y => v y 0) x (V x) + v x 0 * divAll V x := by
  have h0 := differentiableAt_pi.mp hv 0
  have he' : v =ᶠ[𝓝 x] fun y => v y 0 • V y := by
    filter_upwards [h0.continuousAt.eventually_ne hnt] with y hy
    rw [he, smul_inv_smul₀ hy]
  have hd i := (pd_congr i he').trans (pd_smul i h0 hV)
  simp only [divAll, hd, Pi.add_apply, Pi.smul_apply, fderiv_X]
  tens_ring

-- end internal

theorem phaseVel_diff {q : X 4 → WP} {φ : X 4 → ℝ}
    (hq : DifferentiableAt ℝ q x) (hφ : CAt 2 φ x)
    (hv : (q x).ell.mv (phaseCov φ x) 0 ≠ 0) :
    DifferentiableAt ℝ (phaseVel q φ) x ∧
      ∀ᶠ y in nhds x, phaseVel q φ y 0 = 1 := /-impl-/ by
  have h := diff_mv (diff_ell hq) (diff_phaseCov hφ)
  have h0 := differentiableAt_pi.mp h 0
  refine ⟨((h0.inv hv).smul h : _), ?_⟩
  filter_upwards [h0.continuousAt.eventually_ne hv] with _ hy using inv_mul_cancel₀ hy

/-- The (base velocity)-derivative of the phase covector obeys the Hamilton equation. -/
theorem phaseCov_vel {q : X 4 → WP} {φ : X 4 → ℝ}
    (hq : DifferentiableAt ℝ q x) (hg : (q x).Good) (hφ : CAt 2 φ x)
    (he : fderiv ℝ (fun y => (q y).ell.bil (phaseCov φ y) (phaseCov φ y)) x = 0) :
    fderiv ℝ (phaseCov φ) x (phaseVel q φ x) = (hamVec q x (phaseCov φ x)).2 := /-impl-/ by
  unfold phaseVel
  rw [map_smul]
  suffices fderiv ℝ (phaseCov φ) x ((q x).ell.mv (phaseCov φ x)) =
      force4 q x (phaseCov φ x) by rw [this]; rfl
  funext i
  have hc := diff_phaseCov hφ
  have hs (i j) : pds [i, j] φ x = pds [j, i] φ x := pd_comm i j hφ
  have h := pd_bil i (diff_ell hq) hc hc
  rw [pd, he, zero_apply, hg.ell_symm.bil (phaseCov φ x) (pd i (phaseCov φ) x),
    Mat.bil_eq_dot _ (pd i (phaseCov φ) x)] at h
  simp only [dotProduct, pd_phaseCov hφ] at h
  simp only [force4, ellDer, fderiv_X, Finset.sum_apply, Pi.smul_apply, pd_phaseCov hφ]
  tens_ring [hs, h]

/-- The generator transports displacement as spatial half-density. -/
theorem wkb_identity {φ : X 4 → ℝ} (hq : DifferentiableAt ℝ L.prin x)
    (hg : (L.prin x).Good) (hφ : CAt 2 φ x)
    (he : fderiv ℝ (fun y => (L.prin y).ell.bil (phaseCov φ y) (phaseCov φ y)) x = 0)
    (hv : (L.prin x).ell.mv (phaseCov φ x) 0 ≠ 0) :
    (∑ i, ∑ j, (L.prin x).ell i j * pds [i, j] φ x) • (1 : Matrix ι ι ℝ) -
        (∑ i, pd i φ x • (L x).b i) =
      ((L.prin x).ell.mv (phaseCov φ x) 0) •
        (divSpace (phaseVel L.prin φ) x • (1 : Matrix ι ι ℝ) -
          (2:ℝ) • gen L x (phaseCov φ x)) := /-impl-/ by
  have hc := diff_phaseCov hφ
  obtain ⟨hV, hV0⟩ := phaseVel_diff hq hφ hv
  have hd := divAll_vel (diff_mv (diff_ell hq) hc) hV hv (fun _ => rfl)

  -- Derivative of speed in divAll_vel is along the lifted vector.
  have h : fderiv ℝ (fun y => (L.prin y).ell.mv (phaseCov φ y) 0) x (phaseVel L.prin φ x) =
      speedDer L.prin x (phaseCov φ x) := by
    have hh := (Moves.of_diff hc).change rfl (phaseCov_vel hq hg hφ he)
    exact (((Moves.id x _).pair hh).trans (move_speed hq)).velocity
  rw [h, divAll_mv hq hc, divAll_space hV hV0] at hd
  simp only [pd_phaseCov hφ, ellDer] at hd

  rw [smul_sub, smul_comm _ (2:ℝ), gen_eq hv, waveDrift]
  unfold phaseCov at hd ⊢
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  tens_ring [hd]

/-! ## Divergence under a map -/

-- begin internal

section Log
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → ℝ} {y : E}

private def logD (a : E → ℝ) (y v : E) : ℝ :=
  fderiv ℝ (fun u => Real.log (a u)) y v

private theorem logD_eq (ha : DifferentiableAt ℝ a y) (hne : a y ≠ 0) (v : E) :
    logD a y v = (a y)⁻¹ * fderiv ℝ a y v :=
  DFunLike.congr_fun (ha.hasFDerivAt.log hne).fderiv v

private theorem logD_div (ha : DifferentiableAt ℝ a y) (ha0 : a y ≠ 0)
    (hb : DifferentiableAt ℝ b y) (hb0 : b y ≠ 0) (v : E) :
    logD (fun u => a u / b u) y v = logD a y v - logD b y v := by
  have e : (fun u => Real.log (a u / b u)) =ᶠ[𝓝 y] fun u => Real.log (a u) - Real.log (b u) := by
    filter_upwards [ha.continuousAt.eventually_ne ha0, hb.continuousAt.eventually_ne hb0]
      with _ h k using Real.log_div h k
  unfold logD
  rw [e.fderiv_eq, fderiv_fun_sub (ha.log ha0) (hb.log hb0)]
  rfl

end Log

private theorem djac {F : X 4 → X 4} (hF : CAt 2 F x) :
    DifferentiableAt ℝ (jac F) x :=
  (jac_reg (k := 1) hF).diff1

private theorem ddet {F : X 4 → X 4} (hF : CAt 2 F x) :
    DifferentiableAt ℝ (fun u => (jac F u).det) x :=
  (djac hF).thenPost (Mat.smooth_det.differentiable (by simp) _)

/-- `div X + X log det(dF) = a·div Y + X log a` when dF(X)=a·Y. -/
private theorem div_map {F U V : X 4 → X 4} {a : X 4 → ℝ}
    (hF : CAt 2 F x) (hd : (jac F x).det ≠ 0)
    (ha : DifferentiableAt ℝ a x) (ha0 : a x ≠ 0)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V (F x))
    (he : (fun y => (jac F y).mv (U y)) =ᶠ[𝓝 x] fun y => a y • V (F y)) :
    divAll U x + logD (fun y => (jac F y).det) x (U x) =
      a x * divAll V (F x) + logD a x (U x) := by
  have hF' := hF.diff (by decide)
  have hj := djac hF
  have hs (i j k) : pd i (jac F) x j k = pd k (jac F) x j i := by
    rw [pd_jac_apply hF, pd_jac_apply hF]
    exact congrFun (pd_comm i k hF) j

  have he0 := congrArg (jac F x).inv.mv (he.eq_of_nhds)
  rw [Mat.inv_mv_mv hd, Mat.mv_smul] at he0
  have ht (i) : (∑ j, (jac F x).inv i j * V (F x) j) = (a x)⁻¹ * U x i := by
    rw [he0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ ha0]
    rfl

  -- Contract differentiated identity with inverse Jacobian.
  have h := congrArg (fun f : Fin 4 → X 4 => ∑ i, ∑ j, (jac F x).inv i j * f i j)
    (funext fun i => pd_congr i he)
  rw [logD_eq (ddet hF) hd, logD_eq ha ha0]
  have hJF (i j) : pd i F x j = jac F x j i := rfl
  simp only [pd_mv _ hj hU, pd_smul _ ha (hF'.thenPost hV), pd_chain _ hV hF',
    fderiv_X, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, hJF, Mat.mv] at h
  simp only [divAll, fderiv_X, pd_det _ hj hd, Mat.tr, Mat.mm]
  tens_ring [hs, Mat.mm_inv_sum hd, Mat.inv_mm_sum hd, ht, inv_mul_cancel₀ hd, h]

-- end internal

/-- Beam variant: measure divergence by growth of transverse volume.
The zeroth coordinate in the ray-label chart can be an arbitrary
smooth clock along the ray (`r` converts to time). -/
theorem divSpace_clock {v F : X 4 → X 4} {r : X 4 → ℝ} {u : X 4}
    (hF : CAt 2 F u) (hd : (jac F u).det ≠ 0)
    (hr : DifferentiableAt ℝ r u) (hr0 : r u ≠ 0)
    (hv : DifferentiableAt ℝ v (F u)) (hv0 : ∀ᶠ y in nhds (F u), v y 0 = 1)
    (he : ∀ᶠ w in nhds u, pd 0 F w = r w • v (F w)) :
    pd 0 (fun w => |(jac F w).det| / r w) u =
      (|(jac F u).det| / r u) * (r u * divSpace v (F u)) := /-impl-/ by
  let e := axis (X 4) 0
  have hm := div_map hF hd hr hr0 (differentiableAt_const e) hv (by
    filter_upwards [he] with y hy
    rw [jac_mv]; exact hy)
  have he0 : divAll (fun _ => e) u = 0 := by simp [divAll]
  rw [divAll_space hv hv0, he0, zero_add] at hm
  have ha : DifferentiableAt ℝ (fun y => |(jac F y).det|) u := (ddet hF).norm ℝ hd
  have ha0 := abs_ne_zero.mpr hd
  have hq : DifferentiableAt ℝ (fun y => |(jac F y).det| / r y) u := ha.mul (hr.inv hr0)
  have hq0 := div_ne_zero ha0 hr0
  have hx : logD (fun y => |(jac F y).det|) u e = logD (fun y => (jac F y).det) u e := by
    simp only [logD, Real.log_abs]
  conv => rhs; rhs; rw [eq_sub_of_add_eq hm.symm, ← hx, ← logD_div ha ha0 hr hr0]
  rw [logD_eq hq hq0, mul_inv_cancel_left₀ hq0]
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
