module

public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PlanarDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo.Shape
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.ValSpec
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
import OAI.MathematicalPhysics.NewtonianGravity.RegAlgebra
import OAI.MathematicalPhysics.NewtonianGravity.RegAnalytic
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegArc
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Reconstruction of physical orbits
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo

open Euler Triple

def plane : ℂ →L[ℝ] V 2 := cart.toContinuousLinearEquiv.toContinuousLinearMap

def paint (e : ℂ) : ℂ →L[ℝ] V 2 :=
  plane.comp (ContinuousLinearMap.mul ℝ ℂ e)

lemma paint_apply (e z : ℂ) : paint e z = plane (e * z) := rfl

lemma norm_plane (z : ℂ) : ‖plane z‖ = ‖z‖ := cart.norm_map z

lemma norm_paint {e : ℂ} (he : ‖e‖ = 1) (z : ℂ) : ‖paint e z‖ = ‖z‖ := by
  rw [paint_apply, norm_plane, norm_mul, he, one_mul]

lemma plane_zero (z : ℂ) : plane z 0 = z.re := cart_zero z
lemma plane_one (z : ℂ) : plane z 1 = z.im := cart_one z

variable (a : Wedge) (q : Model ℝ)

def send (e z w : ℂ) : Q 2 := (ax a • paint e z, ay a q • paint e w)

section
variable (x : State ℝ) (b : ℝ) (e : ℂ)

/-- Reconstructed physical phase point. -/
def recPt : Pt 2 :=
  (b ^ 2 • send a q e (Z q x) (w x),
   (speed a q / b) • send a q e (W x) (Vin x))

/-- Physical clock rate with respect to regularized time. -/
def clock := l x * b ^ 3 / speed a q

/-- Factor converting dimensionless energy to physical. -/
def eunit := (speed a q / b) ^ 2 * ax a ^ 2 / 2

/-- Force coefficient in inner coordinate. -/
def Finr : ℂ := T q x - q.d * w x / ↑(l x ^ 3)

/-- Particle positions with second body at origin. -/
private def bodies : Config (Fin 3) 2 :=
  ![-(b ^ 2 * q.r) • paint e (w x), 0, b ^ 2 • paint e 1]

end

/-! ### Three gaps -/

variable {a q}

lemma Fit.clock_pos (h : Fit a q) {x : State ℝ} {b : ℝ} (hx : 0 < x 0) (hb : 0 < b) :
    0 < clock a q x b :=
  div_pos (mul_pos (l_pos hx) (pow_pos hb _)) h.speed_pos

lemma Fit.eunit_pos (h : Fit a q) {b : ℝ} (hb : 0 < b) : 0 < eunit a q b :=
  half_pos (mul_pos (pow_pos (div_pos h.speed_pos hb) _) (pow_pos h.ax_pos _))

private lemma regular {g : Config (Fin 3) 2} (h₁ : 0 < ‖g 1 - g 0‖)
    (h₂ : 0 < ‖g 2 - g 1‖) (h₃ : 0 < ‖g 2 - g 0‖) : g ∈ regularConfig := by
  have h10 := sub_ne_zero.mp (norm_pos_iff.mp h₁)
  have h21 := sub_ne_zero.mp (norm_pos_iff.mp h₂)
  have h20 := sub_ne_zero.mp (norm_pos_iff.mp h₃)
  rintro i j e
  fin_cases i <;> fin_cases j <;> try rfl
  · exact (h10 e.symm).elim
  · exact (h20 e.symm).elim
  · exact (h10 e).elim
  · exact (h21 e.symm).elim
  · exact (h20 e).elim
  · exact (h21 e).elim

private lemma potential (a : Wedge) (g : Config (Fin 3) 2) :
    Mass.U a g = a 0 * a 1 / ‖g 1 - g 0‖ + a 1 * a 2 / ‖g 2 - g 1‖ +
      a 0 * a 2 / ‖g 2 - g 0‖ := by
  simp only [Mass.U, Fin.sum_univ_three, sub_self, norm_zero, div_zero]
  rw [norm_sub_rev (g 0) (g 1), norm_sub_rev (g 0) (g 2), norm_sub_rev (g 1) (g 2)]
  vector

private lemma accel_read (ha : Wedge.Pos a) (g : Config (Fin 3) 2)
    (hg : Split.A.readQ a g ∈ Split.A.domQ a) :
    Split.A.accel a (Split.A.readQ a g) = Split.A.readQ a (Mass.accel a g) := by
  have ha : Mass.Pos a := ha
  rw [← Mass.accel_central a g, ← Split.A.writeQ_readQ ha,
    Split.A.accel_writeQ ha hg, Split.A.readQ_writeQ ha]

namespace Fit
variable (h : Fit a q)
include h

private lemma read (g : Config (Fin 3) 2) :
    Split.A.readQ a g =
      (ax a • (g 2 - (q.m • g 0 + n q • g 1)),
       √(a.mu .B) • (g 1 - g 0)) := by
  have ha : Mass.Pos a := h.pos
  have x : Split.A.xMode.red a = a.muOut .B := by
    rw [Split.A.xMode_red, Split.A.total_eq, Wedge.muOut]
    change (a 0 + a 1) * a 2 / a.total = a 2 * (a 1 + a 0) / a.total
    vector
  have y : Split.A.yMode.red a = a.mu .B := by
    rw [Split.A.yMode_red, Wedge.mu]
    change a 0 * a 1 / (a 0 + a 1) = a 1 * a 0 / (a 1 + a 0)
    rw [add_comm, mul_comm]
  refine Prod.ext ?_ ?_
  · rw [Split.A.readQ_fst ha, x, h.m_eq, h.n_eq]
    change (1 * ax a) • (g 2 - (beta a)⁻¹ • (a 0 • g 0 + a 1 • g 1)) =
      ax a • (g 2 - ((a 0 / beta a) • g 0 + (a 1 / beta a) • g 1))
    vector
  · rw [Split.A.readQ_snd ha, y]; rfl

private lemma accel_read_explicit (g : Config (Fin 3) 2) (hg : Split.A.readQ a g ∈ Split.A.domQ a) :
    let b := grav (g 1 - g 0)
    let z := grav (g 2 - g 1)
    let c := grav (g 2 - g 0)
    Split.A.accel a (Split.A.readQ a g) =
      (ax a • ((-a.total) • (n q • z + q.m • c)),
       √(a.mu .B) • (-(beta a) • b + a 2 • (z - c))) := by
  dsimp only
  rw [accel_read h.pos g hg, h.read]
  simp only [Mass.accel_apply, Fin.sum_univ_three, sub_self, grav_zero]
  rw [← neg_sub (g 1) (g 0), ← neg_sub (g 2) (g 1), ← neg_sub (g 2) (g 0),
    grav_neg, grav_neg, grav_neg]
  unfold Wedge.total beta
  vector [show beta a = a 0 + a 1 from rfl, beta_pos h.pos, h.m_eq, h.n_eq]

variable {x : State ℝ} {b : ℝ} {e : ℂ}

private lemma rec_eq :
    (recPt a q x b e).1 = Split.A.readQ a (bodies q x b e) := by
  rw [h.read]
  change b ^ 2 • send a q e (Z q x) (w x) =
    (ax a • (b ^ 2 • paint e 1 -
        (q.m • (-(b ^ 2 * q.r) • paint e (w x)) + n q • (0 : V 2))),
     √(a.mu .B) • ((0 : V 2) - (-(b ^ 2 * q.r) • paint e (w x))))
  unfold send Z ay
  vector [h.s]

omit h in
private lemma gaps :
    let g := bodies q x b e
    g 1 - g 0 = (b ^ 2 * q.r) • paint e (w x) ∧
    g 2 - g 1 = b ^ 2 • paint e 1 ∧
    g 2 - g 0 = b ^ 2 • paint e (C q x) := by
  refine ⟨?_, sub_zero _, ?_⟩
  · change 0 - (-(b ^ 2 * q.r) • paint e (w x)) = _
    rw [neg_smul, zero_sub, neg_neg]
  · change b ^ 2 • paint e 1 - (-(b ^ 2 * q.r) • paint e (w x)) = _
    unfold C
    vector

private lemma distances (he : ‖e‖ = 1) :
    let g := bodies q x b e
    ‖g 1 - g 0‖ = b ^ 2 * q.r * l x ∧
    ‖g 2 - g 1‖ = b ^ 2 ∧ ‖g 2 - g 0‖ = b ^ 2 * ‖C q x‖ := by
  dsimp only
  rw [gaps.1, gaps.2.1, gaps.2.2]
  simp only [norm_smul, norm_paint he, norm_w, norm_one,
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg b) h.r_pos.le),
    Real.norm_of_nonneg (sq_nonneg b), mul_one, true_and]

lemma rec_dom (hx : 0 < x 0) (hb : 0 < b) (he : ‖e‖ = 1) :
    recPt a q x b e ∈ Split.A.dom a := by
  change (recPt a q x b e).1 ∈ Split.A.domQ a
  rw [h.rec_eq, Split.A.readQ_mem_domQ h.pos]
  apply regular
  · rw [(h.distances he).1]
    exact mul_pos (mul_pos (pow_pos hb _) h.r_pos) (l_pos hx)
  · rw [(h.distances he).2.1]; exact pow_pos hb _
  · rw [(h.distances he).2.2]; exact mul_pos (pow_pos hb _) (norm_pos_iff.mpr (h.C_ne hx))

omit h in
private lemma grav_gap (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    grav (r • paint e z) = (r ^ 2)⁻¹ • paint e (z / ↑(‖z‖ ^ 3)) := by
  rw [grav, norm_smul, norm_paint he, Real.norm_of_nonneg hr.le]
  vector [hr]

private lemma acc_outer (hb : 0 < b) (he : ‖e‖ = 1) :
    let g := bodies q x b e
    (-a.total) • (n q • grav (g 2 - g 1) + q.m • grav (g 2 - g 0)) =
      (speed a q ^ 2 / b ^ 4) • paint e (F q x) := by
  dsimp only
  rw [gaps.2.1, gaps.2.2, grav_gap he (pow_pos hb _), grav_gap he (pow_pos hb _),
    norm_one, F]
  vector [h.speed_sq]

private lemma total_pos : 0 < a.total := add_pos (beta_pos h.pos) (h.pos _)

private lemma d_mul :
    speed a q ^ 2 * q.d * q.r ^ 3 = beta a := by
  rw [h.d]
  vector [h.speed_sq, h.total_pos, h.r_pos]

private lemma acc_inner (hb : 0 < b) (he : ‖e‖ = 1) :
    let g := bodies q x b e
    (-(beta a)) • grav (g 1 - g 0) + a 2 • (grav (g 2 - g 1) - grav (g 2 - g 0)) =
      (speed a q ^ 2 / b ^ 4 * q.r) • paint e (Finr q x) := by
  have mt : speed a q ^ 2 * q.c * q.μ = a 2 := by
    rw [h.speed_sq, h.μ, mul_div_cancel₀ _ h.total_pos.ne']
  dsimp only
  rw [gaps.1, gaps.2.1, gaps.2.2, grav_gap he (mul_pos (pow_pos hb _) h.r_pos),
    grav_gap he (pow_pos hb _), grav_gap he (pow_pos hb _), norm_w, norm_one, Finr, T]
  vector [mt, h.d_mul, h.r_pos]

lemma rec_accel (hx : 0 < x 0) (hb : 0 < b) (he : ‖e‖ = 1) :
    Split.A.accel a (recPt a q x b e).1 =
      (speed a q ^ 2 / b ^ 4) • send a q e (F q x) (Finr q x) := by
  have dom : (recPt a q x b e).1 ∈ Split.A.domQ a := h.rec_dom hx hb he
  rw [h.rec_eq] at dom ⊢
  rw [h.accel_read_explicit _ dom, h.acc_outer hb he, h.acc_inner hb he, send, ay]
  vector

/-! ### Energy -/

private lemma kinetic (he : ‖e‖ = 1) :
    Triple.K (recPt a q x b e).2 =
      eunit a q b * (‖W x‖ ^ 2 + q.k * ‖Vin x‖ ^ 2) := by
  simp only [Triple.K, recPt, send, Prod.smul_fst, Prod.smul_snd,
    norm_smul, norm_paint he, mul_pow, Real.norm_eq_abs, sq_abs, eunit]
  vector [h.ay_sq]

private lemma pot_outer :
    ax a ^ 2 * speed a q ^ 2 * q.c = a 2 * beta a := by
  rw [mul_assoc, h.speed_sq, h.ax_sq, h.μ]
  vector [h.total_pos]

private lemma pot_inner :
    ax a ^ 2 * speed a q ^ 2 * q.k * q.d * q.r = a 0 * a 1 := by
  vector [h.ax_sq, h.d_mul, h.k_mul, h.s, h.r_pos, h.m_eq, h.n_eq, beta_pos h.pos]

private lemma pot (he : ‖e‖ = 1) :
    Split.A.U a (recPt a q x b e).1 = eunit a q b *
      (2 * q.k * q.d / l x + 2 * q.c * (n q + q.m / ‖C q x‖)) := by
  rw [h.rec_eq, Split.A.U_readQ h.pos, potential, (h.distances he).1,
    (h.distances he).2.1, (h.distances he).2.2, eunit]
  vector [h.pot_inner, h.pot_outer, h.m_eq, h.n_eq, beta_pos h.pos, h.r_pos]

lemma rec_energy (hx : 0 < x 0) (hk : K q x = 0) (he : ‖e‖ = 1) :
    Split.A.H a (recPt a q x b e) = eunit a q b * E q x := by
  have v : ‖Vin x‖ ^ 2 = x 6 + 2 * q.d / l x := by
    rw [Vin, norm_div, RCLike.norm_conj, div_pow, ← l_norm]
    vector [hk, K_eq q x, l_pos hx]
  rw [Split.H, h.kinetic he, h.pot he, h.E_eq hx, v]
  vector

end Fit

/-! ### Augmented state and derivative formulas -/

open scoped ComplexConjugate ContDiff

/-- State, scale b, orientation e, elapsed physical time. -/
abbrev Lift := State ℝ × ℝ × ℂ × ℝ

section
variable (a q)
def lifted (z : Lift) : Lift :=
  let x := z.1
  let b := z.2.1
  (rhs q x, (A q x).re * b / 2, Complex.I * (A q x).im * z.2.2.1, clock a q x b)

def physical (z : Lift) := recPt a q z.1 z.2.1 z.2.2.1

/-- Vertical forcing coefficient. The feedback forces the physical
velocity; when K = 0 this forcing equals the physical Hamiltonian
times `kick`. -/
def kick (b : ℝ) (e : ℂ) : Pt 2 :=
  ((speed a q / b) * (-3 * q.io / 4) / eunit a q b) • (0, send a q e 1 0)
end

namespace Fit
variable (h : Fit a q)
include h

lemma cd_lifted (z : Lift) (hx : 0 < z.1 0) : ContDiffAt ℝ ω (lifted a q) z := by
  unfold lifted clock; cd [cd_A z.1 q, cd_l z.1, h.cd_rhs hx]

lemma cd_kick (z : ℝ × ℂ) (hb : 0 < z.1) :
    ContDiffAt ℝ ω (fun z : ℝ × ℂ => kick a q z.1 z.2) z := by
  simp only [kick, send, paint_apply, eunit]
  cd
  · exact hb.ne'
  · exact (h.eunit_pos hb).ne'

omit h in
lemma cd_rec (z : State ℝ × ℝ × ℂ) (hx : 0 < z.1 0) (hb : 0 < z.2.1) :
    ContDiffAt ℝ ω (fun z : State ℝ × ℝ × ℂ => recPt a q z.1 z.2.1 z.2.2) z := by
  simp only [recPt, send, paint_apply]
  cd [cd_Vin z.1 hx, cd_Z (q := q) z.1, cd_w z.1]
  exact hb.ne'

omit h in
lemma cd_physical (z : Lift) (hx : 0 < z.1 0) (hb : 0 < z.2.1) :
    ContDiffAt ℝ ω (physical a q) z := by
  unfold physical
  cd [cd_rec (a := a) (q := q) (z.1, z.2.1, z.2.2.1) hx hb]

variable {x : State ℝ}

lemma deriv_K (hx : 0 < x 0) :
    fderiv ℝ (K q) x (rhs q x) = -(l x / 2) * K q x := by
  have k : K q = fun y => (p y).re * (p y).re + (p y).im * (p y).im -
      2 * q.d - l y * y 6 := by funext y; rw [two_mul]; rfl
  nth_rw 1 [k]
  unfold l
  fd
  rw [h.h_rhs hx, h.p_rhs hx, ξ_rhs, U_eq]
  unfold l
  vector

omit h in
private lemma deriv_w :
    fderiv ℝ w x (rhs q x) = U x - A q x * w x := by
  unfold w
  fd
  rw [ξ_rhs, U_eq]
  vector

private lemma deriv_Vin (hx : 0 < x 0) (hk : K q x = 0) :
    fderiv ℝ Vin x (rhs q x) = rate q x * Vin x + l x * Finr q x := by
  have k : Complex.normSq (p x) - 2 * q.d - l x * x 6 = 0 := by
    rw [Complex.normSq_eq_norm_sq, ← K_eq, hk]
  unfold Vin
  fd
  · rw [h.p_rhs hx, ξ_rhs, rate, Finr, w]
    vector [k, show l x = Complex.normSq (ξ x) from rfl, l_pos hx]
  · exact (map_ne_zero _).mpr (ξ_ne hx)

variable (x) (b : ℝ) (e : ℂ) (t : ℝ)

lemma deriv_rec (hx : 0 < x 0) (hk : K q x = 0) (hb : 0 < b) (he : ‖e‖ = 1) :
    fderiv ℝ (physical a q) (x, b, e, t) (lifted a q (x, b, e, t)) =
      clock a q x b • Split.A.vec a (recPt a q x b e) +
        Split.A.H a (recPt a q x b e) • kick a q b e := by
  rw [Split.vec, h.rec_accel hx hb he, h.rec_energy hx hk he]
  unfold physical
  simp only [recPt, send, paint_apply, kick, lifted, Z]
  fd [cd_w x, cd_Vin x hx]
  · rw [deriv_w, h.deriv_Vin hx hk, h.W_rhs hx, feedback, hk, rate, clock]
    vector [hb, h.speed_pos, h.eunit_pos hb, A_eq q x, l_Vin hx]
  · exact hb.ne'

end Fit
end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo

end
end

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo

open Euler Triple Set Filter
open scoped Topology ContDiff

/-- Physical expansion from shape x, scale b. Time parametrization t ≥ 0
has the physical time as last component. -/
public structure Expansion (a : Wedge) (q : Model ℝ) (x : State ℝ) (b : ℝ) (z : ℝ → Lift) :
    Prop where
  start : z 0 = (x, b, 1, 0)
  continuous : ContinuousOn z (Ici 0)
  pos {t} : 0 ≤ t → 0 < (z t).1 0
  scale {t} : 0 ≤ t → 0 < (z t).2.1
  frame {t} : 0 ≤ t → ‖(z t).2.2.1‖ = 1
  scale_top : Tendsto (fun t => (z t).2.1) atTop atTop
  time_top : Tendsto (fun t => (z t).2.2.2) atTop atTop
  energy {t} : 0 ≤ t → Split.A.H a (physical a q (z t)) = 0
  pass {t} : 0 ≤ t →
    Pass a 0 ((sys a 2).ofOrd (recPt a q x b 1))
      ((sys a 2).ofOrd (physical a q (z t))) (z t).2.2.2

/-! ### Lift -/

private lemma primitive {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ ∀ t ∈ Ici 0, HasDerivWithinAt g (f t) (Ici 0) t := by
  let e := fun t => f (max t 0)
  have ec : Continuous e := hf.comp_continuous
    (continuous_id.max continuous_const) (fun x => le_max_right x (0 : ℝ))
  refine ⟨fun t => ∫ s in (0 : ℝ)..t, e s, intervalIntegral.integral_same, fun t ht => ?_⟩
  rw [show f t = e t from congrArg f (max_eq_left ht).symm]
  exact (intervalIntegral.integral_hasDerivAt_right
    (ec.intervalIntegrable _ _)
    (ec.stronglyMeasurableAtFilter _ _) ec.continuousAt).hasDerivWithinAt

private lemma increment {f : ℝ → ℝ} (f' : ℝ → ℝ)
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' t) (Ici 0) t)
    {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    ∃ r ≥ s, f t = f s + f' r * (t - s) := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨s, le_rfl, by rw [sub_self, mul_zero, add_zero]⟩
  have hc : ContinuousOn f (Ici 0) := fun x hx => (hf x hx).continuousWithinAt
  obtain ⟨r, hr, h⟩ := exists_hasDerivAt_eq_slope f f' ht
    (hc.mono fun _ hx => hs.trans hx.1)
    (fun r hr => (hf r (hs.trans hr.1.le)).hasDerivAt (Ici_mem_nhds (hs.trans_lt hr.1)))
  refine ⟨r, hr.1.le, ?_⟩
  rw [h, div_mul_cancel₀ _ (sub_pos.mpr ht).ne', add_sub_cancel]

private lemma propagate {f : ℝ → ℝ} (c : ℝ → ℝ) (hc : ContinuousOn c (Ici 0))
    (hf : ∀ t ∈ Ici 0, HasDerivWithinAt f (c t * f t) (Ici 0) t)
    (h0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) : f t = 0 := by
  obtain ⟨g, _, hg⟩ := primitive hc
  let v := fun r => Real.exp (-g r) * f r
  have dv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt v 0 (Ici 0) r := fun r hr =>
    (((hg r hr).neg.exp).mul (hf r hr)).congr_deriv (by vector)
  obtain ⟨_, _, e⟩ := increment (fun _ => 0) dv le_rfl ht
  change _ * f t = _ * f 0 + _ at e
  rw [h0, mul_zero, zero_mul, zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left (Real.exp_ne_zero _)

private structure Shot (a : Wedge) (q : Model ℝ) (x : State ℝ) (b : ℝ) (z : ℝ → Lift) :
    Prop where
  clean : Clean q x
  start : z 0 = (x, b, 1, 0)
  deriv {t} : 0 ≤ t → HasDerivWithinAt z (lifted a q (z t)) (Ici 0) t
  pos {t} : 0 ≤ t → 0 < (z t).1 0
  scale {t} : 0 ≤ t → 0 < (z t).2.1
  frame {t} : 0 ≤ t → ‖(z t).2.2.1‖ = 1

variable {a : Wedge} {q : Model ℝ}

private lemma shoot (a : Wedge) {x : State ℝ} {b : ℝ}
    (hx : Clean q x) (hb : 0 < b) {y : ℝ → State ℝ} (hy : Outgoing q x y) :
    ∃ z, Shot a q x b z ∧ ∀ t, (z t).1 = y t := by
  have cy : ContinuousOn y (Ici 0) := fun t ht => (hy.2 t ht).2.continuousWithinAt
  have ca : ContinuousOn (fun t => A q (y t)) (Ici 0) := fun t ht =>
    (cd_A _ _).continuousAt.comp_continuousWithinAt (cy t ht)
  obtain ⟨g, g0, hg⟩ := primitive ((Complex.continuous_re.comp_continuousOn ca).div_const 2)
  obtain ⟨v, v0, hv⟩ := primitive (Complex.continuous_im.comp_continuousOn ca)
  let B := fun t => Real.exp (g t) * b
  let e := fun t => Complex.exp (Complex.I * v t)
  have cl : ContinuousOn (fun t => l (y t)) (Ici 0) := fun t ht =>
    (cd_l _).continuousAt.comp_continuousWithinAt (cy t ht)
  have cb : ContinuousOn B (Ici 0) := fun t ht =>
    ((hg t ht).exp.mul_const b).continuousWithinAt
  obtain ⟨τ, t0, hτ⟩ := primitive ((cl.mul (cb.pow 3)).div_const (speed a q))
  refine ⟨fun t => (y t, B t, e t, τ t), ⟨hx, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · simp [B, e, hy.1, g0, v0, t0]
  · intro t ht
    refine (hy.2 t ht).2.prodMk
      (HasDerivWithinAt.prodMk ?_ (HasDerivWithinAt.prodMk ?_ (hτ t ht)))
    · refine ((hg t ht).exp.mul_const b).congr_deriv ?_
      dsimp [B]; vector
    · refine (((hv t ht).ofReal_comp.const_mul Complex.I).cexp).congr_deriv ?_
      dsimp [e]; vector
  · exact fun ht => (hy.2 _ ht).1
  · exact fun _ => mul_pos (Real.exp_pos _) hb
  · intro t _
    change ‖e t‖ = 1
    simp [e, Complex.norm_exp]

private lemma fst_deriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → E × F} {v : E × F} {s : Set ℝ}
    {x : ℝ} (h : HasDerivWithinAt g v s x) :
    HasDerivWithinAt (fun y => (g y).1) v.1 s x :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt x h

private lemma snd_deriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → E × F} {v : E × F} {s : Set ℝ}
    {x : ℝ} (h : HasDerivWithinAt g v s x) :
    HasDerivWithinAt (fun y => (g y).2) v.2 s x :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt x h

/-! ### Constraints propagate -/

namespace Shot

variable {x : State ℝ} {b : ℝ} {z : ℝ → Lift} (s : Shot a q x b z)
include s

private lemma continuous : ContinuousOn z (Ici 0) :=
  fun _ ht => (s.deriv ht).continuousWithinAt

private lemma time_deriv {t} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => (z u).2.2.2) (clock a q (z t).1 (z t).2.1) (Ici 0) t :=
  have d₁ := snd_deriv (s.deriv ht)
  have d₂ := snd_deriv d₁
  snd_deriv d₂

variable (h : Fit a q)
include h

private lemma k {t} (ht : 0 ≤ t) : K q (z t).1 = 0 := by
  have cl : ContinuousOn (fun u => l (z u).1) (Ici 0) := fun u hu =>
    (cd_l _).continuousAt.comp_continuousWithinAt (s.continuous _ hu).fst
  refine propagate (f := fun u => K q (z u).1) _ (cl.div_const 2).neg ?_
    (by rw [s.start]; exact s.clean.K) ht
  intro u hu
  rw [Pi.neg_apply, ← h.deriv_K (s.pos hu)]
  exact ((cd_K _ _).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt _
    (fst_deriv (s.deriv hu))

private lemma dom {t} (ht : 0 ≤ t) : physical a q (z t) ∈ Split.A.dom a :=
  h.rec_dom (s.pos ht) (s.scale ht) (s.frame ht)

private lemma pre_deriv {t} (ht : 0 ≤ t) :
    let p := physical a q (z t)
    HasDerivWithinAt (fun u => physical a q (z u))
      (clock a q (z t).1 (z t).2.1 • Split.A.vec a p +
        Split.A.H a p • kick a q (z t).2.1 (z t).2.2.1) (Ici 0) t := by
  have cdv := ((Fit.cd_physical (a := a) (q := q) (z t) (s.pos ht)
    (s.scale ht)).differentiableAt (by decide)).hasFDerivAt
  dsimp only
  rw [show physical a q (z t) = recPt a q (z t).1 (z t).2.1 (z t).2.2.1 from rfl]
  exact (cdv.comp_hasDerivWithinAt _ (s.deriv ht)).congr_deriv
    (h.deriv_rec (z t).1 (z t).2.1 (z t).2.2.1 (z t).2.2.2
      (s.pos ht) (s.k h ht) (s.scale ht) (s.frame ht))

private lemma physical_cont : ContinuousOn (fun u => physical a q (z u)) (Ici 0) :=
  fun _ ht => (s.pre_deriv h ht).continuousWithinAt

private lemma energy {t} (ht : 0 ≤ t) : Split.A.H a (physical a q (z t)) = 0 := by
  let p := fun t => physical a q (z t)
  let v := fun t => Split.A.vec a (p t)
  let k := fun t => kick a q (z t).2.1 (z t).2.2.1
  have cv : ContinuousOn v (Ici 0) := fun u hu =>
    (Split.A.analyticAt_vec h.pos (s.dom h hu)).continuousAt.comp_continuousWithinAt
      (f := p) (s.physical_cont h _ hu)
  have ck : ContinuousOn k (Ici 0) := by
    intro u hu
    have cu := (s.continuous u hu).snd
    exact (h.cd_kick ((z u).2.1, (z u).2.2.1) (s.scale hu)).continuousAt.comp_continuousWithinAt
      (f := fun t => ((z t).2.1, (z t).2.2.1))
      (cu.fst.prodMk cu.snd.fst)
  refine propagate (f := fun t => Split.A.H a (physical a q (z t)))
    (fun t => form 2 (v t) (k t))
    (((continuousOn_const (c := form 2)).clm_apply cv).clm_apply ck) ?_ ?_ ht
  · intro u hu
    refine ((Split.A.hasFDerivAt_H h.pos (s.dom h hu)).comp_hasDerivWithinAt _
      (s.pre_deriv h hu)).congr_deriv ?_
    have alt (x : Pt 2) : form 2 x x = 0 := by rw [form_apply, sub_self]
    rw [map_add, map_smul, map_smul, alt, smul_zero, zero_add, smul_eq_mul, mul_comm]
  · rw [s.start, physical]
    dsimp only
    rw [h.rec_energy s.clean.u s.clean.K norm_one, s.clean.E, mul_zero]

private lemma pass {t} (ht : 0 ≤ t) :
    Pass a 0 ((sys a 2).ofOrd (recPt a q x b 1))
      ((sys a 2).ofOrd (physical a q (z t))) (z t).2.2.2 := by
  let R := sys a 2
  let τ := fun u => (z u).2.2.2
  let p := fun u => physical a q (z u)
  let rate := fun u => clock a q (z u).1 (z u).2.1
  let f := fun u => R.ofOrd (p u)
  have val : R.Valid := Split.A.valid h.pos _
  have ord {u} (hu : 0 ≤ u) : p u ∈ R.ordinary := by
    rw [show R.ordinary = Split.A.dom a from Split.A.reg_ordinary ..]
    exact s.dom h hu
  have cont : ContinuousOn f (Ici 0) := fun _ hu =>
    (val.analyticAt_ofOrd (ord hu)).continuousAt.comp_continuousWithinAt
      (f := p) (s.physical_cont h _ hu)
  have pos {u} (hu : 0 ≤ u) : 0 < rate u := h.clock_pos (s.pos hu) (s.scale hu)
  have mono : StrictMonoOn τ (Ici 0) := by
    intro u hu v _ hlt
    obtain ⟨r, hr, e⟩ := increment (f := τ) rate (fun _ hu => s.time_deriv hu)
      hu hlt.le
    rw [e]
    exact lt_add_of_pos_right _ (mul_pos (pos (le_trans hu hr)) (sub_pos.mpr hlt))
  have p0 : p 0 = recPt a q x b 1 := by unfold p; rw [s.start]; rfl
  have t0 : τ 0 = 0 := by unfold τ; rw [s.start]
  rw [← p0, show (z t).2.2.2 = τ t - τ 0 from by rw [t0, sub_zero]]
  refine RegSys.pass_of_reparam ordConnected_Ici s.continuous.snd.snd.snd
    mono.injOn cont ?_ ?_ ?_ self_mem_Ici ht
  · intro u hu
    rw [← show R.H (p u) = 0 from s.energy h hu]
    exact RegSys.good_ofOrd (ord hu)
  · exact fun _ _ => eventually_mem_nhdsWithin.mono fun _ hu _ =>
      RegSys.ordinary_ofOrd (ord hu)
  · intro u hu _
    refine ⟨rate u, (pos hu).ne', s.time_deriv hu, ?_⟩
    have read {v} (hv : 0 ≤ v) : (f v).read none = p v := RegSys.read_ofOrd (ord hv)
    rw [read hu, show R.vec (p u) = Split.A.vec a (p u) from
      Split.A.reg_vec h.pos (s.dom h hu)]
    have d := s.pre_deriv h hu
    dsimp only at d
    rw [s.energy h hu, zero_smul, add_zero] at d
    dsimp only [p, rate]
    exact d.congr (fun _ hv => read hv) (read hu)

omit s h in
private lemma grows {f f' : ℝ → ℝ} {c t : ℝ}
    (hf : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' r) (Ici 0) r)
    (hc : 0 < c) (ht : 0 ≤ t) (h : ∀ u ≥ t, c ≤ f' u) : Tendsto f atTop atTop := by
  have l : Tendsto (fun u => f t + c * (u - t)) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_left _ _ ((tendsto_atTop_add_const_right _ _
      tendsto_id).const_mul_atTop hc)
  refine tendsto_atTop_mono' _ ?_ l
  filter_upwards [eventually_ge_atTop t] with u hu
  obtain ⟨r, hr, e⟩ := increment f' hf ht hu
  rw [e]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (h _ hr) (sub_nonneg.mpr hu))

private lemma expansion (hl : ∀ᶠ t in atTop,
    1 / 2 ≤ l (z t).1 ∧ 1 / 2 ≤ (A q (z t).1).re) : Expansion a q x b z := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and hl)
  let B := fun u => (z u).2.1
  let r := fun u => (A q (z u).1).re * B u / 2
  have t0 := (ht t le_rfl).1
  have b0 : 0 < B t := s.scale t0
  have half : (0 : ℝ) < 1 / 2 := one_half_pos
  have dB : ∀ u ∈ Ici 0, HasDerivWithinAt B (r u) (Ici 0) u :=
    fun _ hu => have d := snd_deriv (s.deriv hu); fst_deriv d
  have bb {u} (hu : t ≤ u) : B t ≤ B u := by
    obtain ⟨v, hv, e⟩ := increment r dB t0 hu
    rw [e]
    refine le_add_of_nonneg_right (mul_nonneg ?_ (sub_nonneg.mpr hu))
    exact (half_pos (mul_pos (half.trans_le (ht v hv).2.2) (s.scale (ht v hv).1))).le
  refine ⟨s.start, s.continuous, s.pos, s.scale, s.frame, ?_, ?_, s.energy h, s.pass h⟩
  · exact grows dB (half_pos (mul_pos half b0)) t0 fun u hu =>
      div_le_div_of_nonneg_right (mul_le_mul (ht u hu).2.2 (bb hu) b0.le
        (half.trans_le (ht u hu).2.2).le) zero_le_two
  · exact grows (f' := fun u => clock a q (z u).1 (B u)) (fun _ hu => s.time_deriv hu)
      (div_pos (mul_pos half (pow_pos b0 3)) h.speed_pos) t0 fun u hu =>
        div_le_div_of_nonneg_right (mul_le_mul (ht u hu).2.1
          (pow_le_pow_left₀ b0.le (bb hu) _) (pow_pos b0 3).le
          (half.trans_le (ht u hu).2.1).le) h.speed_pos.le

end Shot

/-- A family of physical expansions from outgoing solutions with positive
starting scale and constraints imposed at their start. Uses the simple
joint convergence provided by the validation theorem; we also record
continuity in parameters at any given time, which follows independently
from finite-time continuous dependence. -/
public lemma Fit.expansions (h : Fit a q)
    {P : Type*} [TopologicalSpace P] {p : P} {x : P → State ℝ} {b : P → ℝ}
    {y : P → ℝ → State ℝ} (hx : ContinuousAt x p) (hb : ContinuousAt b p)
    (he : ∀ᶠ u in 𝓝 p, Clean q (x u) ∧ 0 < b u ∧ Outgoing q (x u) (y u))
    (hy : Tendsto (Function.uncurry y) (𝓝 p ×ˢ atTop) (𝓝 (equilibrium q))) :
    ∃ z : P → ℝ → Lift, (∀ᶠ u in 𝓝 p, Expansion a q (x u) (b u) (z u)) ∧
      Tendsto (fun r => (z r.1 r.2).1) (𝓝 p ×ˢ atTop) (𝓝 (equilibrium q)) ∧
      ∀ t ≥ 0, ContinuousAt (fun u => z u t) p := by
  obtain ⟨z, hz⟩ := (he.mono fun u hu => shoot a hu.1 hu.2.1 hu.2.2).choice
  have lim : Tendsto (fun r => (z r.1 r.2).1) (𝓝 p ×ˢ atTop) (𝓝 (equilibrium q)) :=
    hy.congr' ((tendsto_fst.eventually hz).mono fun r hr => (hr.2 r.2).symm)
  refine ⟨z, ?_, lim, ?_⟩
  · have late : ∀ᶠ x in 𝓝 (equilibrium q), 1 / 2 ≤ l x ∧ 1 / 2 ≤ (A q x).re :=
      ((cd_l _).continuousAt.eventually (le_mem_nhds (by rw [l_eq]; norm_num))).and
        ((Complex.continuous_re.continuousAt.comp (cd_A _ _).continuousAt).eventually
          (le_mem_nhds (by rw [Function.comp_apply, A_eq_one, Complex.one_re]; norm_num)))
    filter_upwards [hz, (lim.eventually late).curry] with u hu hl
    exact hu.1.expansion h hl
  · intro t ht
    let X := OAI.MathematicalPhysics.NewtonianGravity.VF.ofVec univ (lifted a q)
    let start := fun u => ((x u, b u, 1, 0) : Lift)
    have e : ∀ᶠ u in 𝓝 p, t ∈ X.times (start u) ∧ X.flow t (start u) = z u t := by
      filter_upwards [hz] with u hu
      have sol : X.SolvesOn (z u) (Ici 0) := ⟨fun _ hr =>
        OAI.MathematicalPhysics.NewtonianGravity.VF.ofVec_mem univ_mem
          ((h.cd_lifted _ (hu.1.pos hr)).of_le le_top),
        fun _ hr => hu.1.deriv hr⟩
      exact sol.flow ordConnected_Ici self_mem_Ici hu.1.start ht
    have cs : ContinuousAt start p := hx.prodMk (hb.prodMk continuousAt_const)
    exact ((X.continuousAt_flow_const e.self_of_nhds.1).comp cs).congr (e.mono fun _ hu => hu.2)

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo
