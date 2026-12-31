module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.SwingGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPassageFrost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.RoundCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv -- internal
import Mathlib.MeasureTheory.Integral.DominatedConvergence -- internal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError

-- internal

/-!
# Swing geometry: selecting and targeting

Terminal angular geometry for the Swing construction (Swing.1, Swing.3).
`ProfilePath.target` chooses a spherical profile on a path, then for each
relevant spherical ray chooses target and drift and proves geometric tests
(`Target`, in SwingGeom) including the strict terminal tests for the
perturbed flight. We rely on the caller for hypotheses such as the
zero-energy constraint, alignment and the second mode; this file is about
the winding selection and the long ramp up to the threshold.

Here is a guide, especially to the comparison with Swing.3.

* `Wind.choose` selects a profile with sin W ≠ 0. W is the endpoint of
  the primitive Γ from Swing.1; we use angular substitution and divide
  the potential by the product of the two distances for continuity.
  W gets suitably large by comparison with the regularized arc in
  RoundCone (we only need W ≥ -(log κ)/2). On the spherical `Flight`
  we realize Γ by great-circle sweep in cylinder time, using spherical
  model identities on each leg and matching at the chart change. This
  proves that the spin about the past asymptote gives the desired variation:
  the spin belongs to the fan, is not fast at outer birth and gives
  independence on its late part.
* Conventions on the more delicate terminal leg: use Cartesian coordinates,
  absolute spatial frequency f and spatial momentum normalized to unit
  frequency. H is the slice-time Hamiltonian; R its vector field `Rhs`;
  Λ the logarithmic frequency rate. Target ξ = future asymptotic angle.
  Spherical apex is (ξ/4, ξ). χ > 0 is the rate there. We work with the
  spherical angular momentum j and write

      k = 4 j × ξ
      k' = (0, k)
      A = D R applied to k' at the apex

  k predicts frequency times the momentum displacement (from the
  *actual* lift). E = k · Aₓ is strictly positive by convexity
  transverse to radial momentum scale; subscript x means position slot.
  Choose drift -k/|k|. Let B be the derivative of the spherical lift in
  this drift direction; D = -k · Bₓ > 0.
* For the perturbed trajectory (`Trial`), use nonstandard analysis;
  μ is positive infinitesimal and t runs out the outer tail. Let x be
  position, u the normalized phase and star the horizon lift at the angle
  of x. The fields are stationary. Use adjusted angular momentum K
  (subtract f times angular momentum of star). Its Lie derivative LK
  along R vanishes at lifts (the lifts are invariant up to frequency and
  K vanishes there). LK vanishes identically near the spherical lifts
  in the spherical case. At any unlimited time, u limits to some
  spherical lift (alignment), so star has the same limit and hence
  LK(u) is infinitesimal even divided by μ:
  LK/μ has the same finite limit as at star. This uses the `Shadow` lemmas:
  errors O(μ) in low jets of metric and height propagate to expressions
  including one derivative of LK. Similarly the slip (direction velocity
  at the lift) divided by μ has a finite limit, equal at target angle
  to B by hypothesis on generator drift.
* At unlimited t (`Large t`), f has log derivative infinitely close to
  χ. `Stage` means unlimited time with μ f not exceeding
  H₀ := (3/4) E / D; write ρ for the standard part of μ f.
  Backtrack by diagonalization to where μ f is infinitesimal,
  x close to ξ/4 and K close to j. By homogeneity K has derivative
  f LK(u), so K remains close to j by Cauchy MVT against μ f
  (`Stage.momentum`). Now invert using H, angle, frequency and angular
  momentum. We get the standard part of f (u - star), initially
  depending on the limiting angle. In particular f times spatial
  velocity is finite by a secant and the slip bound. By Cauchy MVT
  again (now x against 1/f), x is still close to ξ/4. Thus
  f (u - star) tends to k'. Taking the secant from star to u shows

      f (R(u) - Λ(star) (0, u.2)) → signal(ρ) = A + ρ B - χ k'.

* Projection rank: k · signal(ρ)ₓ = E - ρ D > 0. Use the second
  mode from `Testing`; it annihilates the LHS of the display
  symplectically by contact and the linearized energy constraint.
  Its limit, tangent to the spherical lift, annihilates both B and A:
  the lift is isotropic and R is infinitesimal symplectic with vanishing
  spatial velocity along the lift. So the limit also annihilates k'
  symplectically. This means its spatial component (nonzero) is orthogonal
  to k. Thus the second mode gives independence from trajectory motion;
  we do not need to further identify its limit or control its amplitude
  relative to a specific initially normalized variation.
* The signed radial gap (positive on pre-crossing side) times χ f²
  tends to E/2 - ρ D by a quadratic expansion of H; see `gap_law`.
  Negative at ρ = H₀. This is exactly the margin phenomenon of Swing.3:
  at the negative gap test the velocity pairing still has a positive
  margin. The choice of strict test fraction between 1/2 and 1
  (here 3/4) is inessential.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

noncomputable section

-- begin internal

namespace SwingGeom
open Extensions
open scoped Est Price

open scoped Accelerate FastAdditive

open Cyl Ray Set _root_.Filter Topology

section Winding

/-- Regular winding between the simple zeros, avoiding endpoint improper integrals. -/
structure Winding (a : Profile) (Γ : ℝ → ℝ) : Prop where
  cont : Continuous Γ
  deriv (y : ℝ) (hy : y ∈ Ioo a.base a.far) :
    HasDerivAt Γ (Real.sqrt (-a.V y))⁻¹ y
  start : Γ a.base = 0
  ne : Real.sin (Γ a.far) ≠ 0

namespace Wind

variable (a : Profile)

/-- Continuous version of the slope. -/
def rise (b y : ℝ) : ℝ := ∫ t in (0:ℝ)..1, deriv a.V (b+t*(y-b))

/-- Continuous positive factor in -V(y) = (y-base)(far-y) ratio. -/
def ratio (y : ℝ) : ℝ := (rise a a.far y - rise a a.base y) / (a.far-a.base)

def zeta (y : ℝ) : ℝ := 1 - 2*(y-a.base)/(a.far-a.base)

def clock (y : ℝ) : ℝ := Real.arccos (zeta a y)

def lift (t : ℝ) : ℝ := a.base + (a.far-a.base)*(1-Real.cos t)/2

def rate (t : ℝ) : ℝ := (Real.sqrt (ratio a (lift a t)))⁻¹

def angle (y : ℝ) : ℝ := ∫ t in (0:ℝ)..clock a y, rate a t

lemma rise_self (b : ℝ) : rise a b b = deriv a.V b := by
  simp [rise]

variable {a} {g : Pair} (h : Round a g)
include h

lemma width : 0 < a.far - a.base := by
  price only [h.width_one]

lemma far_zero : a.V a.far = 0 := by
  simpa [Profile.pot, Profile.far, Side.sign] using h.horizon .outer

lemma far_pos : 0 < deriv a.V a.far := by
  have d := h.dec .outer _ le_rfl
  unfold Profile.pot at d
  simpa [Side.sign, deriv_comp_neg] using d

lemma rise_eq (b y : ℝ) : rise a b y * (y-b) = a.V y - a.V b := by
  unfold rise
  rw [← intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => a.V (b+t*(y-b)))]
  · simp
  · intro t _
    simpa using! ((h.reg _).diff (by decide)).hasDerivAt.comp t
      (((hasDerivAt_id' t).mul_const (y-b)).const_add b)
  · have c : Continuous (deriv a.V) := continuous_iff_continuousAt.mpr fun t =>
      (show CAt 1 _ _ from (h.reg t).derivWithin le_rfl).continuousAt
    exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma ratio_eq (y : ℝ) : ratio a y * ((y-a.base)*(a.far-y)) = -a.V y := by
  unfold ratio
  price +ideal only [rise_eq h a.base y, rise_eq h a.far y, h.zero, far_zero h, width h]

lemma ratio_pos (y : ℝ) (hy : y ∈ Icc a.base a.far) : 0 < ratio a y := by
  by_cases l : y = a.base
  · subst y
    rw [ratio, rise_self]
    price only [rise_eq h a.far a.base, far_zero h, h.zero, width h, h.slope, h.positive]
  by_cases r : y = a.far
  · subst y
    rw [ratio, rise_self]
    price only [rise_eq h a.base a.far, far_zero h, h.zero, width h, far_pos h]
  have m : y ∈ Ioo a.base a.far := by price
  price! only [m, h.neg _ m, ratio_eq h y]

lemma lift_pos (t : ℝ) : 0 < ratio a (lift a t) := by
  apply ratio_pos h
  unfold lift
  price [width h, Real.neg_one_le_cos t, Real.cos_le_one t]

omit h in
lemma angle_zero (a : Profile) : angle a a.base = 0 := by
  simp [angle, clock, zeta]

lemma angle_deriv (hc : Continuous (rate a)) (y : ℝ) (hy : y ∈ Ioo a.base a.far) :
    HasDerivAt (angle a) (Real.sqrt (-a.V y))⁻¹ y := by
  have hz : zeta a y ∈ Ioo (-1) 1 := by unfold zeta; price [width h]
  have rt : lift a (clock a y) = y := by
    rw [lift, clock, Real.cos_arccos hz.1.le hz.2.le]
    unfold zeta
    price +ideal only [width h]
  have dz : HasDerivAt (zeta a) (-(2/(a.far-a.base))) y := by
    unfold zeta
    simpa using! ((((hasDerivAt_id' y).sub_const a.base).const_mul 2).div_const
      (a.far-a.base)).const_sub 1
  have d₁ := (Real.hasDerivAt_arccos hz.1.ne' hz.2.ne).comp y dz
  have d₂ := hc.integral_hasDerivAt 0 (clock a y)
  convert! d₂.comp (h := clock a) y d₁ using 1
  rw [rate, rt]
  have re : -a.V y = ratio a y * ((a.far-a.base)^2/4 * (1-zeta a y ^ 2)) := by
    unfold zeta
    price +ideal only [width h, ratio_eq h y]
  rw [re, Real.sqrt_mul (ratio_pos h y (Ioo_subset_Icc_self hy)).le,
    Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq (width h).le]
  rw [show Real.sqrt 4 = 2 by price, mul_inv, mul_inv, inv_div]
  ring

lemma angle_lower (hc : Continuous (rate a)) (hΓ : Continuous (angle a)) :
    -Real.log a.κ ≤ 2 * angle a a.far := by
  have ct : Continuous a.arc := continuous_iff_continuousAt.mpr
    fun y => (h.arc_der y).continuousAt
  have m : MonotoneOn (fun y => angle a y - a.arc y) (Icc a.base a.far) := by
    apply mono_c (hΓ.sub ct).continuousOn
    intro y hy
    refine ⟨_, sub_nonneg.mpr ?_, (angle_deriv h hc y hy).sub (h.arc_der y)⟩
    rw [Profile.speed]
    exact inv_anti₀ (Real.sqrt_pos.mpr (neg_pos.mpr (h.neg _ hy)))
      (Real.sqrt_le_sqrt (le_max_right _ _))
  have le : a.base ≤ a.far := by price [width h]
  have u := m (left_mem_Icc.mpr le) (right_mem_Icc.mpr le) le
  price only [u, h.arc_lower, angle_zero a]

omit h

variable {p : ℝ → Profile} {G : ℝ → Pair}

lemma joint (hp : ProfilePath p) (hg : ∀ t, Round (p t) (G t)) :
    Continuous (fun x : ℝ × ℝ => rate (p x.1) x.2) ∧
    Continuous (fun x : ℝ × ℝ => angle (p x.1) x.2) := by
  have b : Continuous (fun x : ℝ × ℝ => (p x.1).base) := (hp.c _).comp continuous_fst
  have f : Continuous (fun x : ℝ × ℝ => (p x.1).far) := ((hp.c _).neg).comp continuous_fst
  have w := f.sub b
  have wn (x : ℝ × ℝ) : (p x.1).far - (p x.1).base ≠ 0 := (width (hg _)).ne'
  have l : Continuous (fun x : ℝ × ℝ => lift (p x.1) x.2) :=
    b.add ((w.mul (continuous_const.sub (Real.continuous_cos.comp continuous_snd))).div_const _)
  have r (B : ℝ × ℝ → ℝ) (cb : Continuous B) :
      Continuous (fun x => rise (p x.1) (B x) (lift (p x.1) x.2)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hp.der.comp (continuous_fst.fst.prodMk ((cb.comp continuous_fst).add
      (continuous_snd.mul ((l.sub cb).comp continuous_fst))))
  have hc : Continuous (fun x : ℝ × ℝ => rate (p x.1) x.2) :=
    (((r _ f).sub (r _ b)).div w wn).sqrt.inv₀ fun x => (Real.sqrt_pos.mpr (lift_pos (hg _) _)).ne'
  refine ⟨hc, intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ ?_⟩
  · exact (hc.comp' (X := (ℝ × ℝ) × ℝ) (continuous_fst.fst.prodMk continuous_snd) : _)
  · exact Real.continuous_arccos.comp (continuous_const.sub
      ((continuous_const.mul (continuous_snd.sub b)).div w wn))

lemma choose (hp : ProfilePath p) (hg : ∀ t, Round (p t) (G t))
    (small : ∀ ε > (0 : ℝ), ∃ t, (p t).rate .inner < ε) :
    ∃ t Γ, Winding (p t) Γ := by
  have ⟨cr, ca⟩ := joint hp hg
  let W t := angle (p t) (p t).far
  have r (t) : Continuous (rate (p t)) :=
    (cr.comp' ((continuous_const (y := t)).prodMk continuous_id) : _)
  have a (t) : Continuous (angle (p t)) :=
    (ca.comp' ((continuous_const (y := t)).prodMk continuous_id) : _)
  suffices ∃ t, Real.sin (W t) ≠ 0 by
    obtain ⟨t, ht⟩ := this
    exact ⟨t, _, a t, angle_deriv (hg t) (r t), angle_zero _, ht⟩
  have c : Continuous W := (ca.comp' (continuous_id.prodMk (hp.c .outer).neg) : _)
  let B := W 0 + Real.pi / 2
  obtain ⟨t, ht⟩ := small (Real.exp (-(2 * B))) (Real.exp_pos _)
  have log := Real.log_lt_log (hg t).positive ht
  rw [Real.log_exp] at log
  have step : B ∈ Icc (W 0) (W t) :=
    ⟨le_add_of_nonneg_right (by positivity), by
      unfold W; price! only [log, angle_lower (hg t) (r t) (a t)]⟩
  obtain ⟨u, hu⟩ := intermediate_value_univ 0 t c step
  by_cases e : Real.sin (W 0) = 0
  · refine ⟨u, ?_⟩
    rw [hu, Real.sin_add_pi_div_two]
    price only [e, Real.sin_sq_add_cos_sq (W 0)]
  · exact ⟨0, e⟩

end Wind
end Winding

/-! ## Great-circle sweep along one leg -/

open Model
open scoped Matrix

def height (M : Model) (r : ℝ) := M.d * M.Y r

/-- Back-rotate about the angular momentum. -/
def back (j n : X 3) (φ : ℝ) :=
  Real.cos φ • n - Real.sin φ • (ang j ⨯₃ n)

section
variable {M : Model} {z : Phase 3}

/-- Phase on a zero energy non-generator ray. -/
structure Point (M : Model) (z : Phase 3) : Prop where
  ball : len z.1 ≤ 1
  zero : M.e z = 0
  angular : J z ≠ 0

namespace Point

variable (p : Point M z)
include p

lemma pos_ne : z.1 ≠ 0 := by
  intro h; exact p.angular (by simp [J, h])

lemma mom_ne : z.2 ≠ 0 := by
  intro h; exact p.angular (by simp [J, h])

lemma range : len z.1 ∈ Ioc 0 1 := ⟨len_pos.mpr p.pos_ne, p.ball⟩

lemma above : 0.25 < len z.1 := by
  by_contra! le
  have c := M.constraint p.range p.mom_ne
  rw [p.zero, ← len_sq_dot] at c
  price only [c, len_pos.mpr p.angular, M.W_nonneg p.range le]

lemma height_mem : height M (len z.1) ∈ Ioo M.a.base M.a.far := by
  have lo : M.c < M.Y (len z.1) := M.Y_zero ▸ M.Y_mono hrad p.range p.above
  have hi : M.Y (len z.1) < -(M.a.c M.s.other) := M.Y_lt p.range
  unfold height d Profile.base Profile.far
  change M.a.c M.s < M.Y _ at lo
  cases e : M.s <;> simp only [e, Side.sign, Side.other] at lo hi ⊢ <;> price only [lo, hi]

lemma R_eq : M.R z = Real.sqrt (- M.W (len z.1)) * len (J z) := by
  price only [M.constraint_R p.range p.mom_ne, p.zero, M.oriented p.range p.mom_ne,
    M.W_neg p.range p.above, len_pos.mpr p.angular]

lemma R_pos : 0 < M.R z := by
  rw [p.R_eq]
  exact mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr (M.W_neg p.range p.above)))
    (len_pos.mpr p.angular)

lemma radial : ang z.1 ⬝ᵥ (M.rhs₀ z).1 ≠ 0 := by
  have u := M.radial_speed p.range p.mom_ne
  rw [fderiv_len p.pos_ne] at u
  rw [ang, smul_dotProduct, smul_eq_mul]
  price only [u, M.dsq, p.R_pos, M.B_pos p.range p.mom_ne]

lemma moved {s t} (h : M.Seg s t z) : Point M (M.ray s t z) :=
  ⟨h.ball, h.energy.trans p.zero, h.angular.symm ▸ p.angular⟩

end Point
end

section
variable {M : Model} {z : Phase 3} (p : Point M z)
  {Γ : ℝ → ℝ} (w : Winding M.a Γ) {s t : ℝ}
include p w

lemma deriv_angle (h : M.Seg s t z) :
    HasDerivAt (fun u => Γ (height M (len (M.ray s u z).1)))
      (len (J z) / M.B (M.ray s t z)) t := by
  let v := M.ray s t z
  have q : Point M v := p.moved h
  have d₁ := (h.y_der q.range.1).const_mul M.d
  convert! (w.deriv _ q.height_mem).comp t
    (h := fun u => height M (len (M.ray s u z).1)) d₁ using 1
  change len (J z) / M.B v =
    (Real.sqrt (- M.W (len v.1)))⁻¹ * (M.d * (M.d * M.R v / M.B v))
  rw [q.R_eq, ← h.angular]
  have hn := Real.sqrt_pos.mpr (neg_pos.mpr (M.W_neg q.range q.above))
  price! +ideal only [hn, M.dsq]

omit p w in
private lemma back_step {n : ℝ → X 3} {φ : ℝ → ℝ} {c : ℝ} {j : X 3}
    (hj : j ≠ 0) (dn : HasDerivAt n (c • (ang j ⨯₃ n t)) t)
    (dφ : HasDerivAt φ c t) (orth : ang j ⬝ᵥ n t = 0) :
    HasDerivAt (fun u => back j (n u) (φ u)) 0 t := by
  have dx : HasDerivAt (fun u => ang j ⨯₃ n u) (ang j ⨯₃ (c • (ang j ⨯₃ n t))) t :=
    (crossCLM (ang j)).hasFDerivAt.comp_hasDerivAt _ dn
  have sq : ang j ⬝ᵥ ang j = 1 := by rw [← len_sq_dot, len_ang hj, one_pow]
  rw [map_smul, cross_cross_eq_smul_sub_smul', orth, sq] at dx
  convert! (dφ.cos.smul dn).sub (dφ.sin.smul dx) using 1
  module

lemma deriv_back (h : M.Seg s t z) :
    HasDerivAt (fun u => back (J z) (ang (M.ray s u z).1)
      (Γ (height M (len (M.ray s u z).1)))) 0 t := by
  refine back_step p.angular ?_ (deriv_angle p w h) ?_
  · convert! h.angle_der (p.moved h).range.1 using 1
    conv_rhs => arg 2; arg 1; rw [← len_smul_ang (J z)]
    rw [map_smul, LinearMap.smul_apply]
    rw [smul_smul, div_eq_inv_mul]
  · rw [← h.angular, ang, smul_dotProduct, dotProduct_comm, ang, smul_dotProduct, J]
    rw [dot_self_cross]; simp

lemma carry (h : M.Seg s t z) :
    back (J z) (ang z.1) (Γ (height M (len z.1))) =
    back (J z) (ang (M.ray s t z).1) (Γ (height M (len (M.ray s t z).1))) := by
  have c := const_end (fun t ht => deriv_back p w (h.sub ht))
  rw [M.self] at c
  exact c.symm

lemma reach (h : ∀ᶠ t in infinity M.s, M.Seg s t z) :
    back (J z) (ang z.1) (Γ (height M (len z.1))) =
    back (J z) (M.label s z) (Γ (M.d * M.c)) := by
  have cy : ContinuousAt (height M) 0.25 :=
    continuousAt_const.mul (M.regY hrad).continuousAt
  have b : Continuous (fun x : X 3 × ℝ => back (J z) x.1 x.2) :=
    ((Real.continuous_cos.comp continuous_snd).smul continuous_fst).sub
      ((Real.continuous_sin.comp continuous_snd).smul
        ((crossCLM (ang (J z))).continuous.comp continuous_fst))
  have a := M.tends_ang s p.ball p.mom_ne
  have r := cy.tendsto.comp (M.tends_len s p.ball p.mom_ne)
  rw [show height M 0.25 = M.d*M.c by rw [height, M.Y_zero]] at r
  apply tendsto_nhds_unique tendsto_const_nhds (f := fun _ => _) (l := infinity M.s)
  have i := (b.tendsto _).comp (a.prodMk_nhds ((w.cont.tendsto _).comp r))
  exact i.congr' (h.mono fun _ ht => (carry p w ht).symm)

end

/-! ## Sphere flight across both legs -/

structure Flight where
  a : Profile
  g : Pair
  Γ : ℝ → ℝ
  z : Phase 3
  rnd : Round a g
  wind : Winding a Γ
  run : Run g both z

namespace Flight

variable (F : Flight)

abbrev I := F.rnd.core
abbrev O := F.rnd.cap
abbrev exits := F.run.exits
abbrev start := birth F.g 0 F.z
abbrev fresh := newborn F.g 0 F.z
abbrev χ := F.O.κ
abbrev j := J F.z
abbrev north := pastLabel F.g both 0 F.z
abbrev target := futureLabel F.g both 0 F.z
abbrev ray := tail F.g F.z
abbrev g₀ := F.O.G

lemma seed_inner : band F.g F.z .inner 0 = F.z := F.I.self _ _

lemma seed_outer : F.ray F.start = F.fresh := F.O.self _ _

lemma newborn_len : len F.fresh.1 = 1 := by
  rw [← F.seed_outer]
  exact (F.exits.birth_iff F.rnd.g3 le_rfl).mpr rfl

lemma nonzero : F.j ≠ 0 := by
  -- Check at birth on outer leg, where the potential is strictly negative.
  let z := F.ray F.start
  have ht : Window F.g .outer 0 F.start F.z := le_rfl
  have hz : F.O.e z = 0 := F.run.energy ht
  have hr : len z.1 = 1 := (F.exits.birth_iff F.rnd.g3 le_rfl).mpr rfl
  have ha : len z.1 ∈ Ioc 0 1 := by price
  have hv : z.2 ≠ 0 := (F.rnd.cap_seg F.exits le_rfl).ne
  have hW := F.O.W_neg ha (by price)
  have hZ : F.O.Z z ≠ 0 := fun h => (F.O.outgoing ha hv h).2.2.ne' hz
  change J F.z ≠ 0
  rw [← F.rnd.through_J F.exits ht]
  change J z ≠ 0
  intro hj
  have c := F.O.constraint ha hv
  rw [hz, hj] at c
  simp [hZ, hW.ne] at c

variable {s : Side} {t : ℝ}

lemma point (ht : Window F.g s 0 t F.z) : Point (F.rnd.on s) (band F.g F.z s t) :=
  ⟨F.exits.mem F.rnd.g3 ht, F.run.energy ht, fun he =>
    F.nonzero ((F.rnd.through_J F.exits ht).symm.trans he)⟩

lemma core : Point F.I F.z := by
  have ht : Window F.g .inner 0 0 F.z := F.exits.lt.le
  simpa only [F.seed_inner] using F.point ht

lemma cap : Point F.O F.fresh := by
  rw [← F.seed_outer]
  exact F.point (s := .outer) (t := F.start) le_rfl

lemma fresh_J : J F.fresh = F.j := F.rnd.birth_J F.exits

lemma ray_J (ht : F.start ≤ t) : J (F.ray t) = F.j := F.rnd.through_J F.exits (s := .outer) ht

lemma target_mem : F.target ∈ shell 3 := F.O.label_mem _ F.cap.ball F.cap.mom_ne

lemma north_dot : F.north ⬝ᵥ F.j = 0 := F.I.orthogonal_J _ F.core.ball F.core.mom_ne

lemma target_dot : F.target ⬝ᵥ F.j = 0 := by
  rw [← F.fresh_J]
  exact F.O.orthogonal_J _ F.cap.ball F.cap.mom_ne

lemma wind_eq : F.north = back F.j F.target (F.Γ F.a.far) := by
  let t := Noether.rim F.g 0 F.z
  let v := F.I.ray 0 t F.z
  have hI : ∀ᶠ t in atBot, F.I.Seg 0 t F.z := by
    filter_upwards [eventually_le_atBot _] with t ht
    exact F.rnd.core_seg F.exits ht
  have hO : ∀ᶠ t in atTop, F.O.Seg F.start t F.fresh := by
    filter_upwards [eventually_ge_atTop _] with t ht
    exact F.rnd.cap_seg F.exits ht
  have sw := Noether.switch F.rnd.g3 F.exits
  have m : F.I.Seg 0 t F.z := sw.seg
  have dI : F.I.d = 1 := by change - -1 = (1 : ℝ); simp
  have dO : F.O.d = -1 := rfl
  have e : F.north = back F.j (ang v.1) (F.Γ (height F.I (len v.1))) := by
    rw [← carry F.core F.wind m, reach F.core F.wind hI, dI, one_mul,
      show F.I.c = F.a.base from rfl, F.wind.start]
    simp [back]
  have eq : height F.I (len v.1) = height F.O (len F.fresh.1) := by
    rw [height, height, dI, dO, F.newborn_len, F.O.Y_one,
      show len v.1 = 0.5 from sw.half, one_mul, neg_one_mul, neg_neg]
    rfl
  have an : ang F.fresh.1 = ang v.1 := sw.angle
  rw [e, eq, ← an, ← F.fresh_J, reach F.cap F.wind hO, dO, neg_one_mul]
  rfl

lemma target_cross : F.north ⨯₃ F.target ≠ 0 := by
  have m := dot_of_mem_shell F.target_mem
  have dot : ang F.j ⬝ᵥ F.target = 0 := by
    rw [ang, smul_dotProduct, dotProduct_comm, F.target_dot]; simp
  rw [F.wind_eq, back, map_sub, LinearMap.sub_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply,
    cross_cross_eq_smul_sub_smul, dot, m]
  simpa [F.wind.ne] using ne_zero_of_mem_shell (ang_mem F.nonzero)

lemma gap (t) (ht : F.start ≤ t) : 0 < gapOut F.g both 0 F.z t := by
  exact sub_pos.mpr (F.point (s := .outer) ht).above

lemma tends : Tendsto (fun t => dir (F.ray t)) atTop (𝓝 (F.O.pole F.target)) :=
  F.O.tends_dir _ F.cap.ball F.cap.mom_ne

lemma tends_x : Tendsto (fun t => (F.ray t).1) atTop (𝓝 ((0.25 : ℝ) • F.target)) :=
  (F.tends.fst_nhds : _)

end Flight

lemma projects₂ {P : Plane} {u v : Phase 3} (hu : u ∈ P) (hv : v ∈ P)
    (hi : LinearIndependent ℝ ![u.1, v.1]) : Projects 2 P := by
  refine ⟨![u, v], fun i => ?_, linearIndependent_fin2.mpr (linearIndependent_fin2.mp hi)⟩
  fin_cases i
  · exact hu
  · exact hv

lemma independent₂ {u v k : X 3} (hu : k ⬝ᵥ u ≠ 0) (hv : k ⬝ᵥ v = 0) (h : v ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  refine linearIndependent_fin2.mpr ⟨h, fun c (e : c • v = u) => hu ?_⟩
  rw [← e, dotProduct_smul, hv, smul_zero]

namespace Flight

variable (F : Flight)

lemma rank (s : Side) (t : ℝ) (ht : Window F.g s 0 t F.z) :
    Projects 1 (fan F.g both F.z s t) := by
  refine ⟨fun _ => _, fun _ => F.run.time ht, linearIndependent_unique_iff.mpr ?_⟩
  intro h
  exact (F.point ht).radial (by
    rw [show ((F.rnd.on s).rhs₀ _).1 = _ from h, dotProduct_zero])

lemma spin_mem {t : ℝ} (ht : F.start ≤ t) :
    spin F.north (F.ray t) ∈ fan F.g both F.z .outer t := by
  refine ⟨spin F.north F.z, ⟨?_, ?_⟩,
    F.rnd.through_spin F.exits (s := .outer) ht F.north⟩
  · exact (F.I.spin_kernel_iff 0 F.core.ball F.core.mom_ne F.north).mpr (cross_self F.north)
  · change F.z.2 ⬝ᵥ (F.north ⨯₃ F.z.1) = 0
    rw [triple_product_permutation]
    exact F.north_dot

lemma lives : Lives F.g both F.z := by
  refine ⟨_, F.spin_mem le_rfl, ?_⟩
  change spin F.north (F.ray F.start) ∉ F.O.kernel F.start (F.ray F.start)
  rw [F.seed_outer, F.O.spin_kernel_iff _ F.cap.ball F.cap.mom_ne]
  exact F.target_cross

lemma full : ∀ᶠ t in atTop, Projects 2 (fan F.g both F.z .outer t) := by
  have c : Tendsto (fun t => F.north ⨯₃ (F.ray t).1) atTop
      (𝓝 ((0.25 : ℝ) • (F.north ⨯₃ F.target))) := by
    rw [← map_smul]
    exact ((crossCLM F.north).continuous.tendsto _).comp F.tends_x
  filter_upwards [eventually_ge_atTop F.start,
    c.eventually_ne (smul_ne_zero (by norm_num) F.target_cross)] with t ht hn
  have ht' : Window F.g .outer 0 t F.z := ht
  exact projects₂ (F.run.time ht') (F.spin_mem ht)
    (independent₂ (F.point ht').radial (Model.ang_cross _ F.north) hn)

end Flight

/-! ## Linear geometry at a terminal lift

Lowercase p, q refer to *spatial* momenta here; positive-energy branch
and symplectic sign follow Geo.Ray. The velocity at the spherical cap
lift vanishes, but the outgoing frequency rate is positive.
-/

abbrev L (h : Horizon) := horLift .outer h 0
abbrev L₀ := L sphereH
abbrev ham (g : GField) := H g 0 0
abbrev Rhs (g : GField) := rhs g 0 0
abbrev Λ (g : GField) := Ray.rate g 0
def apex (θ : X 3) : Phase 3 := ((0.25 : ℝ) • θ, θ)

namespace Flight
variable (F : Flight)

/-- Anticipated first-order momentum displacement from horizon at
unit frequency, scaled by actual frequency. -/
def tilt (θ : X 3) := (4:ℝ) • (F.j ⨯₃ θ)
abbrev k := F.tilt F.target
abbrev apexX := apex F.target
abbrev k' : Phase 3 := (0, F.k)

def drift := -ang F.k
def A := fderiv ℝ (Rhs F.g₀) F.apexX F.k'
def B := fderiv ℝ L₀ F.target F.drift
def E := F.k ⬝ᵥ F.A.1
def D := -(F.k ⬝ᵥ F.B.1)

/-- Product μ times frequency where we will test the crossing. -/
def threshold := 0.75 * F.E / F.D

lemma pole (θ : X 3) : F.O.pole θ = apex θ := by
  unfold Model.pole
  rw [show F.O.s.sign = 1 from rfl, one_smul]; rfl

lemma chi_pos : 0 < F.χ := F.O.rate_pos

section
variable {θ : X 3} (h : θ ∈ shell 3)
include h

lemma radius : len (apex θ).1 = 0.25 := by
  norm_num [apex, len_smul, len_of_mem_shell h]

lemma radius_ne : (apex θ).1 ≠ 0 := by
  exact len_pos.mp (by rw [radius h]; norm_num)

lemma ang_eq : ang (apex θ).1 = θ := (ang_smul (by norm_num : (0:ℝ)<0.25) _).trans (ang_of_mem h)

lemma good : Ray.Good F.g₀ 0 0 (apex θ) :=
  F.O.rayGood (z := apex θ) (by rw [radius h]; norm_num) (ne_zero_of_mem_shell h) 0

lemma rhs_pole : Rhs F.g₀ (apex θ) = (0, F.χ • θ) := by
  rw [← F.pole]
  have e := F.O.pole_rhs (F.O.pole_r h) (F.O.pole_ne h) (F.O.pole_e h)
  rw [show F.O.s.sign = 1 from rfl, one_mul, show (F.O.pole θ).2 = θ by rw [F.pole]; rfl] at e
  exact e

lemma rate_pole : Λ F.g₀ (apex θ) = F.χ := by
  change (θ ⬝ᵥ (Rhs _ _).2) / len θ ^ 2 = _
  rw [F.rhs_pole h, len_of_mem_shell h]
  simp [dotProduct_smul, dot_of_mem_shell h]

lemma dH_pole (w) : fderiv ℝ (ham F.g₀) (apex θ) w = -(F.χ * (θ ⬝ᵥ w.1)) := by
  rw [← omega_hamil]
  change omega w (Rhs F.g₀ (apex θ)) = _
  rw [F.rhs_pole h, omega_flip, omega_vertical, smul_dotProduct]; rfl

end

include F in
lemma lift {x : X 3} (hx : x ≠ 0) : L₀ x = apex (ang x) := (F.O.lift 0 hx).trans (F.pole _)

lemma target_ne : F.target ≠ 0 := ne_zero_of_mem_shell F.target_mem

lemma k_dot : F.target ⬝ᵥ F.k = 0 := by
  rw [k, tilt, dotProduct_smul, dot_cross_self, smul_zero]

lemma k_ne : F.k ≠ 0 := by
  unfold k tilt
  refine smul_ne_zero (by norm_num) (fun h => F.nonzero ?_)
  have e := cross_cross_eq_smul_sub_smul F.j F.target F.target
  rw [h, dot_of_mem_shell F.target_mem, dotProduct_comm, F.target_dot] at e
  simpa using e.symm

lemma drift_shell : F.drift ∈ shell 3 := neg_mem_shell.mpr (ang_mem F.k_ne)

lemma tangent : F.target ⬝ᵥ F.drift = 0 := by
  rw [drift, dotProduct_neg, ang, dotProduct_smul, F.k_dot]; simp

lemma diff_rhs : DifferentiableAt ℝ (Rhs F.g₀) F.apexX := by
  exact ((F.good F.target_mem).reg_rhs.chain (f := fun z => (0, z)) (x := F.apexX)
    (by est)).diff1

lemma E_pos : 0 < F.E := by
  have i := (Moves.const _ _ F.apexX.1).pair (Moves.id F.target F.k)
  let g := F.g₀ (event 0 F.apexX)
  have a : Moves (fun p => (Rhs F.g₀ (F.apexX.1, p)).1) F.target F.k _ F.A.1 :=
    (i.trans (.of_diff F.diff_rhs)).fst
  have p : Moves (speed g 0) _ _ _ _ := a.congr (by
    filter_upwards [eventually_ne_nhds F.target_ne] with p hp
    have h : len F.apexX.1 ≤ 1 := by rw [radius F.target_mem]; norm_num
    have q : Ray.Good F.g₀ 0 0 (F.apexX.1, p) := F.O.rayGood (z := (F.apexX.1, p)) h hp 0
    exact q.rhs_fst.symm)
  rw [E, ← p.velocity]
  refine speed_pos ?_ F.target_ne (fun c he => F.k_ne ?_)
  · exact F.O.temp (by rw [radius F.target_mem]; norm_num) _
  · have h := F.k_dot
    rw [he, dotProduct_smul, dot_of_mem_shell F.target_mem, smul_eq_mul, mul_one] at h
    rw [he, h, zero_smul]

lemma push_lift (v : X 3) :
    Moves L₀ F.target v F.apexX (apex (tanPart F.target v)) := by
  have n := Moves.of_diff (v := v) (differentiableAt_ang F.target_ne)
  rw [ang_of_mem F.target_mem, fderiv_ang_of_mem F.target_mem] at n
  have p := ((Moves.const _ _ (0.25:ℝ)).smul n).pair n
  rw [zero_smul, add_zero] at p
  refine p.congr ?_
  filter_upwards [eventually_ne_nhds F.target_ne] with x hx
  exact F.lift hx

lemma B_eq : F.B = apex F.drift := by
  rw [B, (F.push_lift _).velocity, tanPart_of_dot F.tangent]

lemma D_pos : 0 < F.D := by
  rw [D, F.B_eq]; change 0 < -(F.k ⬝ᵥ ((0.25:ℝ) • F.drift))
  rw [dotProduct_smul, drift, dotProduct_neg, ang, dotProduct_smul, ← len_sq_dot]
  simp only [smul_eq_mul]
  price only [len_pos.mpr F.k_ne]

lemma threshold_pos : 0 < F.threshold := div_pos (mul_pos (by norm_num) F.E_pos) F.D_pos

def signal (ρ : ℝ) : Phase 3 := F.A + ρ • F.B - F.χ • F.k'

lemma signal_dot_pos {ρ : ℝ} (hle : ρ ≤ F.threshold) :
    0 < F.k ⬝ᵥ (F.signal ρ).1 := by
  rw [signal]; simp only [k', Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
    smul_zero, sub_zero, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h := (le_div_iff₀ F.D_pos).mp hle
  unfold D E at h
  price! only [h, show 0 < F.k ⬝ᵥ F.A.1 from F.E_pos]

lemma omega_signal (v : X 3) (ρ : ℝ)
    (e : omega (F.signal ρ) (fderiv ℝ L₀ F.target v) = 0) :
    F.k ⬝ᵥ (fderiv ℝ L₀ F.target v).1 = 0 := by
  let w := fderiv ℝ L₀ F.target v
  have vw : Moves L₀ F.target v F.apexX w :=
    (F.push_lift _).change rfl (F.push_lift _).velocity.symm
  have dx := (vw.trans (.of_diff F.diff_rhs)).fst
  have dz := dx.eq (Moves.const _ _ 0) (by
    filter_upwards [eventually_ne_nhds F.target_ne] with x hx
    rw [F.lift hx, F.rhs_pole (ang_mem hx)])
  have ha : CAt 2 (ham F.g₀) F.apexX :=
    (F.good F.target_mem).reg_H.chain (f := fun z => (0, z)) (x := F.apexX) (by est)
  have a := inf_symplectic ha F.k' w
  change omega F.A w + omega (0, F.k) (fderiv ℝ (Rhs F.g₀) F.apexX w) = 0 at a
  rw [omega_vertical, dz, dotProduct_zero, add_zero] at a
  have b : omega F.B w = 0 :=
    (F.O.horizon 2).omega_lift le_rfl (mem_univ 0) F.target_ne F.drift v
  change omega (F.signal _) w = 0 at e
  rw [signal, omega_sub_L, omega_add_L, omega_smul_L, omega_smul_L, a, b,
    mul_zero, add_zero, sub_eq_zero, k', omega_vertical] at e
  exact (mul_eq_zero.mp e.symm).resolve_left F.chi_pos.ne'

lemma negative : F.E/2 - F.threshold*F.D < 0 := by
  unfold threshold; price only [F.D_pos, F.E_pos]

end Flight

/-! ## Defect calculus at fixed spatial scale

We have O(μ) estimates for the perturbation of the metric and horizon
on a fixed ring about radius .25. They propagate to all smooth phase
space expressions used below. In particular, for an expression vanishing
identically on the reference, after division by μ we get a limit depending
only on the limiting phase point (`Shadow.lead`).
-/

section
abbrev Tiny := { val : ℋ ℝ // Cv val 0 }

variable {E F G ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Shadow (a : Tiny) (k : ℕ∞) (f : ℋ (E → F)) (f₀ : E → F) (p : E) : Prop where
  reg : CAt (k+1) f₀ p
  err {x : ℋ E} : Cv x p → ordinary.Sym k (fun y => f y - f₀ y) x (fun _ => 1) a.val

namespace Shadow
open scoped Dominance EO

variable {a : Tiny} {k l : ℕ∞} {f : ℋ (E → F)} {f₀ : E → F} {p : E} {x : ℋ E}
  (h : Shadow a k f f₀ p)

lemma fixed (h : CAt (k+1) f₀ p) : Shadow a k f₀ f₀ p :=
  ⟨h, fun _ => by simp only [sub_self]; exact Gauge.Sym.zero⟩

lemma id (a : Tiny) (k : ℕ∞) (p : E) : Shadow a k (fun y => y) (fun y => y) p :=
  fixed (by est)

include h

lemma lower (hl : l ≤ k) : Shadow a l f f₀ p :=
  ⟨h.reg.lower (by enat_omega), fun c => (h.err c).lower hl⟩

lemma refJet (c : Cv x p) : CvJet k f₀ x f₀ p :=
  CvJet.fixed (h.reg.lower (by enat_omega)) c

lemma jet (c : Cv x p) : CvJet k f x f₀ p :=
  (h.refJet c).perturb_sym (h.err c) a.property

lemma cv (c : Cv x p) : Cv (f x) (f₀ p) :=
  (h.jet c).val

lemma pair {g : ℋ (E → G)} {g₀ : E → G} (hg : Shadow a k g g₀ p) :
    Shadow a k (fun y => (f y, g y)) (fun y => (f₀ y, g₀ y)) p :=
  ⟨h.reg.prodMk hg.reg, fun c => (h.err c).prodMk (hg.err c)⟩

omit h in
lemma pi [Fintype κ] {g : ℋ (E → κ → F)} {g₀ : E → κ → F}
    (hg : ∀ i, Shadow a k (fun y => g y i) (fun y => g₀ y i) p) : Shadow a k g g₀ p :=
  ⟨contDiffAt_pi.mpr (fun i => (hg i).reg),
    fun c => Gauge.Sym.pi fun i => (hg i).err c⟩

lemma pd (i : ι) (hl : l + 1 ≤ k) : Shadow a l (pd i f) (pd i f₀) p := by
  refine ⟨h.reg.pd i (by enat_omega), fun {x} c => ?_⟩
  have b := (h.err c).pd i hl
  simp only [mul_one] at b
  refine b.congr ?_
  have hk : (↑(1:ℕ) : ℕ∞) ≤ k := by enat_omega
  evt [(h.jet c).uc _ hk, (h.refJet c).uc _ hk] with hf hg
  filter_upwards [hf.ev (by simp), hg.ev (by simp)] with y hf hg
  exact (pd_sub i hf.diff1 hg.diff1).symm

variable [Fintype ι]

lemma chain [Axes F κ] [Fintype κ]
    {g : ℋ (F → G)} {g₀ : F → G} (hg : Shadow a k g g₀ (f₀ p)) :
    Shadow a k (fun y => g (f y)) (fun y => g₀ (f₀ y)) p := by
  refine ⟨hg.reg.chain h.reg, fun c => ?_⟩
  have b := (h.jet c).sym.drift
  have d := h.refJet c
  have d₁ := (hg.err (h.cv c)).comp b.fits_one
  have d₂ := (h.err c).comp_sub_one b d.sym.drift fun _ hz =>
    (CvJet.fixed hg.reg (cv_segment d.val (h.cv c) hz)).sym.drift
  simpa only [Function.comp_def, sub_add_sub_cancel] using d₁.add d₂

lemma post [FiniteDimensional ℝ F] (g : F → G) (hg : CAt (k+1) g (f₀ p)) :
    Shadow a k (fun y => g (f y)) (fun y => g (f₀ y)) p := by
  let := Axes.ofBasis (Module.finBasis ℝ F)
  exact h.chain (fixed hg)

lemma act [FiniteDimensional ℝ F] {v : ℋ (E → E)} {v₀ : E → E}
    (hv : Shadow a l v v₀ p) (hl : l + 1 ≤ k) :
    Shadow a l (fun y => fderiv ℝ f y (v y)) (fun y => fderiv ℝ f₀ y (v₀ y)) p := by
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  have d : Shadow a l (fun y i => StableAttractors.pd i f y) (fun y i => StableAttractors.pd i f₀ y) p :=
    pi fun i => h.pd i hl
  have z := (hv.pair d).post (fun t => ∑ i, Axes.coord i t.1 • t.2 i) (by est)
  simp_rw [← fderiv_eq_sum] at z
  exact z

lemma lead [ProperSpace F] (hk : 1 ≤ k) (vanish : ∀ᶠ z in 𝓝 p, f₀ z = 0) :
    ∃ b, ∀ {x : ℋ E}, Cv x p → Cv (a.val⁻¹ • f x) b := by
  have d {x : ℋ E} (c : Cv x p) : ordinary.Sym k f x (fun _ => 1) a.val := by
    refine (h.err c).congr ?_
    evt [c.ev vanish.eventually_nhds] with hc
    filter_upwards [hc] with z hz
    rw [hz, sub_zero]
  have w : ordinary.Dom (a.val⁻¹ • f p) 1 := by dominance only [(d cv_const).val]
  obtain ⟨b, cb⟩ := w.exists_cv
  refine ⟨b, fun {x} c => cb.nearC ?_⟩
  have v : ordinary.Dom (f x - f p) (a.val * ‖x-p‖) := by
    refine Gauge.dom_segment fun z hz => ?_
    have m := d (cv_segment cv_const c hz)
    refine ⟨m.uc.diff hk, fun i => ?_⟩
    simpa using (m.pd i (l := 0) (by simpa)).val
  simp_rw [← smul_sub]
  have n : Cv ‖x-p‖ 0 := by simpa using (c.subC (Cv.constC p)).normC
  exact Gauge.Dom.cv_zero (by dominance only [v]) n

lemma secant {y : ℋ E} {c : ℋ ℝ} {v : E} (hk : 1 ≤ k) (cx : Cv x p) (cy : Cv y p)
    (hv : Cv (c • (y-x)) v) : Cv (c • (f y - f x)) (fderiv ℝ f₀ p v) :=
  CvJet.secant (fun _ => (h.lower hk).jet) cx cy hv

end Shadow
end

/-! ## Exact identities at a stationary lift -/

def slip (g : GField) (h : Horizon) (x : X 3) : Phase 3 :=
  drhs g 0 (L h x)

def angVel (g : GField) (h : Horizon) (x : X 3) : X 3 :=
  deriv (fun t => horFlow .outer g h 0 t x) 0

def bias (h : Horizon) (x : X 3) : X 3 := J (L h x)

/-- Adjusted angular momentum. -/
def K (h : Horizon) (z : Phase 3) := J z - freq z • bias h z.1

/-- Its Lie derivative along the null rays. -/
def LK (g : GField) (h : Horizon) (z : Phase 3) :=
  fderiv ℝ (K h) z (Rhs g z)

lemma K_dil (h : Horizon) (z : Phase 3) {a : ℝ} (ha : 0 ≤ a) :
    K h (dil a z) = a • K h z := by
  rw [K, K, freq_dil ha]
  simp [J, dil, mul_smul, smul_sub]

lemma K_along {g : GField} {h : Horizon} {z : ℝ → Phase 3} {t : ℝ}
    (hz : HasDerivAt z (Rhs g (z t)) t) (hf : 0 < freq (z t))
    (hd : DifferentiableAt ℝ (K h) (dir (z t))) :
    HasDerivAt (fun s => K h (z s)) (freq (z t) • LK g h (dir (z t))) t := by
  let u (s) := dil (freq (z t))⁻¹ (z s)
  have hu : HasDerivAt u (Rhs g (u t)) t := by
    unfold u Rhs
    rw [rhs_dil g (inv_pos.mpr hf)]
    exact hz.fst_val.prodMk (hz.snd_val.const_smul (freq (z t))⁻¹)
  change DifferentiableAt ℝ _ (u t) at hd
  refine ((hd.hasFDerivAt.comp_hasDerivAt t hu).const_smul (freq (z t))).congr_of_eventuallyEq ?_
  filter_upwards with s
  dsimp only [Function.comp_apply, Pi.smul_apply, u]
  rw [K_dil _ _ (inv_nonneg.mpr hf.le), smul_inv_smul₀ hf.ne']

structure Coast (g : GField) (h : Horizon) : Prop where
  side : GoodSide 2 .outer g
  hor : IsHorizon 2 .outer g univ h
  css : ∀ t, Periodic h t

namespace Coast

variable {g : GField} {h : Horizon} {x : X 3} (c : Coast g h) (hx : x ≠ 0)
include c hx

lemma freq_eq : freq (L h x) = 1 := c.hor.freq_lift (by decide) trivial hx

lemma flows (t) : Flows g 0 0 t (L h x) := (c.hor.segment_lift c.side 0 t hx).flows

lemma carry (t) : dflow g 0 t (L h x) = L h (horFlow .outer g h 0 t x) := by
  rw [L, c.hor.dflow_lift c.side _ _ hx]
  have e := (c.css t).lift .outer 0
  rw [zero_add] at e
  rw [e]

lemma zeroK : K h (L h x) = 0 := by
  have e : L h (L h x).1 = L h x :=
    c.hor.lift_eq trivial (c.hor.lift_mem _ hx)
  rw [K, bias, e, c.freq_eq hx, one_smul, sub_self]

lemma zeroLK (hd : DifferentiableAt ℝ (K h) (L h x)) : LK g h (L h x) = 0 := by
  set z := L h x
  have d : HasDerivAt (fun t => K h (flow g 0 0 t z)) (LK g h z) 0 := by
    conv => arg 2; rw [← flow_self (G := g) (μ := 0) (s := 0) (z := z)]
    have a : DifferentiableAt ℝ (K h) (flow g 0 0 0 z) := by rwa [flow_self]
    exact a.hasFDerivAt.comp_hasDerivAt _ (c.flows hx 0).hasDerivAt
  refine d.unique ((hasDerivAt_const 0 (0:X 3)).congr_of_eventuallyEq ?_)
  filter_upwards with t
  rw [← dil_dir (flow g 0 0 t z), K_dil _ _ (c.flows hx t).freq_pos.le]
  change _ • K h (dflow g 0 t (L h x)) = 0
  rw [c.carry hx, c.zeroK (ne_zero_of_mem_shell (c.hor.flow_mem c.side 0 t hx)), smul_zero]

lemma slip_eq : slip g h x = fderiv ℝ (L h) (ang x) (angVel g h x) := by
  let φ (t) := horFlow .outer g h 0 t x
  have hφ : φ 0 = ang x := c.hor.flow_self trivial hx
  have dφ : CAt 1 φ 0 :=
    (c.hor.reg_flow c.side 0 0 hx).chain (f := fun t => (0, t, x)) (x := 0) (by est)
  have dL : CAt 1 (L h) (φ 0) := by
    have n := ne_zero_of_mem_shell (c.hor.flow_mem c.side 0 0 hx)
    exact (c.hor.reg_lift le_rfl trivial n).chain
      (f := fun y => (0, y)) (x := φ 0) (by est)
  have d := (c.flows hx 0).deriv_dflow
  rw [dflow_self, dir_of_freq (c.freq_eq hx)] at d
  rw [← hφ]
  refine d.unique ((dL.diff1.hasFDerivAt.comp_hasDerivAt 0 dφ.diff1.hasDerivAt).congr_of_eventuallyEq ?_)
  filter_upwards with t
  exact c.carry hx t

lemma energy : ham g (L h x) = 0 := by
  rw [ham, ← (c.flows hx 0).start.taut_rhs]
  have e : taut (L h x) (slip g h x) = 0 := by
    rw [c.slip_eq hx, L]
    have d := c.hor.taut_lift le_rfl (mem_univ 0) (ne_zero_of_mem_shell (ang_mem hx)) (angVel g h x)
    rwa [c.hor.lift_ang] at d
  simpa [slip, drhs, taut] using e

end Coast

namespace Flight

variable (F : Flight) {θ : X 3}

include F

lemma lift_eq (h : θ ∈ shell 3) : L₀ (apex θ).1 = apex θ := by
  rw [F.lift (radius_ne h), ang_eq h]

lemma bias_zero {x} (hx : x ≠ 0) : bias sphereH x = 0 := by
  change J (L₀ x) = 0
  rw [F.lift hx]
  simp [J, apex]

lemma slip_zero {x} (hx : x ≠ 0) : slip F.g₀ sphereH x = 0 := by
  change Rhs F.g₀ (L₀ x) - Λ F.g₀ (L₀ x) • (0, (L₀ x).2) = 0
  rw [F.lift hx, F.rhs_pole (ang_mem hx), F.rate_pole (ang_mem hx), sub_eq_zero]
  simp [apex]

lemma vanishing (h : θ ∈ shell 3) : ∀ᶠ z in 𝓝 (apex θ), LK F.g₀ sphereH z = 0 := by
  have e : K sphereH =ᶠ[𝓝 (apex θ)] J := by
    filter_upwards [continuousAt_fst.eventually_ne (radius_ne h)] with z hz
    rw [K, F.bias_zero hz, smul_zero, sub_zero]
  have hx : ∀ᶠ z in 𝓝 (apex θ), len z.1 ≤ 1 :=
    (continuous_len.comp continuous_fst).continuousAt
      (ge_mem_nhds (by rw [Function.comp_apply, radius h]; norm_num))
  have hn : (apex θ).2 ≠ 0 := ne_zero_of_mem_shell h
  filter_upwards [hx, continuousAt_snd.eventually_ne hn, e.eventually_nhds] with z hz hn he
  rw [LK, EventuallyEq.fderiv_eq he]
  exact F.O.J_rhs hz hn

end Flight

/-! ## Perturbing the terminal leg -/

structure Trial (F : Flight) where
  pair : ℋ Pair
  graph : ℋ (Side → Horizon)
  pole : ℋ (ℝ → Phase 3)
  μ : ℋ ℝ
  seed : ℋ (Phase 3)
  input : SwingInput F.g F.north F.target F.drift pair graph pole μ
  tests : Testing F.g F.z pair graph seed

namespace Trial

open Flight

variable {F : Flight} (S : Trial F)

abbrev a : Tiny := ⟨S.μ, S.input.small⟩
abbrev g : ℋ GField := S.pair .outer
abbrev h : ℋ Horizon := S.graph .outer

lemma coast : Ev (Coast S.g S.h) := by
  evt [S.input.bi, S.input.css] with b c
  exact ⟨World.side2 b _, World.hor2 b _, fun t => (c _ t).2⟩

section

variable {p : X 4} (hp : rad p = 0.25)
include hp

lemma errors {x : ℋ (X 4)} (cx : Cv x p) :
    ordinary.Sym 2 (S.g - F.g₀) x 1 S.μ ∧ ordinary.Sym 3 (S.h - sphereH) x 1 S.μ := by
  let t : ℋ ℝ := -x 0
  let v : ℋ (X 4) := X.cons t 0
  have h : Cv (rad x) 0.25 := hp ▸ cx.post continuous_rad.continuousAt
  have e : Ev ((x+v) 0 = 0 ∧ rad (x+v) ∈ Icc 0.2 0.3) := by
    evt [h.ev (Icc_mem_nhds (by norm_num : (0.2:ℝ)<0.25) (by norm_num : (0.25:ℝ)<0.3))] with b
    simpa [v, t, rad] using b
  obtain ⟨a, b⟩ := S.input.err e
  refine ⟨a.translate.congr ?_, b.translate.congr ?_⟩
  · evt [S.input.css] with h
    filter_upwards with y
    exact congrArg₂ (· - ·) ((h _ t).1 y).symm (F.rnd.periodic _ t y).symm
  · evt [S.input.css] with h
    filter_upwards with y
    exact congrArg₂ (· - ·) ((h _ t).2 y).symm rfl

lemma metric : Shadow S.a 2 S.g F.g₀ p :=
  ⟨(F.rnd.good.good .outer p (by change rad p ≤ 1; rw [hp]; norm_num)).smooth.lower (by decide),
    fun c => (S.errors hp c).1⟩

lemma height : Shadow S.a 3 S.h sphereH p :=
  ⟨by unfold sphereH; est, fun c => (S.errors hp c).2⟩

lemma conormal : Shadow S.a 2 (normal .outer S.h) (normal .outer sphereH) p := by
  have r : Shadow S.a 3 rad rad p := Shadow.fixed (rad_cAt (by rw [hp]; norm_num))
  have b : Shadow S.a 3 (Cyl.gap S.h) (Cyl.gap sphereH) p :=
    (r.pair (S.height hp)).post (fun q => q.1 - q.2) (by est)
  unfold normal
  simp only [show Side.outer.sign = 1 from rfl, one_smul]
  exact Shadow.pi fun i => b.pd i le_rfl

end

section
variable {θ : X 3} (hθ : θ ∈ shell 3)
include hθ

lemma lift : Shadow S.a 2 (L S.h) L₀ (apex θ).1 := by
  let p := (apex θ).1
  have hr : rad (X.cons 0 p) = 0.25 := by rw [rad_cons]; exact radius hθ
  have g := (Shadow.id S.a 2 p).post (X.cons 0) (by est)
  have h := g.chain ((S.height hr).lower (show 2 ≤ (3:ℕ∞) by decide))
  have j := (Shadow.id S.a 2 p).post ang (contDiffAt_ang (radius_ne hθ))
  have r : Shadow S.a 2 (horPos S.h 0) (horPos sphereH 0) p :=
    (h.pair j).post (fun q => q.1 • q.2) (by est)
  have hr' : rad (X.cons 0 (horPos sphereH 0 p)) = 0.25 := by
    change rad (X.cons 0 (L₀ (apex θ).1).1) = _
    rw [F.lift_eq hθ]; exact hr
  have b := (r.post (X.cons 0) (by est)).chain (S.conormal hr')
  have u := b.post X.tail (by est)
  have n := (F.O.horizon 1).normal_ne le_rfl trivial (by rw [hr']; norm_num)
  exact r.pair (u.post ang (contDiffAt_ang n))

lemma shadow_bias : Shadow S.a 2 (bias S.h) (bias sphereH) (apex θ).1 :=
  (S.lift hθ).post J ((regJ _).lower le_top)

lemma shadow_freq : Shadow S.a 2 freq freq (apex θ) :=
  Shadow.fixed ((freq_reg (z := apex θ) (ne_zero_of_mem_shell hθ)).lower le_top)

lemma shadow_K : Shadow S.a 2 (K S.h) (K sphereH) (apex θ) := by
  have z := Shadow.id S.a 2 (apex θ)
  have j := z.post J ((regJ _).lower le_top)
  have b := (z.post Prod.fst (by est)).chain (S.shadow_bias hθ)
  exact (j.pair ((S.shadow_freq hθ).pair b)).post (fun q => q.1 - q.2.1 • q.2.2) (by est)

lemma shadow_H : Shadow S.a 2 (ham S.g) (ham F.g₀) (apex θ) := by
  have z := Shadow.id S.a 2 (apex θ)
  have m := (z.post (fun z => X.cons 0 z.1) (by est)).chain
    (S.metric (by rw [rad_cons, radius hθ]))
  have r := F.good hθ
  have b := (m.pair (z.post (fun z => ((0:ℝ), z.2)) (by est))).post _
    ((ham_reg r.metric.eventually_temporal.self_of_nhds r.rad).lower le_top)
  exact b

lemma shadow_rhs : Shadow S.a 1 (Rhs S.g) (Rhs F.g₀) (apex θ) := by
  have h := S.shadow_H hθ
  exact Shadow.pair
    (Shadow.pi fun i => h.pd (.inr i) le_rfl)
    (Shadow.pi fun i => (h.pd (.inl i) le_rfl).post (fun x => -x) (by est))

lemma shadow_LK : Shadow S.a 1 (LK S.g S.h) (LK F.g₀ sphereH) (apex θ) :=
  (S.shadow_K hθ).act (S.shadow_rhs hθ) le_rfl

lemma shadow_rate : Shadow S.a 1 (Λ S.g) (Λ F.g₀) (apex θ) := by
  have z := Shadow.id S.a 1 (apex θ)
  have e : freq (apex θ) = 1 := len_of_mem_shell hθ
  exact ((z.pair (S.shadow_rhs hθ)).pair ((S.shadow_freq hθ).lower (by decide))).post
    (fun q => q.1.1.2 ⬝ᵥ q.1.2.2 / q.2^2) (by est; simp [e])

lemma shadow_slip : Shadow S.a 1 (slip S.g S.h) (slip F.g₀ sphereH) (apex θ).1 := by
  have z := Shadow.id S.a 1 (apex θ)
  have b : Shadow S.a 1 (drhs S.g 0) (drhs F.g₀ 0) (apex θ) :=
    ((S.shadow_rhs hθ).pair ((S.shadow_rate hθ).pair z)).post
      (fun q => q.1 - q.2.1 • (0, q.2.2.2)) (by est)
  exact ((S.lift hθ).lower (by decide)).chain (g := drhs S.g 0) (g₀ := drhs F.g₀ 0)
    (by rw [F.lift_eq hθ]; exact b)

variable {x : ℋ (X 3)} {z : ℋ (Phase 3)}

lemma cv_lift (c : Cv x (apex θ).1) : Cv (L S.h x) (apex θ) :=
  F.lift_eq hθ ▸ (S.lift hθ).cv c

lemma cv_rate (c : Cv z (apex θ)) : Cv (Λ S.g z) F.χ :=
  F.rate_pole hθ ▸ (S.shadow_rate hθ).cv c

lemma diff_K (c : Cv z (apex θ)) : Ev (DifferentiableAt ℝ (K S.h) z) :=
  ((S.shadow_K hθ).jet c).uc.diff (by decide)

lemma bias_est (c : Cv x (apex θ).1) : ∃ b, Cv (S.μ⁻¹ • bias S.h x) b := by
  obtain ⟨b, hb⟩ := (S.shadow_bias hθ).lead (by decide)
    ((eventually_ne_nhds (radius_ne hθ)).mono fun _ hx => F.bias_zero hx)
  exact ⟨b, hb c⟩

lemma pin : ∃ b, ∀ {x : ℋ (X 3)}, Cv x (apex θ).1 → Cv (S.μ⁻¹ • slip S.g S.h x) b :=
  (S.shadow_slip hθ).lead le_rfl
    ((eventually_ne_nhds (radius_ne hθ)).mono fun _ hx => F.slip_zero hx)

lemma cancellation (c : Cv z (apex θ)) : Cv (S.μ⁻¹ • LK S.g S.h z) 0 := by
  obtain ⟨b, hb⟩ := (S.shadow_LK hθ).lead le_rfl (F.vanishing hθ)
  have c' := S.cv_lift hθ cv_const
  have e : b = 0 := (hb c').eq_constC (by
    evt [S.coast, S.diff_K hθ c'] with C d
    rw [C.zeroLK (radius_ne hθ) d, smul_zero])
  exact e ▸ hb c

lemma cv_tangent : Cv (fderiv ℝ (L S.h) θ) (fderiv ℝ L₀ θ) := by
  let q (y : X 3) := (0.25:ℝ) • y
  have j : Shadow S.a 2 q q θ := Shadow.fixed (by unfold q; est)
  have c := (j.chain (S.lift hθ)).jet cv_const
  have pos : (0:ℝ) < 0.25 := by norm_num
  have d : CvJet 2 (L S.h) θ L₀ θ :=
    c.congr (by
      evt [S.coast] with C
      filter_upwards with y
      exact (C.hor.lift_smul 0 y pos).symm)
      (Eventually.of_forall fun y => ((F.O.horizon 1).lift_smul 0 y pos).symm)
  exact d.fderiv_cv (by decide)

end

lemma pin_target {x : ℋ (X 3)} (c : Cv x F.apexX.1) :
    Cv (S.μ⁻¹ • slip S.g S.h x) F.B := by
  have d : Cv (S.μ⁻¹ • angVel S.g S.h F.target) F.drift := S.input.limit
  have t := (S.cv_tangent F.target_mem).clm_apply d
  obtain ⟨b, hb⟩ := S.pin F.target_mem
  have e : b = F.B := (hb cv_const).eqC t (by
    evt [S.coast] with C
    have h := C.slip_eq F.target_ne
    rw [ang_of_mem F.target_mem] at h
    rw [map_smul, ← h, slip, slip, L]
    rw [← C.hor.lift_smul 0 F.target (by norm_num : (0:ℝ)<0.25)]
    rfl)
  exact e ▸ hb c

end Trial

/-! ## Clocks and vectors -/

abbrev Large (t : ℋ ℝ) := Follows t atTop

lemma Large.of_le {s t : ℋ ℝ} (hs : Large s) (hle : Ev (s ≤ t)) : Large t :=
  tendsto_atTop_mono' _ hle hs

/-- Control by differentiated ratios in clock `g` on an interval.
The `v` below is the velocity df/dg. -/
lemma cauchy_vec {a b : ℋ ℝ} {f : ℋ (ℝ → X 3)} (hab : Ev (a ≤ b)) (g : ℋ (ℝ → ℝ))
    (h : ∀ s : ℋ ℝ, Ev (s ∈ Icc a b) →
      ∃ (d : ℋ ℝ) (v : ℋ (X 3)),
        Ev (d ≠ 0 ∧ HasDerivAt f (d • v) s ∧ HasDerivAt g d s) ∧
        Cv ((g b - g a) • v) 0) :
    Cv (f b - f a) 0 := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  let L : X 3 →L[ℝ] ℝ := .proj i
  change Cv (L (f b - f a)) 0
  have hf : Ev (∀ s ∈ Icc a b, DifferentiableAt ℝ (L ∘ f) s ∧ DifferentiableAt ℝ g s) := by
    refine Ev.forall_iff.mpr fun s => Ev.imp_iff.mpr fun hs => ?_
    obtain ⟨d, v, hv, -⟩ := h s hs
    evt [hv]
    exact ⟨L.differentiableAt.comp s hv.2.1.differentiableAt, hv.2.2.differentiableAt⟩
  have P : Ev (∃ s ∈ Icc a b, (g b - g a) * deriv (L ∘ f) s =
      (L (f b) - L (f a)) * deriv g s) := by
    evt [hf, hab]
    rw [← uIcc_of_le hab] at hf ⊢
    exact cauchy_mvt_uIcc (fun t ht => (hf t ht).2.hasDerivAt) (fun t ht => (hf t ht).1.hasDerivAt)
  obtain ⟨s, hs⟩ := Ev.exists_iff.mp P
  obtain ⟨d, v, hv, cv⟩ := h s (hs.mono fun z => z.1)
  have c := cv.post L.continuous.continuousAt
  rw [map_zero] at c
  refine c.congr_ev ?_
  evt [hs, hv]
  have e := hs.2
  rw [(L.hasFDerivAt.comp_hasDerivAt s hv.2.1).deriv, map_smul, hv.2.2.deriv, smul_eq_mul] at e
  rw [map_smul, map_sub, smul_eq_mul]
  apply mul_right_cancel₀ hv.1
  rw [← e]; ring

/-- To identify a limit it suffices to test all finite scaled limits. -/
lemma by_scaling {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {x : ℋ E} {p : E}
    (h : ∀ (r : ℋ ℝ) (r₀ : ℝ) (v : E), Cv r r₀ → Cv (r • x) v → v = r₀ • p) :
    Cv x p := by
  let r : ℋ ℝ := ‖((1:ℝ), x)‖⁻¹
  have n : Ev ((r, r • x) ∈ Metric.sphere 0 1) := by
    evt []
    have ne : ((1:ℝ), x) ≠ 0 := by simp
    simpa [r] using norm_smul_inv_norm (𝕜 := ℝ) ne
  obtain ⟨⟨r₀, v⟩, e, cv⟩ := exists_cv_mem (isCompact_sphere ..) n
  have c : Cv r r₀ := cv.fstC
  have d : Cv (r • x) v := cv.sndC
  obtain rfl := h _ _ _ c d
  have ne : r₀ ≠ 0 := by rintro rfl; simp at e
  have m := (c.invC ne).smulC d
  rw [inv_smul_smul₀ ne] at m
  exact m.congr_ev (by evt [c.neC ne] with a; exact inv_smul_smul₀ a _)

lemma grows {b c : ℝ} {f : ℝ → ℝ} (hc : 0 < c)
    (h : ∀ s ∈ Ici b, 0 < f s ∧ DifferentiableAt ℝ f s ∧ c * f s ≤ deriv f s) :
    MonotoneOn f (Ici b) ∧ ∀ q ≥ f b, ∃ s ≥ b, f s = q := by
  have diff : DifferentiableOn ℝ f (Ici b) :=
    fun s hs => (h s hs).2.1.differentiableWithinAt
  have cont := diff.continuousOn
  have m : MonotoneOn f (Ici b) :=
    (strictMonoOn_of_deriv_pos (convex_Ici b) cont (fun s hs => by
      obtain ⟨pos, -, le⟩ := h s (interior_subset hs)
      exact (mul_pos hc pos).trans_le le)).monotoneOn
  refine ⟨m, fun q hq => ?_⟩
  have hb := mul_pos hc (h b self_mem_Ici).1
  let t := b + (q-f b)/(c*f b)
  have ht : b ≤ t := by unfold t; price
  have le : q ≤ f t := by
    have d s (hs : s ∈ interior (Ici b)) : c * f b ≤ deriv f s :=
      let le := interior_subset hs
      (mul_le_mul_of_nonneg_left (m self_mem_Ici le le) hc.le).trans (h s le).2.2
    have k := (convex_Ici b).mul_sub_le_image_sub_of_le_deriv cont
      (diff.mono interior_subset) d b self_mem_Ici t ht ht
    simpa [t, mul_div_cancel₀ _ hb.ne'] using k
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc ht (cont.mono Icc_subset_Ici_self) ⟨hq, le⟩
  exact ⟨s, hs.1, e⟩

lemma freeze {E : Type} {f : X 4 → E} {t : ℝ} (p : Periodic f t) (x : X 3) :
    f (X.cons t x) = f (X.cons 0 x) := by simpa using p.cons 0 x

lemma freeze_rhs {g : GField} {t : ℝ} (p : Periodic g t) : rhs g 0 t = Rhs g := by
  have e : H g 0 t = H g 0 0 := by
    funext z
    simp only [H, event, Pi.zero_apply, freeze p]
  rw [rhs, e]; rfl

/-! ## The terminal ramp

On the perturbed trajectory, write z for the phase and f for its
frequency. On the unlimited tail we have f' = Λ f with Λ tending to
the positive cap rate χ. Restrict to where μ f has not yet exceeded
the threshold Q. We can move back to an unlimited earlier time b
with perturbations still negligible (diagonal). Two changes of clock
fight long-time drift:

1. compare K to μ f to show K → J₀;
2. using the resulting phase expansion, compare x to 1/f to show
   x → ξ/4.
-/

namespace Trial
open Flight

variable {F : Flight} (S : Trial F)

abbrev z : ℋ (ℝ → Phase 3) := tail S.pair S.seed
abbrev plane : ℋ (ℝ → Plane) := fan S.pair S.graph S.seed .outer
abbrev gap : ℋ (ℝ → ℝ) := gapOut S.pair S.graph 0 S.seed
abbrev f : ℋ (ℝ → ℝ) := fun t => freq (S.z t)
abbrev ramp : ℋ (ℝ → ℝ) := fun t => S.μ * S.f t

abbrev u : ℋ (ℝ → Phase 3) := fun t => dir (S.z t)
abbrev x : ℋ (ℝ → X 3) := fun t => (S.z t).1
abbrev star : ℋ (ℝ → Phase 3) := fun t => L S.h (S.x t)
abbrev rate : ℋ (ℝ → ℝ) := fun t => Λ S.g (S.u t)
abbrev mom : ℋ (ℝ → X 3) := fun t => K S.h (S.z t)

section
variable {t : ℋ ℝ} (lt : Large t)
include lt

lemma window : Ev (Window S.pair .outer 0 t S.seed) := by
  obtain ⟨b, hb⟩ := exists_gt F.start
  evt [S.tests.start.lt_constC hb, lt.ev (eventually_ge_atTop b)] with a c
  exact a.le.trans c

lemma pos : Ev (0 < S.f t) := by
  evt [S.tests.runs, S.input.bi, S.window lt] with r b w
  exact r.exits.freq_pos (World.good3 b) w

lemma unit_freq : Ev (freq (S.u t) = 1) := by
  evt [S.pos lt] with h
  exact freq_dir (freq_pos.mp h)

lemma energy : Ev (ham S.g (S.u t) = 0) := by
  evt [S.tests.runs, S.window lt] with r w
  exact r.unit w

lemma deriv : Ev (HasDerivAt S.z (Rhs S.g (S.z t)) t) := by
  evt [S.tests.runs, S.input.bi, S.window lt, S.input.css] with r b w c
  rw [← freeze_rhs (show Periodic S.g t from (c _ _).1)]
  exact r.exits.hasDerivAt (World.good3 b) w

lemma vel : Ev ((Rhs S.g (S.u t)).1 = (Rhs S.g (S.z t)).1) := by
  evt [S.pos lt] with p
  have e := congrArg Prod.fst (rhs_dil S.g (inv_pos.mpr p) 0 (S.z t))
  exact e

lemma deriv_freq : Ev (HasDerivAt S.f (S.rate t * S.f t) t) := by
  evt [S.tests.runs, S.input.bi, S.window lt, S.input.css, S.pos lt] with r b w c p
  have e : S.rate t = Ray.rate S.g t (S.z t) := by
    refine (rate_dil S.g (inv_pos.mpr p) 0 (S.z t)).trans ?_
    unfold Ray.rate
    rw [freeze_rhs (show Periodic S.g t from (c _ _).1)]
  rw [e]
  exact (r.exits.outer (World.good3 b) w).flows.deriv_freq

lemma deriv_ramp : Ev (HasDerivAt S.ramp (S.rate t * S.ramp t) t) := by
  evt [S.deriv_freq lt] with h
  unfold ramp
  rw [mul_left_comm]
  exact h.const_mul _

lemma ramp_pos : Ev (0 < S.ramp t) := by
  evt [S.input.pos, S.pos lt] with a b
  exact mul_pos a b

lemma align : ∃ θ ∈ shell 3, Cv (S.u t) (apex θ) := by
  obtain ⟨θ, h, c⟩ := S.tests.align lt
  have e : L₀ θ = apex θ := by rw [F.lift (ne_zero_of_mem_shell h), ang_of_mem h]
  exact ⟨θ, h, by rw [← e]; exact c⟩

lemma cv_lambda : Cv (S.rate t) F.χ := by
  obtain ⟨θ, h, c⟩ := S.align lt
  exact S.cv_rate h c

lemma rate_pos : Ev (0 < S.rate t) := (S.cv_lambda lt).posC F.chi_pos

lemma x_ne : Ev (S.x t ≠ 0) := by
  obtain ⟨θ, h, c⟩ := S.align lt
  exact c.fstC.neC (radius_ne h)

lemma energy_star : Ev (ham S.g (S.star t) = 0) := by
  evt [S.coast, S.x_ne lt] with c h
  exact c.energy h

lemma deriv_mom : Ev (HasDerivAt S.mom (S.f t • LK S.g S.h (S.u t)) t) := by
  obtain ⟨θ, h, c⟩ := S.align lt
  evt [S.deriv lt, S.pos lt, S.diff_K h c] with a p d
  exact K_along a p d

lemma grows_tail :
    Ev (MonotoneOn S.ramp (Ici t) ∧ ∀ q ≥ S.ramp t, ∃ s ≥ t, S.ramp s = q) := by
  have a : Ev (∀ s ∈ Ici t, 0 < S.ramp s ∧ DifferentiableAt ℝ S.ramp s ∧
      (F.χ/2) * S.ramp s ≤ _root_.deriv S.ramp s) := by
    refine Ev.forall_iff.mpr fun s => Ev.imp_iff.mpr fun hs => ?_
    have ls := lt.of_le hs
    evt [S.ramp_pos ls, S.deriv_ramp ls,
      (S.cv_lambda ls).gt_constC (half_lt_self F.chi_pos)] with p d h
    refine ⟨p, d.differentiableAt, ?_⟩
    rw [d.deriv]
    exact mul_le_mul_of_nonneg_right h.le p.le
  evt [a]
  exact grows (half_pos F.chi_pos) a

/-- Backtrack until μ f is negligible; the spherical asymptote
is visible there. -/
lemma earlier : ∃ b : ℋ ℝ, Large b ∧ Ev (b ≤ t) ∧ Cv (S.ramp b) 0 ∧
    Cv (S.x b) F.apexX.1 ∧ Cv (S.mom b) F.j := by
  have h : ∀ᶠ s in atTop, Cv (S.ramp s, S.x s, J (S.z s)) (0, (F.ray s).1, F.j) := by
    filter_upwards [eventually_gt_atTop F.start] with s hs
    have c : Cv (S.z s) (F.ray s) :=
      S.tests.finite ((S.tests.start.lt_constC hs).mono fun h => h.le) cv_const
    have d := S.input.small.mulC c.freqC
    rw [zero_mul] at d
    rw [← F.ray_J hs.le]
    exact d.pairC (c.fstC.pairC (c.post (regJ _).continuousAt))
  obtain ⟨b, lb, le, c⟩ := Spillover.diagonal
    (tendsto_const_nhds.prodMk_nhds (F.tends_x.prodMk_nhds tendsto_const_nhds))
    (fun s => (S.ramp s, S.x s, J (S.z s))) (fun s => s ≤ t)
    (h.mono fun s c => ⟨lt.ev (eventually_ge_atTop s), c⟩)
  refine ⟨b, lb, le, c.fstC, c.sndC.fstC, ?_⟩
  obtain ⟨p, d⟩ := S.bias_est F.target_mem c.sndC.fstC
  have w := c.sndC.sndC.subC (c.fstC.smulC d)
  dsimp only at w
  rw [zero_smul, sub_zero] at w
  refine w.congr_ev ?_
  evt [S.input.pos] with hp
  unfold ramp
  rw [mul_comm, mul_smul, smul_inv_smul₀ hp.ne']
  rfl

end

structure Stage (t : ℋ ℝ) : Prop where
  large : Large t
  bound : Ev (S.ramp t ≤ F.threshold)

lemma finish : ∃ t : ℋ ℝ, S.Stage t ∧ Cv (S.ramp t) F.threshold := by
  obtain ⟨k, lk, -⟩ := exists_follows (l := (atTop : Filter ℝ)) (p := fun _ => True)
    (Eventually.frequently (Eventually.of_forall fun _ => trivial))
  obtain ⟨b, lb, -, c, -⟩ := S.earlier lk
  have h : Ev (∃ t ≥ b, S.ramp t = F.threshold) := by
    evt [S.grows_tail lb, c.lt_constC F.threshold_pos] with g h
    exact g.2 _ h.le
  obtain ⟨t, ht⟩ := Ev.exists_iff.mp h
  exact ⟨t, ⟨lb.of_le (ht.mono fun h => h.1), ht.mono fun h => h.2.le⟩,
    cv_const.congr_ev (ht.mono fun h => h.2.symm)⟩

namespace Stage

variable {S} {t : ℋ ℝ} (p : S.Stage t)
include p

lemma earlier {s : ℋ ℝ} (ls : Large s) (le : Ev (s ≤ t)) : S.Stage s := by
  refine ⟨ls, ?_⟩
  evt [S.grows_tail ls, le, p.bound] with g le h
  exact (g.1 self_mem_Ici le le).trans h

lemma level : ∃ ρ ∈ Icc 0 F.threshold, Cv (S.ramp t) ρ :=
  exists_cv_mem isCompact_Icc (by
    evt [S.ramp_pos p.large, p.bound] with a b
    exact ⟨a.le, b⟩)

lemma momentum : Cv (S.mom t) F.j := by
  obtain ⟨b, lb, le, cb, -, cm⟩ := S.earlier p.large
  obtain ⟨ρ, -, c⟩ := p.level
  refine cm.nearC (cauchy_vec le S.ramp fun s hs => ?_)
  have ls := lb.of_le (hs.mono fun z => z.1)
  obtain ⟨θ, h, c'⟩ := S.align ls
  refine ⟨S.rate s * S.ramp s, (S.rate s)⁻¹ • S.μ⁻¹ • LK S.g S.h (S.u s), ?_, ?_⟩
  · evt [S.rate_pos ls, S.ramp_pos ls, S.deriv_ramp ls, S.deriv_mom ls, S.input.pos] with l r d m a
    refine ⟨(mul_pos l r).ne', ?_, d⟩
    rw [mul_comm, mul_smul, smul_inv_smul₀ l.ne']
    unfold ramp
    rw [mul_comm, mul_smul, smul_inv_smul₀ a.ne']
    exact m
  · have d := (c.subC cb).smulC (((S.cv_lambda ls).invC F.chi_pos.ne').smulC (S.cancellation h c'))
    simpa only [smul_zero] using d

lemma impulse : Cv (S.f t • (J (S.u t) - J (S.star t))) F.j := by
  refine p.momentum.congr_ev ?_
  evt [S.unit_freq p.large, S.pos p.large] with h q
  have e := K_dil S.h (S.u t) q.le
  have d : dil (S.f t) (S.u t) = S.z t := dil_dir _
  rw [d] at e
  unfold K at e
  rw [h, one_smul] at e
  exact e

lemma cv_inv : Cv (S.f t)⁻¹ 0 := by
  obtain ⟨θ, h, c⟩ := S.align p.large
  have d : Cv (J (S.u t) - J (S.star t)) 0 := by
    have k := (regJ (apex θ)).continuousAt
    simpa using! (c.post k).subC ((S.cv_lift h c.fstC).post k)
  have v := d.normC.divC p.impulse.normC (norm_ne_zero_iff.mpr F.nonzero)
  rw [norm_zero, zero_div] at v
  refine v.congr_ev ?_
  evt [p.impulse.neC F.nonzero, S.pos p.large] with n pos
  apply (div_eq_iff (norm_ne_zero_iff.mpr n)).mpr
  rw [norm_smul, Real.norm_of_nonneg pos.le, inv_mul_cancel_left₀ pos.ne']

end Stage

/-- Linear algebra for inverting K and the Hamiltonian constraint. -/
lemma invert {θ : X 3} (h : θ ∈ shell 3) {v : Phase 3} {r : ℝ}
    (energy : fderiv ℝ (ham F.g₀) (apex θ) v = 0)
    (angle : fderiv ℝ ang (apex θ).1 v.1 = 0)
    (norm : fderiv ℝ freq (apex θ) v = 0)
    (spin : fderiv ℝ J (apex θ) v = r • F.j) :
    v = r • (0, F.tilt θ) := by
  rw [F.dH_pole h, neg_eq_zero, mul_eq_zero] at energy
  rw [fderiv_ang (radius_ne h), radius h, ang_eq h, tanPart,
    energy.resolve_left F.chi_pos.ne', zero_smul, sub_zero] at angle
  have vx : v.1 = 0 := (smul_eq_zero.mp angle).resolve_left (by norm_num)
  have d : fderiv ℝ freq (apex θ) v = (θ ⬝ᵥ v.2) / len θ :=
    ((Moves.id (apex θ) v).snd.len (ne_zero_of_mem_shell h)).velocity
  rw [d, show len θ = 1 from h, div_one, dotProduct_comm] at norm
  rw [dJ, vx, map_zero, LinearMap.zero_apply, add_zero] at spin
  refine Prod.ext (by simp [vx]) ?_
  change v.2 = r • F.tilt θ
  rw [tilt, smul_comm, ← LinearMap.smul_apply, ← map_smul crossProduct, ← spin,
    cross_cross_eq_smul_sub_smul, norm, zero_smul, sub_zero]
  change _ = (4:ℝ) • ((((0.25:ℝ) • θ) ⬝ᵥ θ) • _)
  rw [smul_dotProduct, dot_of_mem_shell h, smul_smul]
  norm_num

namespace Stage

variable {S} {t : ℋ ℝ} (p : S.Stage t)
include p

lemma expansion {θ : X 3} (h : θ ∈ shell 3) (c : Cv (S.u t) (apex θ)) :
    Cv (S.f t • (S.u t - S.star t)) (0, F.tilt θ) := by
  have d : Cv (S.star t) (apex θ) := S.cv_lift h c.fstC
  refine by_scaling fun r r₀ v cr hv => ?_
  simp_rw [smul_smul] at hv
  apply invert h
  · refine ((S.shadow_H h).secant (by decide) d c hv).eq_constC ?_
    evt [S.energy p.large, S.energy_star p.large] with a b
    rw [a, b, sub_self, smul_zero]
  · have j : CAt 1 ang (apex θ).1 := contDiffAt_ang (radius_ne h)
    have w : Cv ((r * S.f t) • ((S.u t).1 - (S.star t).1)) v.1 := hv.fstC
    refine (CvJet.secant (fun _ => CvJet.fixed j) d.fstC c.fstC w).eq_constC ?_
    evt [S.coast, S.x_ne p.large] with C n
    rw [show ang (S.star t).1 = ang (S.u t).1 from C.hor.ang_lift trivial n, sub_self, smul_zero]
  · refine ((S.shadow_freq h).secant (by decide) d c hv).eq_constC ?_
    evt [S.coast, S.x_ne p.large, S.unit_freq p.large] with C n e
    rw [e, show freq (S.star t) = 1 from C.freq_eq n, sub_self, smul_zero]
  · exact (CvJet.secant (fun _ => CvJet.fixed ((regJ _).lower le_top)) d c hv).eqC
      (cr.smulC p.impulse) (by evt []; rw [smul_smul])

end Stage

/-- Rescaled velocity with vertical compensation (for symplectic tests). -/
def test : ℋ (ℝ → Phase 3 → Phase 3) := fun t z =>
  S.f t • (Rhs S.g z - Λ S.g (S.star t) • (0, z.2))

lemma test_est {t : ℋ ℝ} {ρ : ℝ} (c : Cv (S.ramp t) ρ)
    {θ : X 3} (h : θ ∈ shell 3) (d : Cv (S.star t) (apex θ)) {b}
    (e : Cv (S.μ⁻¹ • slip S.g S.h (S.x t)) b)
    {w : ℋ (Phase 3)} (cw : Cv w (apex θ)) {v} (dv : Cv (S.f t • (w - S.star t)) v) :
    Cv (S.test t w) (fderiv ℝ (Rhs F.g₀) (apex θ) v + ρ • b - F.χ • (0, v.2)) := by
  refine ((((S.shadow_rhs h).secant le_rfl d cw dv).addC (c.smulC e)).subC
    ((S.cv_rate h d).smulC ((Cv.constC (0:X 3)).pairC dv.sndC))).congr_ev ?_
  evt [S.input.pos] with a
  unfold test ramp slip drhs
  rw [mul_comm, mul_smul, smul_inv_smul₀ a.ne']
  change _ + S.f t • (Rhs S.g (S.star t) - Λ S.g (S.star t) • (0, (S.star t).2)) - _ = _
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
    Prod.smul_snd, Prod.snd_sub, Prod.snd_add] <;> module

lemma test_fst [Cur] (t : ℝ) (w) : (S.test t w).1 = S.f t • (Rhs S.g w).1 := by
  simp [test]

namespace Stage

variable {S} {t : ℋ ℝ} (p : S.Stage t)
include p

lemma bounded : ∃ v, Cv (S.f t • (Rhs S.g (S.u t)).1) v := by
  obtain ⟨ρ, -, c⟩ := p.level
  obtain ⟨θ, h, d⟩ := S.align p.large
  obtain ⟨b, e⟩ := S.pin h
  have w := S.test_est c h (S.cv_lift h d.fstC) (e d.fstC) d (p.expansion h d)
  exact ⟨_, w.fstC.congr_ev (by evt []; exact S.test_fst ..)⟩

lemma position : Cv (S.x t) F.apexX.1 := by
  obtain ⟨b, lb, le, -, cx, -⟩ := S.earlier p.large
  refine cx.nearC (cauchy_vec le (fun s => (S.f s)⁻¹) fun s hs => ?_)
  have ls := lb.of_le (hs.mono fun z => z.1)
  obtain ⟨v, d⟩ := (p.earlier ls (hs.mono fun z => z.2)).bounded
  refine ⟨(-S.rate s) / S.f s, (-S.rate s)⁻¹ • S.f s • (Rhs S.g (S.u s)).1, ?_, ?_⟩
  · evt [S.deriv_freq ls, S.deriv ls, S.vel ls, S.pos ls, S.rate_pos ls] with d e w f r
    have a := d.inv f.ne'
    have m : HasDerivAt S.x (Rhs S.g (S.z s)).1 s := e.fst_val
    have j : (-S.rate s) / S.f s * (-S.rate s)⁻¹ * S.f s = 1 := by price only [f, r]
    rw [smul_smul, smul_smul, j, one_smul, w]
    refine ⟨div_ne_zero (neg_ne_zero.mpr r.ne') f.ne', m, ?_⟩
    rw [show (-S.rate s) / S.f s = -(S.rate s * S.f s) / S.f s ^ 2 by field_simp]
    exact a
  · have z := ((S.cv_lambda ls).negC.invC (neg_ne_zero.mpr F.chi_pos.ne')).smulC d
    have m := (p.cv_inv.subC (p.earlier lb le).cv_inv).smulC z
    rw [sub_self, zero_smul] at m
    exact m

lemma aim : Cv (S.u t) F.apexX := by
  obtain ⟨θ, h, d⟩ := S.align p.large
  have e : (apex θ).1 = F.apexX.1 := tendsto_nhds_unique d.fstC p.position
  have e' := congrArg ang e
  change ang (apex θ).1 = ang (apex F.target).1 at e'
  rw [ang_eq h, ang_eq F.target_mem] at e'
  subst θ
  exact d

lemma star : Cv (S.star t) F.apexX := S.cv_lift F.target_mem p.position

lemma shift : Cv (S.f t • (S.u t - S.star t)) F.k' :=
  p.expansion F.target_mem p.aim

lemma signal {ρ} (c : Cv (S.ramp t) ρ) : Cv (S.test t (S.u t)) (F.signal ρ) :=
  S.test_est c F.target_mem p.star (S.pin_target p.position) p.aim p.shift

end Stage

/-! ## No rank loss up to the test level -/

lemma omega_test [Cur] (t) (w) (hw : Mode S.pair S.graph S.seed t w) :
    omega (S.test t (S.u t)) w = 0 := by
  have d : omega w (Rhs S.g (S.u t)) = 0 := (omega_hamil _ _ _).trans hw.energy
  have c : (S.u t).2 ⬝ᵥ w.1 = 0 := hw.contact
  rw [test, omega_smul_L, omega_sub_L, omega_smul_L, omega_vertical, c,
    omega_flip, d, neg_zero, mul_zero, sub_zero, mul_zero]

lemma Stage.rank {S : Trial F} {t : ℋ ℝ} (p : S.Stage t) : Ev (Projects 2 (S.plane t)) := by
  have c : Cv (S.u t) (L₀ F.target) := by
    rw [F.lift F.target_ne, ang_of_mem F.target_mem]
    exact p.aim
  obtain ⟨w, m, y, ne, d, v, e⟩ := S.tests.mode F.lives p.large F.target_mem c
  obtain ⟨ρ, h, r⟩ := p.level
  have cv := p.signal r
  have z : omega (F.signal ρ) y = 0 :=
    ((cv.sndC.dotC d.fstC).subC (d.sndC.dotC cv.fstC)).eq_constC
      (m.mono fun h => S.omega_test _ _ h)
  have ort : F.k ⬝ᵥ y.1 = 0 := by
    subst y
    exact F.omega_signal v ρ z
  have ind := independent₂ (F.signal_dot_pos h.2).ne' ort ne
  have a : Cv ![(S.test t (S.u t)).1, w.1] ![(F.signal ρ).1, y.1] := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    fin_cases i
    · exact cv.fstC
    · exact d.fstC
  evt [a.ev ind.eventually, m, S.vel p.large, S.tests.runs, S.window p.large] with b m vel r ht
  obtain ⟨q, hq⟩ := m.position
  rw [S.test_fst, vel] at b
  exact projects₂ ((S.plane t).smul_mem (S.f t) (r.time ht)) hq b

/-! ## The signed gap

The manuscript compares v and angular velocity; here v has the
opposite sign (`gap`). Its scale is f⁻². To read out the gap
from H = 0 pay attention to the factor 1/2: the derivative along
a chord has a term affine in the chord parameter s; its average
requires evaluating at s = 1/2. Use Rolle with an exact quadratic.
-/

def chord (x y : Phase 3) (s : ℝ) := x + s • (y - x)

lemma intercept {g : GField} {x y : Phase 3}
    (hx : ham g x = 0) (hy : ham g y = 0)
    (h : ∀ s ∈ Icc 0 1, DifferentiableAt ℝ (ham g) (chord x y s)) (a b : ℝ) :
    ∃ s ∈ Icc 0 1, a * omega (y-x) (Rhs g (chord x y s)) = b * (s - 1/2) := by
  let φ s := a * ham g (chord x y s) - b/2 * (s*(s-1))
  let v s := a * omega (y-x) (Rhs g (chord x y s)) - b * (s - 1/2)
  have d (s) (hs : s ∈ Icc 0 1) : HasDerivAt φ (v s) s := by
    have m := hasDerivAt_id' s
    have w : HasDerivAt (chord x y) (y-x) s := by
      simpa only [one_smul] using! (m.smul_const (y-x)).const_add x
    have z : HasDerivAt (ham g ∘ chord x y) (omega (y-x) (Rhs g (chord x y s))) s := by
      unfold Rhs rhs
      rw [omega_hamil]
      exact (h s hs).hasFDerivAt.comp_hasDerivAt _ w
    convert! (z.const_mul a).sub ((m.mul (m.sub_const 1)).const_mul (b/2)) using 1
    dsimp only [v]; ring
  have c : ContinuousOn φ (Icc 0 1) := fun s hs => (d s hs).continuousAt.continuousWithinAt
  have e : φ 0 = φ 1 := by simp [φ, chord, hx, hy]
  obtain ⟨s, hs, w⟩ := exists_hasDerivAt_eq_zero zero_lt_one c e
    (fun s hs => d s (Ioo_subset_Icc_self hs))
  exact ⟨s, Ioo_subset_Icc_self hs, sub_eq_zero.mp w⟩

abbrev delta : ℋ (ℝ → Phase 3) := fun t => S.u t - S.star t
abbrev probe : ℋ (ℝ → ℝ → Phase 3) := fun t => chord (S.star t) (S.u t)

lemma radial {t : ℋ ℝ} :
    Ev ((S.delta t).1 = S.gap t • ang (S.x t)) := by
  evt [S.input.css] with c
  change S.x t - S.h (X.cons 0 (S.x t)) • ang (S.x t) =
    Cyl.gap S.h (X.cons t (S.x t)) • ang (S.x t)
  rw [Cyl.gap, rad_cons, freeze (show Periodic S.h t from (c _ _).2), sub_smul, len_smul_ang]

namespace Stage

variable {S} {t : ℋ ℝ} (p : S.Stage t)
include p

lemma cv_probe {s : ℋ ℝ} (hs : Ev (s ∈ Icc 0 1)) : Cv (S.probe t s) F.apexX := by
  obtain ⟨r, -, c⟩ := exists_cv_mem isCompact_Icc hs
  have z := p.star.addC (c.smulC (p.aim.subC p.star))
  rw [sub_self, smul_zero, add_zero] at z
  exact z

lemma choose : ∃ s : ℋ ℝ, Ev (s ∈ Icc 0 1) ∧
    Ev ((S.f t)^2 * omega (S.delta t) (Rhs S.g (S.probe t s)) = F.E * (s - 1/2)) := by
  have d : Ev (∀ s ∈ Icc 0 1, DifferentiableAt ℝ (ham S.g) (S.probe t s)) := by
    exact Ev.forall_iff.mpr fun s => Ev.imp_iff.mpr fun hs =>
      ((S.shadow_H F.target_mem).jet (p.cv_probe hs)).uc.diff (by decide)
  simp_rw [← Ev.and_iff]
  have h : Ev (∃ s ∈ Icc 0 1, (S.f t)^2 * omega (S.delta t) (Rhs S.g (S.probe t s)) =
      F.E * (s - 1/2)) := by
    evt [S.energy_star p.large, S.energy p.large, d] with a b d
    exact intercept a b d _ _
  exact Ev.exists_iff.mp h

lemma gap_law {ρ} (c : Cv (S.ramp t) ρ) :
    Cv ((S.f t)^2 * S.gap t) ((F.E/2 - ρ * F.D) / F.χ) := by
  obtain ⟨s, hs, e⟩ := p.choose
  obtain ⟨r, -, cs⟩ := exists_cv_mem isCompact_Icc hs
  have cp := p.cv_probe hs
  have w := (S.shadow_rhs F.target_mem).cv cp
  rw [F.rhs_pole F.target_mem] at w
  have radial : Cv ((Rhs S.g (S.probe t s)).2 ⬝ᵥ ang (S.x t)) F.χ := by
    have u := p.position.angC (radius_ne F.target_mem)
    rw [ang_eq F.target_mem] at u
    simpa [smul_dotProduct, dot_of_mem_shell F.target_mem] using w.sndC.dotC u
  have d : Cv (S.f t • (S.probe t s - S.star t)) (r • F.k') :=
    (cs.smulC p.shift).congr_ev (by
      evt []
      unfold probe chord
      rw [add_sub_cancel_left, smul_comm])
  have a := S.test_est c F.target_mem p.star (S.pin_target p.position) cp d
  rw [map_smul] at a
  have tang : Cv (S.f t • (Rhs S.g (S.probe t s)).1) (r • F.A.1 + ρ • F.B.1) := by
    have m := a.fstC
    rw [Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero] at m
    exact m.congr_ev (by evt []; rw [S.test_fst])
  have sh : Cv (S.f t • (S.delta t).2) F.k := p.shift.sndC
  have k := (sh.dotC tang).subC ((Cv.constC F.E).mulC (cs.subC (Cv.constC (1/2))))
  rw [show F.k ⬝ᵥ (r • F.A.1 + ρ • F.B.1) - F.E * (r-1/2) = F.E/2 - ρ * F.D by
    simp only [smul_eq_mul, E, D, dotProduct_add, dotProduct_smul]; ring] at k
  refine (k.divC radial F.chi_pos.ne').congr_ev ?_
  evt [radial.neC F.chi_pos.ne', e, S.radial (t := t)] with n e z
  apply (div_eq_iff n).mpr
  rw [smul_dotProduct, dotProduct_smul, ← e, omega, taut, taut, z, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

lemma negative (c : Cv (S.ramp t) F.threshold) : Ev (S.gap t < 0) := by
  have q := div_neg_of_neg_of_pos F.negative F.chi_pos
  evt [(p.gap_law c).lt_constC q] with h
  exact neg_of_mul_neg_right h (sq_nonneg _)

end Stage
end Trial

/-! ## Conclusion -/

lemma Flight.result (F : Flight) : Target F.g F.z F.north F.target F.drift where
  target_shell := F.target_mem
  drift_shell := F.drift_shell
  tangent := F.tangent
  gap := F.gap
  rank := F.rank
  full := F.full
  late := by
    intro g h z pole μ input tests
    let S : Trial F := ⟨g, h, pole, μ, z, input, tests⟩
    obtain ⟨t, p, c⟩ := S.finish
    exact ⟨t, p.large, p.negative c, fun ls le => (p.earlier ls le).rank⟩

end SwingGeom

-- end internal

open Set Cyl SwingGeom

/-- Profile selection and terminal test. The shell argument is convenient
to specify the north pole (not needed for the proof). -/
public theorem ProfilePath.target {a : ℝ → Profile} {g : ℝ → Pair}
    (ha : ProfilePath a) (hg : ∀ t, Round (a t) (g t))
    (small : ∀ ε > (0 : ℝ), ∃ t, (a t).rate .inner < ε)
    {north} (_hn : north ∈ shell 3) :
    ∃ t, ∀ z, Run (g t) both z → pastLabel (g t) both 0 z = north →
      ∃ target drift, Target (g t) z north target drift := /-impl-/ by
  obtain ⟨t, Γ, w⟩ := Wind.choose ha hg small
  refine ⟨t, fun z run e => ?_⟩
  subst north
  let F : Flight := ⟨_, _, Γ, z, hg t, w, run⟩
  exact ⟨_, _, F.result⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
