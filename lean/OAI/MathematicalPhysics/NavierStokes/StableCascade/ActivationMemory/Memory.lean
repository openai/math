module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialEstimates
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.FamilyDefs
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.RealTheory
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Chamber.Material.ClosingMaterialEstimates
import OAI.Analysis.Calculus.JetBounds.Taylor
import Mathlib.Analysis.Normed.Operator.Prod
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ActivationMemory.Memory

open Filter Set _root_.MeasureTheory Chamber Material
open scoped Topology ContDiff FastNormed FastVector

local notation "VF" => R3 → R3
local notation "Movie" => ℝ → VF

@[expose] public section

/-- Vorticity response to an input g, on base (v, w). -/
structure Response (L ν : ℝ) (v w : Movie) (I : Set ℝ) (z g : Movie) : Prop where
  cx : CxPer ∞ L z I
  eqn : VorticityEquation (fun _ => ν) v (fun t => g t - lieTwo (biotSavart L (z t)) (w t)) z I

/-- Period-L chamber solution w on an open interval I; vorticity variation z
on J due to a probe with profile P 0 and static field F. -/
structure Data where
  a : ℝ
  b : ℝ
  L : ℝ
  ν : ℝ
  I : Set ℝ
  H : Movie
  v : Movie
  w : Movie
  z : Movie
  F : VF
  P : ℕ → ℝ → ℝ

/-- Positive-order primitives gain 4000 powers of B per step after the first. -/
def Data.Price (d : Data) (B : ℝ) (M : ℕ) (t Y : ℝ) : Prop :=
  ∀ j < M, (B^j)^4000 * |d.P (j+1) t| ≤ Y

/-- F × w followed by iterates of D. -/
def Data.basis (d : Data) : ℕ → Movie :=
  Material.memory d.L d.ν d.v d.w (fun _ => d.F)

def Data.coeff (d : Data) (j : ℕ) (t : ℝ) := (-1 : ℝ)^j * d.P (j+1) t

def Data.tail (d : Data) (j : ℕ) : Movie :=
  fun t => ((-1 : ℝ)^j * d.P j t) • curl (d.basis j t)

/-- Instantaneous impulse approximation; uses only current base jets and primitives. -/
def Data.sum (d : Data) (m : ℕ) : Movie :=
  fun t => ∑ j ∈ Finset.range m, d.coeff j t • d.basis j t

abbrev Data.J (d : Data) := Icc d.a d.b

/-- Hypotheses. Large currency B; target primitive count M = B/10; high-order
jets supplied only on the ambient field and static probe field. -/
structure Spec (d : Data) (B : ℝ) (M : ℕ) : Prop where
  order : 10 ≤ M
  large : B = 10*M
  period : 1 ≤ d.L
  period_le : d.L ≤ B
  visc : 0 < d.ν
  visc_le : d.ν ≤ 1
  log : d.L * B / d.ν ≤ Real.exp B
  ab : d.a ≤ d.b
  dur : d.b-d.a ≤ 1
  past : Icc (d.a-B⁻¹) d.b ⊆ d.I
  sol : Solution d.L d.ν d.I d.H d.v d.w
  response : Response d.L d.ν d.v d.w d.J d.z (d.tail 0)
  init : d.z d.a = 0
  vort : ∀ t ∈ d.I, ∀ x, ‖d.w t x‖ ≤ B
  vel : ∀ t ∈ d.I, ∀ x, ‖d.v t x‖ ≤ B
  grad : ∀ t ∈ d.I, ∀ x, ‖fderiv ℝ (d.v t) x‖ ≤ B
  ambient : JetBoundOn (4*M) 2 (2/B) (Function.uncurry d.H) (d.I ×ˢ univ) B
  field : SpatiallyPeriodic ∞ d.L d.F
  jets : JetBoundOn (4*M) 2 (2/B) d.F univ B
  price : ∀ t ∈ d.J, d.Price B M t B
  prim : ∀ j < M, HasDerivR (d.P (j+1)) (d.P j) d.J
  left : ∀ j < M, d.P (j+1) d.a = 0
  right : ∀ j < M, d.P (j+1) d.b = 0

lemma Data.tail_zero (d : Data) :
    d.tail 0 = fun t => d.P 0 t • curl (fun x => cross (d.F x) (d.w t x)) := by
  funext t
  simp [tail, basis, Material.memory]

/-- Time and spatial tests at order N. -/
structure Check (d : Data) (B : ℝ) (M N : ℕ) (Q : VF) (φ : ℝ → ℝ) : Prop where
  order : N+32 ≤ M
  pos : 1 ≤ N
  per : IsPer d.L Q
  price : JetBoundOn (2*N+1) 2 1 Q univ (B^10)
  bump : JetBoundOn N 2 1 φ d.J B
  read : |readPrice N| ≤ B

/-- Uniform error in approximating vorticity variation by curl of memory sum. -/
def Data.Error (d : Data) (B : ℝ) (M : ℕ) : Prop :=
  ∀ t ∈ d.J, ∀ x, ‖d.z t x - curl (d.sum M t) x‖ ≤ (B^M)⁻¹

/-- Current imprint controlled by current primitive prices; massive forgetting
at release (final time); and cancellation through fixed-order readings along the way. -/
structure Near (d : Data) (B : ℝ) (M : ℕ) : Prop where
  cx : CxPer ∞ d.L (d.sum M) d.J
  error : d.Error B M
  bound (t) : t ∈ d.J → ∀ {Y}, d.Price B M t Y → ∀ x, ‖d.sum M t x‖ ≤ Y*B^10
  finish (x) : ‖d.z d.b x‖ ≤ (B^M)⁻¹
  cancel {N Q φ} : Check d B M N Q φ →
    |∫ t in d.a..d.b, φ t * samplePair d.L Q (d.z t)| ≤ (B^N)⁻¹

end

/-! ## Calculus of responses -/

namespace Response

variable {L ν : ℝ} {I : Set ℝ} {v w z z' g g' : Movie}

lemma congr (h : Response L ν v w I z g) (hz : EqOn z' z I) (hg : EqOn g' g I) :
    Response L ν v w I z' g' :=
  ⟨h.cx.congr hz, HasDtR.congr h.eqn hz (by intro t ht; dsimp only; rw [hz ht, hg ht])⟩

lemma smul (h : Response L ν v w I z g) {p p' : ℝ → ℝ} (hp : HasDerivR p p' I) :
    Response L ν v w I (fun t => p t • z t) (fun t => p' t • z t + p t • g t) := by
  refine ⟨h.cx.smul_time hp.cont, fun x => ⟨hp.cont.smul (h.eqn x).cont, ?_⟩⟩
  intro t ht
  dsimp only
  rw [show coordLaplacian (p t • z t) x = _ from coordLaplacian_const_smul (p t) (z t) x,
    biotSavart_smul, lieTwo_op.const_smul_left_pi, lieTwo_op.const_smul_right_pi,
    smul_comm ν (p t)]
  refine ((hp.deriv t ht).smul ((h.eqn x).deriv t ht)).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_add, smul_sub]
  abel

variable [KernelTheory]

lemma sub (h : Response L ν v w I z g) (h' : Response L ν v w I z' g') (hL : 0 < L) :
    Response L ν v w I (fun t => z t - z' t) (fun t => g t - g' t) := by
  refine ⟨h.cx.sub h'.cx, (h.eqn.sub h'.eqn
    (fun t ht => (h.cx.slice t ht).smooth.of_le (by per_order))
    (fun t ht => (h'.cx.slice t ht).smooth.of_le (by per_order))).congr_F ?_⟩
  intro t ht
  dsimp only
  rw [biotSavart_sub (h.cx.slice t ht).smooth.continuous
    (h'.cx.slice t ht).smooth.continuous (.inl hL)]
  funext x
  simp only [Pi.sub_apply]
  rw [lieTwo_op.sub_left_pi (((h.cx.biotSavart hL).slice t ht).smooth.differentiable (by simp) x)
    (((h'.cx.biotSavart hL).slice t ht).smooth.differentiable (by simp) x)]
  abel

/-- Curl intertwines the linearized impulse and vorticity operators. -/
lemma curled {H f : Movie} {a b : ℝ}
    (h : Solution L ν I H v w) (hf : SmoothPer L I f)
    (hs : Icc a b ⊆ I) :
    Response L ν v w (Icc a b) (fun t => curl (f t))
      (fun t => curl (D L ν v w f t)) := by
  let u t := biotSavart L (curl (f t))
  let p t x := cross (u t x) (w t x)
  have hc := hf.lin h.pos h.open_ .curl
  have hu : SmoothPer L I u := hc.lin h.pos h.open_ (.biotSavart h.pos)
  have hp : CxPer ∞ L p I :=
    hu.cx.bil h.cx h.pos .cross (by per_order) (by per_order)
  have hd := h.smooth_D hf
  refine ⟨hc.cx.mono hs, (Impulses.curl h.pos (.const _)
    (((h.smooth.1.cx.mono hs).of_le (by per_order)).cxRPer h.pos isCompact_Icc)
    ((((hd.cx.add hp).mono hs).of_le (by per_order)).cxRPer h.pos isCompact_Icc)
    ((hf.cx.mono hs).of_le (by per_order)) ?_).congr_F ?_⟩
  · refine (hf.hasDtR.mono hs).congr (fun _ _ => rfl) (fun t _ => funext fun x => ?_)
    dsimp only [D, p, u]
    abel
  · intro t ht
    funext x
    dsimp only
    rw [Pi.sub_apply, curl_op.add (hd.diff (hs ht) x)
      ((hp.slice t (hs ht)).smooth.differentiable (by simp) x)]
    rw [sub_eq_add_neg]
    exact congrArg (_+·) (neg_lieTwo_of_coordDivergence_zero (hu.diff (hs ht) x)
      (h.smooth.2.diff (hs ht) x) (congrFun (h.div_w t (hs ht)) x))

/-- Probe in a single spatial mode, in the chamber's linearization. -/
public lemma of_linear {A dA : Chamber.Load} {P : ℝ → ℝ} {F : VF}
    (h : Chamber.Linearized L A w dA z I)
    (ha : ∀ t ∈ I, A.ν t = ν ∧ A.σ t = 1)
    (hd : ∀ t ∈ I, dA.ν t = 0 ∧ dA.σ t = 0 ∧ dA.H t = P t • F)
    (hw : ∀ t ∈ I, coordDivergence (w t) = 0) (hf : Differentiable ℝ F) :
    Response L ν (Chamber.vel L A w) w I z
      (fun t => P t • curl (fun x => cross (F x) (w t x))) := by
  refine ⟨h.cx₁, HasDtR.congr h.eqn₁ (fun t _ => rfl) ?_⟩
  intro t ht
  obtain ⟨hn, hs⟩ := ha t ht
  obtain ⟨hdn, hds, hdf⟩ := hd t ht
  funext x
  dsimp only [Chamber.force₁, Chamber.vel₁]
  have hv : Chamber.vel L dA w t = P t • F := by
    change dA.H t + dA.σ t • biotSavart L (w t) = _
    rw [hds, zero_smul, add_zero, hdf]
  rw [hn, hs, hdn, hv, one_smul, zero_smul, zero_sub, Pi.neg_apply,
    lieTwo_op.add_left_pi ((hf x).const_smul (P t))
      (((h.cx₁.biotSavart h.pos).slice t ht).smooth.differentiable (by simp) x),
    lieTwo_op.const_smul_left_pi, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    ← neg_lieTwo_of_coordDivergence_zero (hf x)
      ((h.cx.slice t ht).smooth.differentiable (by simp) x) (congrFun (hw t ht) x), smul_neg]
  abel

end Response

/-! ## Equation for the error -/

private lemma Data.edge (d : Data) (M : ℕ) (t)
    (ht : ∀ j < M, d.P (j+1) t = 0) :
    curl (d.sum M t) = 0 := by
  have hz : d.sum M t = 0 := Finset.sum_eq_zero fun j hj => by
    rw [Data.coeff, ht j (Finset.mem_range.mp hj), mul_zero, zero_smul]
  rw [hz]
  exact funext (curl_op.const 0)

namespace Spec

variable {d : Data} {B : ℝ} {M : ℕ} (h : Spec d B M)
include h

lemma hundred : 100 ≤ B := by
  rw [h.large]; exact_mod_cast (by have := h.order; omega : 100 ≤ 10*M)

lemma sub : d.J ⊆ d.I :=
  (Icc_subset_Icc_left (sub_le_self _ (by have := h.hundred; positivity))).trans h.past

lemma coeff {j} (hj : j < M) :
    HasDerivR (d.coeff j) (fun t => (-1 : ℝ)^j*d.P j t) d.J :=
  (h.prim j hj).map ((-1 : ℝ)^j • ContinuousLinearMap.id ℝ ℝ)

lemma static : SmoothPer d.L d.I (fun _ => d.F) :=
  ⟨fun t _ x => (h.field.smooth.comp contDiff_snd).contDiffAt (x := (t, x)),
    fun _ _ => h.field.per⟩

variable [KernelTheory]

lemma basis (j) : SmoothPer d.L d.I (d.basis j) :=
  h.sol.smooth_memory h.static j

lemma curl_basis (j) : SmoothPer d.L d.I (fun t => curl (d.basis j t)) :=
  (h.basis j).lin h.sol.pos h.sol.open_ .curl

lemma pulse {j} (hj : j < M) :
    Response d.L d.ν d.v d.w d.J
      (fun t => d.coeff j t • curl (d.basis j t))
      (fun t => d.tail j t - d.tail (j+1) t) := by
  refine ((Response.curled h.sol (h.basis j) h.sub).smul (h.coeff hj)).congr
    (fun _ _ => rfl) ?_
  intro t _
  dsimp only
  rw [Data.tail, Data.tail, pow_succ, mul_neg_one, neg_mul, neg_smul, sub_neg_eq_add]
  rfl

/-- Telescoping: after j terms of impulse expansion we have traded the
original input for the jth tail. -/
lemma peel (j) (hj : j ≤ M) :
    CxPer ∞ d.L (d.sum j) d.J ∧
    Response d.L d.ν d.v d.w d.J
      (fun t => d.z t - curl (d.sum j t)) (d.tail j) := by
  induction j with
  | zero =>
    have he : d.sum 0 = fun _ => 0 := by funext t; simp [Data.sum]
    have hc : curl (0 : VF) = 0 := funext (curl_op.const 0)
    rw [he]; simp_rw [hc, sub_zero]; exact ⟨.zero, h.response⟩
  | succ j ih =>
    obtain ⟨hc, hr⟩ := ih (by omega)
    have he : d.sum (j+1) = fun t => d.sum j t + d.coeff j t • d.basis j t := by
      funext t; exact Finset.sum_range_succ _ _
    rw [he]
    refine ⟨hc.add (((h.basis j).cx.mono h.sub).smul_time (h.coeff hj).cont),
      (hr.sub (h.pulse hj) h.sol.pos).congr ?_ (by intro; simp)⟩
    intro t ht
    funext x
    simp only [Pi.sub_apply]
    rw [curl_op.add_pi ((hc.slice t ht).smooth.differentiable (by simp) x)
      (((h.basis j).diff (h.sub ht) x).const_smul _), curl_op.const_smul_pi, sub_add_eq_sub_sub]

lemma tail_cx : CxPer ∞ d.L (d.tail M) d.J := by
  have hc : ContinuousOn (d.P M) d.J := by
    rw [← Nat.sub_add_cancel (by have := h.order; omega : 1 ≤ M)]
    exact (h.prim _ (by have := h.order; omega)).cont
  exact ((h.curl_basis M).cx.mono h.sub).smul_time (continuousOn_const.mul hc)

end Spec

/-! ## Basis estimates -/

def timeRad (B : ℝ) := (B^872)⁻¹
def radius (B ν : ℝ) := rx B ν B⁻¹

structure Report (d : Data) (B : ℝ) (M : ℕ) : Prop where
  w : ∀ t ∈ d.J, JetBoundOn (4*M) 2 (radius B d.ν) (d.w t) univ (B^2)
  v : ∀ t ∈ d.J, JetBoundOn (4*M) 2 (radius B d.ν) (d.v t) univ (B^2)
  basis : ∀ t ∈ d.J, ∀ j ≤ M,
    Reads (4*M-2*j) B d.L d.ν B⁻¹ t (timeRad B) (d.basis j) (B^9 * (B^j)^1000)

namespace Spec

variable {d : Data} {B : ℝ} {M : ℕ} (h : Spec d B M)
include h

variable {t : ℝ}

lemma ambient_x (ht : t ∈ d.I) :
    JetBoundOn (4*M) 2 B⁻¹ (d.H t) univ B :=
  fun x _ => (h.ambient (t, x) ⟨ht, trivial⟩).slice_right.shrink (by pay [h.hundred])

lemma ambient_joint (ht : t ∈ d.I) :
    Ambient (4*M) B t (timeRad B) d.H B := by
  intro x
  have hi : JetBoundAt (4*M) 2 1 (fun p : ℝ × R3 => p) 0 1 := JetBoundAt.id.weaken (by simp)
  have hj : JetBoundAt (4*M) 2 1
      (fun p : ℝ × R3 => (8*timeRad B*p.1, B⁻¹ • p.2)) 0 (2/B) := by
    refine ((hi.fst.const_smul (8*timeRad B)).prodMk (hi.snd.const_smul B⁻¹)).weaken ?_
    simp only [Real.norm_eq_abs, timeRad]
    pay [h.hundred]
  exact JetBoundAt.comp (JetBoundAt.shift (a := (t, x))
    (h.ambient _ (by simpa using ht))) hj

lemma ambient_static (t) : Ambient (4*M) B t (timeRad B) (fun _ => d.F) B := by
  intro x
  exact JetBoundAt.pull (a := x) (B⁻¹ • ContinuousLinearMap.snd ℝ ℝ R3)
    (h.jets _ trivial) (by simp [norm_smul]; pay [h.hundred])

lemma setup (ht : t ∈ d.J) :
    Setup (4*M) B d.L d.ν B⁻¹ t (timeRad B) d.I d.H d.v d.w := by
  have hs := (Icc_subset_Icc (sub_le_sub ht.1 le_rfl) ht.2).trans h.past
  have ht' := h.sub ht
  exact {
    h.sol with
    order := by have := h.order; omega
    order_le := by rw [h.large]; push_cast; gcongr; norm_num
    period := h.period
    visc := h.visc
    past := by pay [h.hundred]
    past_le := by pay [h.hundred]
    visc_le := by pay [h.hundred, h.visc, h.visc_le]
    log := Real.log_le_iff_le_exp (by pay [h.visc, h.period, h.hundred]) |>.mpr
      (by rw [mul_comm d.ν, ← div_div]; simpa using h.log)
    radius := by unfold timeRad; pay [h.hundred]
    radius_le := by unfold timeRad; pay [h.hundred]
    sub := hs
    vort := fun _ hq => h.vort _ (hs hq)
    vel := h.vel _ ht'
    grad := fun _ hq => h.grad _ (hs hq)
    space := fun _ hq => h.ambient_x (hs hq)
    joint := h.ambient_joint ht'
  }

/-- Cost grows as B^1000 per memory iterate, affordable against primitive prices.
Also record spatial bounds for the base flow. -/
lemma report (hm : MaterialBounds B) :
    Report d B M where
  w _ ht := (hm (h.setup ht)).1.spatial
  v _ ht := (hm (h.setup ht)).2.1
  basis t ht j hj := by
    rw [show B^9 * (B^j)^1000 = B^8 * (B^128/timeRad B)^j * B by
      rw [show B^128/timeRad B = B^1000 by unfold timeRad; pay [h.hundred]]
      ring]
    exact (hm (h.setup ht)).2.2 h.static (h.ambient_static t) j (by omega)

/-! ## Sum and tail bounds -/

lemma order_le : (M : ℝ) ≤ B := by rw [h.large]; linarith

lemma one : 1 ≤ B := by linarith [h.hundred]

lemma boost (n : ℕ) : 1 ≤ B^n := one_le_pow₀ h.one

lemma bound (hr : Report d B M) {t} (ht : t ∈ d.J) {Y} (hp : d.Price B M t Y) (x : R3) :
    ‖d.sum M t x‖ ≤ Y*B^10 := by
  rw [Data.sum, Finset.sum_apply]
  refine (norm_sum_le_of_le _ (n := fun _ => Y*B^9) ?_).trans ?_
  · intro j hj
    rw [Pi.smul_apply, norm_smul, Data.coeff, Real.norm_eq_abs, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hj := Finset.mem_range.mp hj
    have hsp := ((hr.basis t ht j hj.le).spatial x trivial).norm_le
    pay [h.hundred, hsp, hp j hj, h.boost j]
  · simp
    pay [hp 0 (by have := h.order; omega), h.order_le,
      h.hundred, Nat.cast_nonneg (α := ℝ) M]

lemma radius_pos : 0 < radius B d.ν := by
  unfold radius rx; pay [h.hundred, h.visc]

omit h in
private lemma exp_ge (b : ℝ) : b ≤ Real.exp b :=
  by linarith [Real.add_one_le_exp b]

lemma radius_inv : (radius B d.ν)⁻¹ ≤ Real.exp B ^ 130 := by
  unfold radius rx; pay [h.hundred, h.visc, h.period, h.log, exp_ge B]

lemma bc {A} {f : VF} (hf : JetBoundOn 12 2 (radius B d.ν) f univ A) :
    bcNorm 12 f ≤ Real.exp B ^ 1600 * A := by
  have hs : 1 ≤ Real.exp B ^ 131 := by pay [h.hundred, exp_ge B]
  refine ((((hf.lower 1).scale hs).shrink ?_).sup_le univ_nonempty).trans ?_
  · norm_num
    pay [h.hundred, exp_ge B, h.radius_inv, h.radius_pos]
  · pay [hf.nonneg univ_nonempty, h.hundred, exp_ge B]

/-- Tail at final index M is extremely small even in BC 12 where we need it.
Note that inverse spatial radius can be expensive but fits inside exponential
losses. -/
lemma tail_bound (hr : Report d B M) (t) (ht : t ∈ d.J) :
    bcNorm 12 (d.tail M t) ≤ Real.exp B ^ 6000 / (B^M)^3000 := by
  have hm : M-1 < M := by have := h.order; omega
  have hp := h.price t ht _ hm
  rw [Nat.sub_add_cancel (by omega), pow_sub₀ _ (by pay [h.hundred]) (by omega)] at hp
  have hb : JetBoundOn 13 2 (radius B d.ν) (d.basis M t) univ (B^9 * (B^M)^1000) :=
    (hr.basis t ht M le_rfl).spatial.order (by have := h.order; omega)
  refine (h.bc ((hb.curl h.radius_pos).const_smul ((-1 : ℝ)^M*d.P M t))).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  norm_num [pdCost]
  pay [h.boost M, h.radius_pos, h.radius_inv, hp, h.hundred, exp_ge B]

/-- Can afford even exponential-in-B stability loss, for sufficiently large B. -/
lemma absorb (c : ℕ) (hB : Real.exp ((2001*c+6000 : ℕ)*10 : ℝ) ≤ B) :
    (Real.exp B ^ 2000 * Real.exp B)^c *
      (Real.exp B ^ 6000 / (B^M)^3000) ≤ (B^M)⁻¹ := by
  rw [← pow_succ, ← pow_mul, ← mul_div_assoc, ← pow_add]
  have he (n : ℕ) : Real.exp B ^ n = Real.exp (n*10 : ℝ)^M := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, h.large]; congr 1; ring
  rw [he]
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le hB M
  apply le_trans (div_le_div_of_nonneg_right hp (by pay [h.boost M]))
  pay [h.boost M]

lemma big_bc (f : VF) (hf : JetBoundOn (4*M) 2 (radius B d.ν) f univ (B^2)) :
    bcNorm 12 f ≤ Real.exp B ^ 2000 :=
  (h.bc (hf.order (by have := h.order; omega))).trans (by pay [h.hundred, exp_ge B])

lemma zero_bc : bcNorm 12 (0 : VF) ≤ Real.exp B ^ 6000 / (B^M)^3000 :=
  (JetBoundOn.sup_le (fun _ _ => JetBoundAt.zero) univ_nonempty).trans
    (by pay [h.boost M, Real.exp_pos B])

/-! ## Timed pairings -/

lemma norm_interval {f : ℝ → ℝ} {A} (hh : ∀ t ∈ d.J, |f t| ≤ A) :
    |∫ t in d.a..d.b, f t| ≤ A := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (C := A) ?_).trans ?_
  · rw [uIoc_of_le h.ab]
    exact fun t ht => hh t (Ioc_subset_Icc_self ht)
  · exact mul_le_of_le_one_right
      ((abs_nonneg _).trans (hh _ (left_mem_Icc.mpr h.ab)))
      (by rw [abs_of_nonneg (sub_nonneg.mpr h.ab)]; exact h.dur)

/-- For the jth term in the expansion, with a pairing factor f that already costs
j increments, integrate by parts n times. Each time we move a derivative onto f
we pay one increment but gain a primitive. -/
lemma ibp {j n} (hj : j+n < M)
    {f : ℝ → ℝ} (hf : JetBoundOn n 2 (timeRad B) f d.J (B^40 * (B^j)^1000)) :
    |∫ t in d.a..d.b, f t * d.P (j+1) t| ≤ B^41 / (B^(j+n))^3000 := by
  induction n generalizing j f with
  | zero =>
    rw [add_zero]
    apply h.norm_interval
    intro t ht
    rw [abs_mul]
    pay [h.boost j, h.hundred, h.price t ht j hj, (hf t ht).norm_le]
  | succ n ih =>
    have hn : ((n : ℝ)+1) ≤ B := le_trans (by exact_mod_cast (by omega : n+1 ≤ M)) h.order_le
    have hd : JetBoundOn n 2 (timeRad B) (deriv f) d.J (B^40 * (B^(j+1))^1000) := by
      intro t ht
      refine (((hf t ht).fderiv (by unfold timeRad; pay [h.hundred])).clm_apply
        (.const 1)).weaken ?_
      rw [pow_succ B j]
      norm_num
      unfold timeRad
      pay [h.hundred, h.boost j, hn, Nat.cast_nonneg (α := ℝ) n]
    have hp := h.prim (j+1) (by omega)
    have hpc := (h.prim j (by omega)).cont
    have hint := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (a := d.a) (b := d.b) (u := f) (u' := deriv f)
      (v := d.P (j+1+1)) (v' := d.P (j+1))
    rw [uIcc_of_le h.ab] at hint
    rw [hint,
      h.right (j+1) (by omega), h.left (j+1) (by omega),
      mul_zero, mul_zero, sub_zero, zero_sub, abs_neg, show j+(n+1) = j+1+n by omega]
    · exact ih (by omega) hd
    · exact fun t ht =>
        ((hf t ht).smooth.differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
    · exact fun _ ht => HasDerivR.deriv_of_continuous hp ordConnected_Icc hpc ht
    · exact hd.contDiffOn.continuousOn.intervalIntegrable_of_Icc h.ab
    · exact hpc.intervalIntegrable_of_Icc h.ab

omit h in
private lemma extract {n : ℕ} {t a A : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (h : JetBoundAt n 2 1 (fun p : ℝ × ℝ => f (t+a*p.1)) 0 A) :
    JetBoundAt n 2 a f t A := by
  let L := a⁻¹ • ContinuousLinearMap.inl ℝ ℝ ℝ
  refine (JetBoundAt.pull (a := -L t) (f := fun p : ℝ × ℝ => f (t+a*p.1)) (s := 1) L
    (by simpa using h) ?_).congr ?_
  · simp [L, norm_smul, ContinuousLinearMap.norm_inl, abs_of_pos ha, ha.ne']
  · filter_upwards with y
    congr 1
    simp [L, mul_add, ha.ne']

variable {N : ℕ} {Q : VF} {φ : ℝ → ℝ}
  (c : Check d B M N Q φ)

include c

lemma curl_jet : JetBoundOn (2*N) 2 1 (curl Q) univ (B^15) := by
  have hk : (2*N+1 : ℝ) ≤ B := by
    rw [h.large]; exact_mod_cast (by have := c.order; omega : 2*N+1 ≤ 10*M)
  refine (c.price.curl zero_lt_one).weaken ?_
  norm_num [pdCost]
  pay [h.hundred, hk, Nat.cast_nonneg (α := ℝ) N]

lemma boostN : B ≤ B^N := le_self_pow₀ h.one (by have := c.pos; omega)

/-- Pairing the jth impulse against a (curled) spatial test. We can afford the
**time** derivatives, because we are estimating a moment. -/
lemma moment_jet (hr : Report d B M) {j : ℕ} (hj : j < M) :
    JetBoundOn N 2 (timeRad B) (fun t => samplePair d.L (curl Q) (d.basis j t)) d.J
      (B^30 * (B^j)^1000) := by
  intro t ht
  apply extract (by unfold timeRad; pay [h.hundred])
  let G (_ : ℝ × ℝ) x := dotCLM ℝ (curl Q x)
  refine ((hr.basis t ht j hj.le).moment (by have := c.order; omega)
    (G := G) (C := B^15) ?_ ?_).weaken ?_
  · exact Eventually.of_forall (fun _ i x => congrArg (dotCLM ℝ) (c.per.curl i x))
  · intro x
    exact (JetBoundAt.pull (a := x) (B⁻¹ • ContinuousLinearMap.snd ℝ (ℝ × ℝ) R3)
      ((h.curl_jet c).everywhere _) (by simp [norm_smul]; pay [h.hundred])).map_of_le_one
        (dotCLM ℝ) norm_dotCLM_le
  · apply le_trans (le_abs_self _)
    simp only [abs_mul]
    pay [h.boost j, h.hundred, h.period, h.period_le, c.read]

lemma term (hr : Report d B M) {j} (hj : j < M) :
    |∫ t in d.a..d.b, φ t * (d.coeff j t * samplePair d.L (curl Q) (d.basis j t))| ≤
      ((B^N)^3)⁻¹ := by
  let f t := (-1 : ℝ)^j • (φ t * samplePair d.L (curl Q) (d.basis j t))
  rw [show (fun t => φ t * _) = fun t => f t * d.P (j+1) t by
    funext; unfold f Data.coeff; rw [smul_eq_mul]; ring]
  -- Differentiate f enough times that the final price uses primitive
  -- index at least N+1; no IBP needed at all if j ≥ N.
  refine (h.ibp (n := N-j) (by have := c.order; omega) ?_).trans ?_
  · have hg := (c.bump.shrink (by unfold timeRad; pay [h.hundred])).mul (h.moment_jet c hr hj)
    refine ((hg.const_smul _).order (by omega)).weaken ?_
    simp
    pay [h.boost j, h.hundred]
  · have h3 : B^N ≤ B^(j+(N-j)) := pow_le_pow_right₀ h.one (by omega)
    pay [h.hundred, h.boostN c, h3]

variable [KernelTheory]

lemma moment_sum {t} (ht : t ∈ d.J) :
    samplePair d.L (curl Q) (d.sum M t) =
      ∑ j ∈ Finset.range M, d.coeff j t * samplePair d.L (curl Q) (d.basis j t) := by
  have hp := (h.curl_jet c).contDiff.continuous
  rw [Data.sum, samplePair.sum_right _ _ _ hp]
  · simp_rw [samplePair.smul_right]
  · exact fun j _ => (((h.basis j).cx.slice t (h.sub ht)).smooth.continuous).const_smul _

variable (hsum : CxPer ∞ d.L (d.sum M) d.J) (herr : d.Error B M)
include hsum herr

lemma moment_close {t} (ht : t ∈ d.J) :
    |φ t * samplePair d.L Q (d.z t) -
      ∑ j ∈ Finset.range M, φ t * (d.coeff j t * samplePair d.L (curl Q) (d.basis j t))| ≤
      B^14 / B^M := by
  have hc := hsum.slice t ht
  have hz := (h.response.cx.slice t ht).smooth.continuous
  have hd := (contDiff_curl hc.smooth (k := 0) (by simp)).continuous
  rw [← Finset.mul_sum, ← h.moment_sum c ht, ← mul_sub, abs_mul,
    samplePair.curl_adj h.sol.pos (c.price.contDiff.of_le (by simp))
      (hc.smooth.of_le (by simp)) c.per hc.per,
    ← samplePair.sub_right _ c.price.contDiff.continuous hz hd]
  have he := samplePair.bound h.sol.pos
    (fun x _ => (c.price.everywhere x).norm_le)
    (J := d.z t - curl (d.sum M t)) (fun x _ => herr t ht x)
  pay [h.period, h.period_le, he, (c.bump _ ht).norm_le, h.boost M, h.hundred]

lemma cancel (hr : Report d B M) :
    |∫ t in d.a..d.b, φ t * samplePair d.L Q (d.z t)| ≤ (B^N)⁻¹ := by
  let g j t := φ t * (d.coeff j t * samplePair d.L (curl Q) (d.basis j t))
  -- No need here to lift continuity of the actual solution to its moment;
  -- we could even work with a totalized reading.
  by_cases hi : IntervalIntegrable (fun t => φ t * samplePair d.L Q (d.z t)) volume d.a d.b
  swap
  · rw [intervalIntegral.integral_undef hi, abs_zero]
    pay [h.boost N]
  have hg j (hj : j ∈ Finset.range M) : IntervalIntegrable (g j) volume d.a d.b := by
    have hj := Finset.mem_range.mp hj
    exact (c.bump.contDiffOn.continuousOn.mul ((h.coeff hj).cont.mul
      (h.moment_jet c hr hj).contDiffOn.continuousOn)).intervalIntegrable_of_Icc h.ab
  have he := h.norm_interval (fun _ => h.moment_close c hsum herr)
  rw [intervalIntegral.integral_sub hi
      (g := fun t => ∑ j ∈ Finset.range M, g j t)
      (by simp_rw [← Finset.sum_apply]; exact IntervalIntegrable.sum _ hg),
    intervalIntegral.integral_finsetSum hg] at he
  have ht := norm_sum_le_of_le (f := fun j => ∫ t in d.a..d.b, g j t)
    (Finset.range M) (fun j hj => h.term c hr (Finset.mem_range.mp hj))
  refine ((norm_le_norm_sub_add ..).trans (add_le_add he ht)).trans ?_
  have h3 : B^N * B^32 ≤ B^M := by rw [← pow_add]; exact pow_le_pow_right₀ h.one c.order
  simp
  pay [h.boost M, h.hundred, h.order_le, h.boostN c, h3, Nat.cast_nonneg (α := ℝ) M]

end Spec

/-! ## Conclusion by linear stability -/

/-- Literal memory estimate; uniform, with parameters as in `Spec`, once B is large. -/
public theorem eventually_near [KernelTheory] [Chamber.VarPairTheory] :
    ∀ᶠ B in atTop, ∀ d M, Spec d B M → Near d B M := by
  obtain ⟨c, hc⟩ := VarPairTheory.linear 0
  filter_upwards [eventually_material,
    eventually_ge_atTop (Real.exp ((2001*c+6000 : ℕ)*10 : ℝ))] with B hm hb
  intro d M h
  have hr := h.report hm
  obtain ⟨hsum, he⟩ := h.peel M le_rfl
  suffices err : d.Error B M by
    refine ⟨hsum, err, fun _ ht _ => h.bound hr ht, ?_, fun c => h.cancel c hsum err hr⟩
    intro x
    simpa [d.edge M _ h.right] using err d.b (right_mem_Icc.mpr h.ab) x
  intro t ht x
  have down {f : Movie} (hf : CxPer ∞ d.L f d.J) : CxRPer ((0+12 : ℕ) : ℕ∞ω) d.L f d.J :=
    (hf.of_le (by per_order)).cxRPer h.sol.pos isCompact_Icc
  have hexp := Spec.exp_ge B
  refine le_trans ((he.cx.slice t ht).of_le (nat_le_infty 0) |>.norm_le h.sol.pos x)
    (le_trans ?_ (h.absorb c hb))
  refine hc h.sol.pos h.ab
    (by linarith [h.dur]) (Chamber.visc_const h.visc.le) (by pay [h.hundred, hexp])
    (by pay [h.hundred]) (by pay [h.period, h.period_le, h.hundred, hexp])
    (by pay [h.period, h.hundred, hexp])
    (by pay [h.boost M, h.hundred, hexp])
    (down (h.sol.smooth.1.cx.mono h.sub)) (down (h.sol.cx.mono h.sub))
    (down (he.cx.biotSavart h.sol.pos)) (down h.tail_cx) (he.cx.of_le (by per_order)) he.eqn
    (fun _ hu => h.sol.div_w _ (h.sub hu))
    (fun _ hu => h.big_bc _ (hr.v _ hu)) (fun _ hu => h.big_bc _ (hr.w _ hu))
    (fun _ hu => h.grad _ (h.sub hu)) (fun _ hu => h.vort _ (h.sub hu))
    ?_ (h.tail_bound hr) ?_ t ht
  · rw [h.init, d.edge M _ h.left, sub_zero]
    exact h.zero_bc
  · intro u _
    rw [sub_self]
    exact h.zero_bc

end StableCascade.ActivationMemory.Memory

end

end OAI.MathematicalPhysics.NavierStokes
