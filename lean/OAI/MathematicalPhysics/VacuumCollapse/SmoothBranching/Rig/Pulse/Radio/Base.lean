module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.FourierAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierEuclidean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraDominated
public import Mathlib.Data.Set.Finite.List
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Flat regular-source Fourier inversion: interfaces

We use a fixed radial Littlewood-Paley partition of unity and invert the
matrix symbol with simple poles at each frequency scale. This file develops
common language for solving at unit scale, and for testing an emitted free
wave spectrum from quadratic data.

* `RadioTheory` gives a unit-frequency solution operator. It acts on
  complex Fourier data, smoothly depending on parameters, at all frequencies
  but uses just the values in one annulus. Its output is the real field:
  input typically Hermitian-symmetric.
* `ReceptionTheory` says that on special quadratic data, when testing
  the null restriction with a matrix-test amplitude off a certain set of
  directions and annihilating the range of the symbol, the result is
  zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Radio

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Filter Set MeasureTheory Micro Zoom Cyl EAlg
open Complex (I)
open scoped Topology ContDiff FastInstances FastInstances.Normed
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "Y" => V 3
local notation "H" => Ten ℝ
local notation "C" => Ten ℂ

/-! ### Low pass cutoff -/

section

variable {n : ℕ}

/-- Smooth radial bump, 1 on the unit ball, 0 off the ball of radius 2. -/
def χ (x : V n) := Real.smoothTransition (2 - (rad x)^2)

lemma χ_cd : ContDiff ℝ ∞ (@χ n) := by
  refine Real.smoothTransition.contDiff.comp (contDiff_const.sub ?_)
  simp_rw [rad_sq]
  unfold dotProduct
  fun_prop

lemma χ_low {x : V n} (h : rad x ≤ 1) : χ x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [rad_nonneg x])

lemma χ_high {x : V n} (h : 2 ≤ rad x) : χ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

lemma χ_range (x : V n) : χ x ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma χ_neg (x : V n) : χ (-x) = χ x := by simp only [χ, rad_neg]

lemma χ_compact : HasCompactSupport (@χ n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_rad _).trans (le_of_not_ge fun hh => hx (χ_high hh))

end

/-- Band-pass. -/
def ψ (q : X) := χ q - χ ((2 : ℝ) • q)

lemma ψ_cd : ContDiff ℝ ∞ ψ := χ_cd.sub (χ_cd.comp (by fun_prop))

lemma ψ_neg (q : X) : ψ (-q) = ψ q := by simp only [ψ, smul_neg, χ_neg]

def ringBand := {q : X | rad q ∈ Icc (1/2) 2}

lemma ring_compact : IsCompact ringBand := by
  refine (isCompact_closedBall 0 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) ?_
  intro q h
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_rad _).trans h.2

lemma ψ_support : Function.support ψ ⊆ ringBand := by
  intro q h
  change χ q - χ ((2 : ℝ) • q) ≠ 0 at h
  have g : rad ((2 : ℝ) • q) = 2 * rad q := by
    rw [rad_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  constructor
  · by_contra! he
    exact h (sub_eq_zero.mpr ((χ_low (by linarith)).trans (χ_low (by linarith)).symm))
  · by_contra! he
    exact h (sub_eq_zero.mpr ((χ_high (by linarith)).trans (χ_high (by linarith)).symm))

lemma ψ_nonneg (q : X) : 0 ≤ ψ q := by
  apply sub_nonneg.mpr
  rcases le_total (rad q) 1 with h | h
  · rw [χ_low h]
    exact (χ_range _).2
  · rw [χ_high (by rw [rad_smul]; norm_num; linarith)]
    exact (χ_range _).1

/-! ### Complexified operator -/

open ContinuousLinearMap

def liftR : H →L[ℝ] C :=
  pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

def re : C →L[ℝ] H :=
  pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)

def cc : C →L[ℝ] C :=
  pi fun i => Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)

lemma re_liftR (a : H) : re (liftR a) = a := rfl

lemma re_cc (a : C) : re (cc a) = re a := rfl

open scoped ComplexConjugate

lemma cc_liftR (a : H) : cc (liftR a) = liftR a :=
  funext fun _ => Complex.conj_ofReal _

lemma cc_smul (z : ℂ) (a : C) : cc (z • a) = conj z • cc a :=
  funext fun i => map_mul (starRingEnd ℂ) z (a i)

local notation "D" => Mat 10 10

def actR (M : D) : H →L[ℝ] H :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)

def act : D →L[ℝ] (C →L[ℂ] C) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.mulVecLin (M.map Complex.ofReal))
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext; intro x; funext i
      change (∑ j, (((A i j + B i j : ℝ) : ℂ)) * x j) =
          (∑ j, (A i j : ℂ) * x j) + (∑ j, (B i j : ℂ) * x j)
      simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro c A
      apply ContinuousLinearMap.ext; intro x; funext i
      change (∑ j, ((c * A i j : ℝ) : ℂ) * x j) = c • (∑ j, (A i j : ℂ) * x j)
      simp only [Complex.ofReal_mul, mul_assoc, Complex.real_smul, Finset.mul_sum]
  }

lemma act_eq (M : D) (x : C) : act M x = (M.map Complex.ofReal) *ᵥ x := rfl

lemma act_one (x : C) : act 1 x = x := by
  rw [act_eq, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.one_mulVec]

lemma act_mul (M N : D) (x : C) : act (M*N) x = act M (act N x) := by
  have h : (M*N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
    ext i j : 2
    simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [act_eq, h, ← Matrix.mulVec_mulVec]
  rfl

lemma lift_act (M : D) (x : H) : liftR (M *ᵥ x) = act M (liftR x) := by
  funext i
  change ((∑ j, M i j * x j : ℝ) : ℂ) = ∑ j, (M i j : ℂ) * x j
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]

lemma re_act (M : D) (x : C) : re (act M x) = M *ᵥ re x := by
  funext i
  change (∑ j, (M i j : ℂ) * x j).re = ∑ j, M i j * (x j).re
  simp

/-- Complexified flat operator and symbol. -/
def PC (f : X → C) (z : X) : C :=
  -(∑ i, ∑ j, act (flatCoeff i j) (pd i (pd j f) z))

def lamp (q : X) := act (Λ 0 q)

lemma lift_PC {f : Fabric} {z : X} (hf : ContDiffAt ℝ 2 f z) :
    liftR (flatP f z) = PC (fun y => liftR (f y)) z := by
  have h (i j : Fin 4) : pd i (pd j (fun y => liftR (f y))) z = liftR (pd i (pd j f) z) :=
    pds_clm_comp (l := [i, j]) _ hf
  simp only [flatP, PC, h, map_neg, map_sum, lift_act]

lemma re_PC {f : X → C} {z : X} (hf : ContDiffAt ℝ 2 f z) :
    re (PC f z) = flatP (fun y => re (f y)) z := by
  have h (i j : Fin 4) : pd i (pd j (fun y => re (f y))) z = re (pd i (pd j f) z) :=
    pds_clm_comp (l := [i, j]) _ hf
  simp only [flatP, PC, h, map_neg, map_sum, re_act]

lemma lamp_scale (s : ℝ) (q : X) :
    lamp (s • q) = (s^2) • lamp q := by rw [lamp, Λ_smul, map_smul]; rfl

lemma lamp_eq (q : X) (v : C) :
    lamp q v =
      -(∑ i, ∑ j, act (flatCoeff i j) ((I * q i) • (I * q j) • v)) := by
  have a (x y : ℝ) : I * x * (I * y) = - ((x * y : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    linear_combination (x * y : ℂ) * Complex.I_sq
  simp only [lamp, ←flatCoeff_symbol, map_sum, map_smul, sum_apply, smul_apply,
    smul_smul, a, neg_smul, Complex.coe_smul, map_neg, Finset.sum_neg_distrib, neg_neg]
  simp only [← Complex.coe_smul, map_smul]

/-! ### Real projection -/

/-- Hermitian frequency data. -/
def Paired (g : X → C) := ∀ q, g (-q) = cc (g q)

lemma ft_paired {f : Fabric} (hf : Integrable f) :
    Paired (ft (fun y => liftR (f y))) := by
  intro q
  unfold ft
  rw [← cc.integral_comp_comm (integrable_ft_integrand
    (liftR.integrable_comp hf) q)]
  simp only [cc_smul, cc_liftR, neg_dotProduct, neg_neg]
  simp only [cis, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, map_neg, neg_mul_neg]

/-- Even band after real projection. -/
lemma re_ift_split {g : X → C} (hg : Paired g) {θ : X → ℝ}
    (hsymm : ∀ q, θ q + θ (-q) = 2 * ψ q)
    (hi : Integrable fun q => θ q • g q) (z : X) :
    re (ift (fun q => θ q • g q) z) = re (ift (fun q => ψ q • g q) z) := by
  have h : (fun q => θ (-q) • g q) = (fun q => cc (θ (-q) • g (-q))) := by
    funext q
    rw [map_smul, ← hg, neg_neg]
  have hi' : Integrable (fun q => θ (-q) • g q) := by
    rw [h]
    exact cc.integrable_comp (hi.comp_neg)

  have hc : ift (fun q => θ (-q) • g q) z = cc (ift (fun q => θ q • g q) z) := by
    unfold ift
    rw [map_smul, ← cc.integral_comp_comm (integrable_ift_integrand hi z)]
    rw [h, ← integral_neg_eq_self]
    simp only [neg_neg, neg_dotProduct, cc_smul]
    simp [cis, ← Complex.exp_conj]
  apply smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0)
  beta_reduce
  conv_rhs =>
    rw [← map_smul, ← ift_real_smul]
    simp only [smul_smul, ← hsymm, add_smul]
    rw [ift_add hi hi', hc, map_add, re_cc]
  rw [two_smul]

/-! ### Receiver -/

/-- Test null spectrum via a smooth compact amplitude matrix, away
from zero and annihilating the symbol's range. Incorporate point of
observation (phase), selectors and residue factor in the receiver. -/
abbrev Receiver := Y → C →L[ℂ] C

structure Tuned (r : Receiver) : Prop where
  compact : HasCompactSupport r
  cd : ContDiff ℝ ∞ r
  zero : 0 ∉ tsupport r
  null (η : Y) (v : C) : r η (lamp (Profile.freq η) v) = 0

def hear (r : Receiver) (g : X → C) : C :=
  ∫ η, r η (g (Profile.freq η))

def scan (l : ℝ) (f : Fabric) (q : X) : C :=
  ft (fun y => liftR (f y)) (l • q)

def blackout (s : ℝ) (f : Fabric) : Fabric :=
  fun z => χ (s⁻¹ • z) • f z

/-- Receiver supported off beam S with positive (arbitrarily tiny) gap. -/
def Guarded (S : Set Y) (r : Receiver) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ η, r η ≠ 0 → ∀ v ∈ S, rad v = 1 → δ ≤ rad (dir η - v)

class ReceptionTheory : Prop where
  dead [Zoom] [Early] {f : Hy Fabric} {S : Hy (Set Y)}
    (hf : Quadratic S f) :
    Ev (∀ l : ℝ, 0 < l → ∀ r : Receiver, Tuned r → Guarded S r →
      Tendsto (fun s => hear r (scan l (blackout s f))) atTop (𝓝 0))

section
variable {r : Receiver}

lemma Tuned.integrable (hr : Tuned r) {g : X → C} (hg : Continuous g) :
    Integrable (fun η => r η (g (Profile.freq η))) := by
  refine (hr.cd.continuous.clm_apply
    (hg.comp Profile.continuous_freq)).integrable_of_hasCompactSupport ?_
  apply HasCompactSupport.of_support_subset_isCompact hr.compact
  intro η h
  exact subset_tsupport _ (fun e => h (by dsimp; rw [e]; rfl))

lemma hear_scan_add (hr : Tuned r) (l : ℝ) {f g : Fabric}
    (hf : Integrable f) (hg : Integrable g) :
    hear r (scan l (f + g)) = hear r (scan l f) + hear r (scan l g) := by
  have h := liftR.integrable_comp hf
  have h' := liftR.integrable_comp hg
  have hf' : Continuous (scan l f) :=
    (continuous_ft h).comp (by fun_prop)
  have hg' : Continuous (scan l g) :=
    (continuous_ft h').comp (by fun_prop)
  unfold hear
  rw [← integral_add (hr.integrable hf') (hr.integrable hg')]
  unfold scan
  simp only [Pi.add_apply, map_add, ft_add h h']

lemma scan_cd (l : ℝ) {f : Fabric} (hc : Continuous f) (hs : HasCompactSupport f) :
    ContDiff ℝ ∞ (scan l f) :=
  (contDiff_ft (liftR.continuous.comp hc) (hs.comp_left (map_zero liftR))).comp (by fun_prop)

lemma scan_paired (l : ℝ) {f : Fabric} (hf : Integrable f) :
    Paired (scan l f) := by
  intro q
  rw [scan, smul_neg]
  exact ft_paired hf _

end

/-! ### Unit radio -/

structure Switch (m : Selector) : Prop where
  partition (w : Y) (hw : rad w = 1) : m .past w + m .future w = 1
  cd (h : Half) : ContDiff ℝ ∞ (m h)

lemma switch [Zoom] {m : Hy Selector} (hm : Selects m) :
    Ev (Switch m) := by
  filter_upwards [hm.partition, hm.smooth] using fun i => Switch.mk

/-- Quiet-direction condition at any dihedral scale.
We determine the appropriate half simply by sign of time. -/
def Break [Zoom] (m : Hy Selector) (z : Hy X) : Prop :=
  ∃ h : Hy Half, Ev (0 ≤ h.sign * z 0) ∧ Clear (Function.support (m h)) (bearing h z)

/-- Both thin and quiet estimates. -/
structure Covers [Zoom] (β : Budget) (m : Hy Selector) (r A : Hy ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Hy (X → E)) (z : Hy X) : Prop where
  thin : Thin β r A u z
  reg : Break m z → Reg β r A u z

/-- Inversion at unit frequency. -/
structure RadioOp where
  play : Selector → (X → C) → Fabric
  smooth {m : Selector} (hm : Switch m) {g : X → C}
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (play m g)
  image {m : Selector} (hm : Switch m) {g : X → C}
    (hg : ContDiff ℝ ∞ g) (hp : Paired g) (z : X) :
    flatP (play m g) z = re (ift (fun q => ψ q • g q) z)
  /-- Changing the selector emits a wave determined by the restriction to
  the forward null cone, via a receiver. -/
  changePlay {m n : Selector} (hm : Switch m) (hn : Switch n) (z : X) :
    ∃ r : Receiver, Tuned r ∧
      (∀ η, r η ≠ 0 → ∃ h, m h (dir η) ≠ n h (dir η)) ∧
      ∀ g : X → C, ContDiff ℝ ∞ g → play m g z - play n g z = re (hear r g)
  streams {I : Type} [TopologicalSpace I] [FirstCountableTopology I]
    {K : Hy (Set I)} (hK : Ev (IsCompact K))
    {m : Hy (I → Selector)} (hm : Ev (∀ t ∈ K, Switch (m t)))
    (hloc : Ev (∀ t ∈ K, ∀ᶠ s in 𝓝[K] t, m s = m t))
    {g : Hy (I → X → C)} (hg : Streams K g)
    (hc : Ev (∀ t ∈ K, ContDiff ℝ ∞ (g t))) :
    Streams K (fun t => play (m t) (g t))
  estimate [Zoom] {β : Budget} (hb : subp ≤ β)
    {m : Hy Selector} (hm : Selects m) {g : Hy (X → C)} (hg : Ev (ContDiff ℝ ∞ g))
    {A : Hy ℝ} (ha : ∀ q : Hy X, Ev (q ∈ ringBand) → AllJetAt β A g q) (z : Hy X) :
    Covers β m 1 (A / R 1 z) (play m g) z

class RadioTheory : Prop where
  op : Nonempty RadioOp

/-! ### Spending rapid decay -/

section

variable {E F G L : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup L] [NormedSpace ℝ L]

lemma cheap_any {β : Budget} {x y : Hy ℝ} (h : x ≺₀[β] y) :
    Ev (|x| ≤ |y|) := by
  rcases h with h|h
  · exact h.mono fun e => by change x = 0 at e; rw [e, abs_zero]; exact abs_nonneg _
  exact h.strict.lt.mono fun h => h.le

/-- To transfer a jet bound when an arbitrary gain in s is available, it
suffices to transfer without gain in any larger budget where s is cheap. -/
lemma promote {β : Budget} {s A : Hy ℝ}
    {f : Hy (E → F)} {g : Hy (G → L)} {x : Hy E} {y : Hy G}
    (hs : Ev (0 < s)) (W' : Hy ℝ)
    (hf : ∀ n : ℕ, AllJetAt β (A / s^n) f x)
    (transfer : ∀ b : Budget, β ≤ b → s ≲[b] 1 → ∀ B : Hy ℝ,
      AllJetAt b B f x → AllJetAt b (B * W') g y) :
    AllJetAt β (A * W') g y := by
  by_cases h : s ≲[β] 1
  · exact transfer _ le_rfl h _ ((hf 0).mono (by ugrow [hs]))
  replace h : 1 ≺[β] s := h
  have hs' : Huge 0 s := by
    intro d hd
    obtain ⟨c, hc⟩ := std_zero_iff.mp hd
    have h₁ : d ≺[β] s := by ugrow [hc, h]
    filter_upwards [h₁.strict.lt, hs] with i h₁ hs
    grind

  let b := Budget.poly 0 s
  have hb : β ≤ b := by
    by_contra h'
    have hi := (total_of (· ≤ ·) β b).resolve_left h'
    exact h (hs'.same_poly.1.mono hi)
  obtain ⟨n, hn, hn'⟩ := overspill (fun k => |jnorm k f x| ≤ |A / s^k|) (fun k => by
    apply cheap_any (β := β)
    have t := (hf (k+1) k).bound
    simp only [pow_succ] at t
    ugrow [hs, h, t])
  have cheap : 1 ≺[b] s ^ n := by
    rw [show b = Budget.poly 0 s from rfl, hs'.strict_poly_iff]
    intro d hd
    obtain ⟨r, hr⟩ := std_zero_iff.mp hd
    filter_upwards [hr, hs'.one_lt, hn (eventually_ge_atTop (⌈r⌉₊+1))] with i e h k
    change ⌈r⌉₊ < n at k
    rw [e, abs_one, mul_one, abs_of_pos (pow_pos (by linarith) _), ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt h
      ((Nat.le_ceil r).trans_lt (by exact_mod_cast k))
  have hf' : AllJetAt b (A / s^n) f x := by
    intro k
    refine ⟨(hf 0 k).cd, .of_abs_le ?_⟩
    filter_upwards [hn', hn (eventually_ge_atTop k)] with i hi hk
    refine le_trans ?_ hi
    rw [abs_of_nonneg (jnorm_nonneg ..), abs_of_nonneg (jnorm_nonneg ..)]
    exact jnorm_mono hk
  intro k
  have g' := transfer b hb hs'.same_poly.1 _ hf' k
  exact ⟨g'.cd, .of_abs_le (cheap_any (β := b) (by ugrow [g'.bound, cheap]))⟩

end

section
variable {E F G L : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup L] [NormedSpace ℝ L]

lemma promote' {β : Budget} {s A : Hy ℝ}
    {f : Hy (E → F)} {g : Hy (G → L)} {x : Hy E} {y : Hy G}
    (hs : Ev (0 < s))
    (hf : ∀ n : ℕ, AllJetAt β (A / s^n) f x)
    (transfer : ∀ b : Budget, β ≤ b → s ≲[b] 1 → ∀ B : Hy ℝ,
      AllJetAt b B f x → AllJetAt b B g y) :
    AllJetAt β A g y := by
  simpa only [mul_one] using promote hs 1 hf (g := g) (y := y)
    (fun b hb h B hf => (transfer b hb h B hf).mono (by ugrow []))

end

/-! ### Rapid Fourier decrease -/

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma jet_of_pds {β : Budget} {A : Hy ℝ} {f : Hy (V n → E)} {x : Hy (V n)}
    (hf : ∀ n : ℕ, Ev (ContDiffAt ℝ n f x))
    (hb : ∀ l : List (Fin n), ‖pds l f x‖ ≲[β] A) :
    AllJetAt β A f x := by
  intro k
  refine JetAt.of_pds (hf k) ?_ (.const _)
  intro l h
  obtain ⟨w, hw⟩ := std_zero_iff.mp (Ultra.Std.of_mem_finite (.const _)
    (.of_forall (List.finite_length_le (Fin n) k)) h)
  exact (Budget.Bound.of_ev_eq (by filter_upwards [hw] with i h using h ▸ rfl)).trans (hb w)

/-- Family with jets bounded, supported in a standard compact. -/
structure Boxed (β : Budget) (A : Hy ℝ) (f : Hy (V n → E)) : Prop where
  box : ∃ s : Set (V n), IsCompact s ∧ Ev (Function.support f ⊆ s)
  jet (x : Hy (V n)) : AllJetAt β A f x

variable {β : Budget} {A : Hy ℝ} {f : Hy (V n → E)}

lemma boxed {s : Set (V n)} (hs : IsCompact s)
    (hsupp : Ev (Function.support f ⊆ s))
    (h : ∀ x : Hy (V n), Ev (x ∈ s) → AllJetAt β A f x) :
    Boxed β A f := by
  refine ⟨⟨s, hs, hsupp⟩, fun x => ?_⟩
  by_cases hx : Ev (x ∈ s)
  · exact h x hx
  apply AllJetAt.zero.congr
  filter_upwards [ev_not.mpr hx, hsupp] with i hx hsupp
  filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact not_not.mp fun h => hy (hsupp h)

lemma Boxed.fixed {g : V n → E} (hc : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    Boxed β 1 g :=
  boxed hs (.of_forall fun h => subset_tsupport _ h) fun _ =>
    AllJetAt.of_compact hs (fun _ _ => hc.contDiffAt)

lemma Boxed.cd (hf : Boxed β A f) (k : ℕ) : Ev (ContDiff ℝ k f) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  exact fun x => (hf.jet x k).cd

lemma Boxed.cs (hf : Boxed β A f) : Ev (Continuous f ∧ HasCompactSupport f) := by
  obtain ⟨s, hs, h⟩ := hf.box
  filter_upwards [hf.cd 0, h] with i hc h using
    ⟨hc.continuous, .of_support_subset_isCompact hs h⟩

end
section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {β : Budget} {A : Hy ℝ} {f : Hy (V n → E)}

lemma Boxed.ft_decay (hf : Boxed β A f) (q : Hy (V n)) (k : ℕ) :
    ‖ft f q‖ ≲[β] A / brk q ^ k := by
  obtain ⟨s, hs, h⟩ := hf.box
  obtain ⟨r, hr, hb⟩ := hs.isBounded.exists_pos_norm_le
  obtain ⟨c, hc, _, hd⟩ := β.uniform (fun t : List (Fin n) × V n => t.1.length ≤ k)
    (fun t => ‖pds t.1 f t.2‖) (fun _ => A) fun t ht =>
      (JetAt.pds (k:=0) t.1 ((hf.jet t.2 k).of_le (by simpa using ht))).val
  have g : Ev (‖ft f q‖ * brk q ^ k ≤ (1+n : ℝ)^k * (c * |A|) * (2*r)^n) := by
    filter_upwards [hf.cd k, hd, h] with i hi hd h
    have hs' : tsupport f ⊆ Metric.closedBall 0 r := closure_minimal (fun y hy => by
      simpa using hb y (h hy)) Metric.isClosed_closedBall
    simpa using norm_ft_decay zero_lt_one hr.le hi hs' (B := c*|A|) (fun l hl y => by
      simpa using hd (l, y) hl) q
  have p : Ev (0 < brk q^k) := .of_forall (pow_pos (brk_pos _) _)
  ugrow [p, g, β.bound_one.mpr hc, β.const ((1+n : ℝ)^k), β.const ((2*r)^n)]

lemma Boxed.ft (hf : Boxed β A f) (q : Hy (V n)) (k : ℕ) :
    AllJetAt β (A / brk q ^ k) (ft f) q := by
  refine jet_of_pds (fun n => hf.cs.mono fun h =>
    ((contDiff_ft h.1 h.2).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) ?_
  intro l
  have hf' : Boxed β A (fun y => freqMon (-I) l y • f y) := by
    obtain ⟨s, hs, hsupp⟩ := hf.box
    apply boxed hs
    · filter_upwards [hsupp] with i h
      exact fun y hy => h (fun he => hy (by simp only [he, smul_zero]))
    intro x hx
    have cd : ContDiff ℝ ∞ (freqMon (-I) l) := by
      clear hf
      induction l with
      | nil => exact contDiff_const
      | cons _ _ ih =>
        unfold freqMon
        simp only [List.map_cons, List.prod_cons]
        refine ContDiff.mul ?_ ih
        exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (by fun_prop))
    exact ((AllJetAt.of_compact hs (fun _ _ => cd.contDiffAt) hx).bilinear
      (lsmul ℝ ℂ) (hf.jet x)).mono (by ugrow [])
  refine Budget.Bound.trans (.of_ev_eq ?_) (hf'.ft_decay q k)
  filter_upwards [hf.cs] with i h
  rw [pds_ft h.1 h.2 l]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : Hy G} {p : Hy (G → V n)}

lemma Boxed.ft_plot (hf : Boxed β A f)
    (hp : AllJetAt β (brk (p x)) p x) (k : ℕ) :
    AllJetAt β (A / brk (p x)^k) (fun y => Micro.ft f (p y)) x := by
  refine promote' (s := brk (p x)) (f := Micro.ft f) (x := p x)
    (.of_forall (brk_pos _)) (fun i => ?_) ?_
  · simpa only [pow_add, div_div] using hf.ft (p x) (k+i)
  intro b hb h B hB
  exact ((hp.mono_budget hb).mono h).comp_left hB

lemma Boxed.ift_plot (hf : Boxed β A f)
    (hp : AllJetAt β (brk (p x)) p x) (k : ℕ) :
    AllJetAt β (A / brk (p x)^k) (fun y => ift f (p y)) x := by
  simp only [ift_eq_ft]
  exact ((hf.ft_plot (p := fun y => -p y) (by simpa only [brk_neg] using hp.neg) k).const_smul
    (.const _)).mono (by simp only [brk_neg, one_mul]; exact .rfl)

end

/-! ### Continuity through order -/

section

variable {J : Type} [TopologicalSpace J]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Jointly continuous derivatives through order n. -/
def On (K : Set J) (n : ℕ) (f : J → E → F) :=
  ∀ t ∈ K, ∀ x, TendsCAt n (𝓝[K] t) f (f t) x

lemma streams_iff {K : Hy (Set J)} {f : Hy (J → E → F)} :
    Streams K f ↔ ∀ n : ℕ, Ev (On K n f) := by
  simp only [On, ev_forall, ev_imp]
  constructor
  · exact fun h n t ht x => h.arrives ht x n
  · exact fun h t ht x _ n => h n t ht x

variable {α : Type} [MeasurableSpace α] {μ : Measure α}
  {K : Set J} {f : α → J → E → F} {n : ℕ}

/-- Local domination. -/
structure Here (μ : Measure α) (K : Set J) (n : ℕ) (f : α → J → E → F) : Prop where
  good (t : J) (ht : t ∈ K) (a : α) : ContDiff ℝ n (f a t)
  meas (t : J) (ht : t ∈ K) (x : E) : AEStronglyMeasurable (fun a => f a t x) μ
  bound (x : E) : ∃ g : α → ℝ, Integrable g μ ∧
    ∀ᶠ y in 𝓝 x, ∀ t ∈ K, ∀ a, jnorm n (f a t) y ≤ g a

omit [TopologicalSpace J] in
lemma Here.dom (h : Here μ K n f) {t : J} (ht : t ∈ K) (x : E) :
    JetDominated μ n (fun a => f a t) x := by
  obtain ⟨g, hg, b⟩ := h.bound x
  exact ⟨.of_forall (h.meas t ht), _, b, g, hg, .of_forall fun a _ hy =>
    ⟨(h.good t ht a).contDiffAt, hy t ht a⟩⟩

variable [FirstCountableTopology J] [FiniteDimensional ℝ E]

lemma Here.on (h : Here μ K n f) (hf : ∀ a, On K n (f a)) :
    On K n (fun t x => ∫ a, f a t x ∂μ) := by
  intro t ht x
  have ev : ∀ᶠ z in 𝓝[K] t ×ˢ 𝓝 x, z.1 ∈ K :=
    tendsto_fst.eventually self_mem_nhdsWithin
  refine ⟨(h.dom ht x).contDiffAt,
    fun hn _ => ev.mono fun z hz => (h.dom hz z.2).contDiffAt.of_le hn, ?_⟩
  intro k hk
  have hn : k ≤ n := by exact_mod_cast hk
  rw [((h.dom ht x).of_le hn).iter_eq]
  refine Tendsto.congr' (f₁ := fun z => ∫ a, iteratedFDeriv ℝ k (f a z.1) z.2 ∂μ)
    (ev.mono fun z hz => ((h.dom hz z.2).of_le hn).iter_eq.symm) ?_
  obtain ⟨g, hg, b⟩ := h.bound x
  refine tendsto_integral_filter_of_dominated_convergence g
    (ev.mono fun z hz => ((h.dom hz z.2).of_le hn).integrable_iter.aestronglyMeasurable)
    ?_ hg (.of_forall fun a => (hf a t ht x).tendsto_jet k hk)
  filter_upwards [ev, tendsto_snd.eventually b] with z hz b using
    .of_forall fun a => jnorm_le_iff.mp (b z.1 hz a) k hn

variable [NormedAddCommGroup α] [NormedSpace ℝ α]
  [BorelSpace α] [FiniteDimensional ℝ α] [IsFiniteMeasureOnCompacts μ]

lemma on_integral (hK : IsCompact K) {g : J → E × α → F}
    (hg : On K n g) {s : Set α} (hs : IsCompact s)
    (hsupp : ∀ t ∈ K, ∀ x a, g t (x, a) ≠ 0 → a ∈ s) :
    On K n (fun t x => ∫ a, g t (x, a) ∂μ) := by
  let f (a : α) (t : J) (x : E) := g t (x, a)
  have hf (a : α) : On K n (f a) := fun t ht x =>
    (tendsCAt_id.prodMk tendsCAt_fixed).andThen (hg t ht (x, a))
  refine Here.on ⟨?_, ?_, ?_⟩ hf
  · exact fun t ht a => contDiff_iff_contDiffAt.mpr fun x => (hf a t ht x).contDiffAt
  · intro t ht x
    have c : Continuous (g t) := continuous_iff_continuousAt.mpr fun p =>
      (hg t ht p).contDiffAt.continuousAt
    exact (c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  intro x
  let S := (K ×ˢ s) ×ˢ Metric.closedBall x 1
  have hS : IsCompact S := (hK.prod hs).prod (isCompact_closedBall ..)
  have c : ContinuousOn (fun z => jnorm n (f z.1.2 z.1.1) z.2) S := by
    simp only [jnorm, jnormWithin, iteratedFDerivWithin_univ]
    refine ContinuousOn.finset_sup'_apply _ (fun k hk => ContinuousOn.norm ?_)
    rw [Finset.mem_Iic] at hk
    rintro ⟨⟨t, a⟩, y⟩ hy
    have h : TendsCAt n (𝓝[K] t ×ˢ 𝓝[s] a)
        (fun p => f p.2 p.1) (f a t) y :=
      (tendsCAt_id.prodMk (tendsCAt_const (tendsto_snd.mono_right nhdsWithin_le_nhds)))
        |>.andThen ((hg t hy.1.1 (y, a)).reindex tendsto_fst)
    unfold ContinuousWithinAt S
    rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq]
    exact (h.tendsto_jet k (by exact_mod_cast hk)).mono_left
      (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  obtain ⟨c, hc⟩ := hS.bddAbove_image c
  refine ⟨s.indicator (fun _ => c),
    (continuousOn_const.integrableOn_compact hs).integrable_indicator hs.measurableSet, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy t ht a
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha]
    exact hc ⟨((t, a), y), ⟨⟨ht, ha⟩, hy⟩, rfl⟩
  have hz (x) : g t (x, a) = 0 := not_not.mp fun h => ha (hsupp t ht x a h)
  simp [hz, ha, jnorm_le_iff]

lemma streams_integral {K : Hy (Set J)} (hK : Ev (IsCompact K)) {g : Hy (J → E × α → F)}
    (hg : Streams K g) {s : Hy (Set α)} (hs : Ev (IsCompact s))
    (hsupp : Ev (∀ t ∈ K, ∀ x a, g t (x, a) ≠ 0 → a ∈ s)) :
    Streams K (fun t x => ∫ a, g t (x, a) ∂μ) := by
  refine streams_iff.mpr (fun n => ?_)
  filter_upwards [hK, streams_iff.mp hg n, hs, hsupp] using fun i a b => on_integral a b

end

/-! Closure properties for streams (local notation here promotes
`Streams` to its own namespace). -/

section

variable {J : Type} [TopologicalSpace J] {K : Hy (Set J)}
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Local synonym for `Streams`. -/
abbrev Live := Streams (I := J) (E := E) (F := F)

namespace Live

variable {f g : Hy (J → E → F)}

lemma congr (hf : Live K f) (h : Ev (∀ t ∈ K, f t = g t)) : Live K g := by
  intro t ht x hx
  refine (hf ht hx).congr ht ?_
  filter_upwards [h] with i hi
  exact (tendsto_fst.eventually self_mem_nhdsWithin).mono fun z hz => congrFun (hi _ hz) _

lemma cd (hf : Live K f) (n : ℕ) :
    Ev (∀ t ∈ K, ContDiff ℝ n (f t)) :=
  (streams_iff.mp hf n).mono fun h t ht =>
    contDiff_iff_contDiffAt.mpr fun x => (h t ht x).contDiffAt

lemma fixed {u : Hy (E → F)} (hu : Ev (ContDiff ℝ ∞ u)) :
    Live K (fun _ => u) :=
  fun _ _ _ _ => Arrives.fixed fun _ => hu.mono fun h =>
    h.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

lemma constant (a : Hy F) : Live K (fun _ (_ : E) => a) :=
  fixed (.of_forall contDiff_const)

lemma add (hf : Live K f) (hg : Live K g) : Live K (fun t y => f t y + g t y) :=
  fun _ ht _ hx => (hf ht hx).add (hg ht hx)

lemma sub (hf : Live K f) (hg : Live K g) : Live K (fun t y => f t y - g t y) :=
  fun _ ht _ hx => (hf ht hx).sub (hg ht hx)

lemma smul {u : Hy (J → E → ℝ)} (hu : Live K u) (hf : Live K f) :
    Live K (fun t y => u t y • f t y) :=
  fun _ ht _ hx => (hu ht hx).smul (hf ht hx)

lemma prodMk {u : Hy (J → E → G)} (hf : Live K f) (hu : Live K u) :
    Live K (fun t y => (f t y, u t y)) :=
  fun _ ht _ hx => (hf ht hx).prodMk (hu ht hx)

lemma comp {u : Hy (J → G → E)} (hf : Live K f) (hu : Live K u) :
    Live K (fun t y => f t (u t y)) :=
  fun _ ht _ hx => (hu ht hx).andThen (hf.arrives ht _)

lemma pre {u : Hy (G → E)} (hf : Live K f) (hu : Ev (ContDiff ℝ ∞ u)) :
    Live K (fun t y => f t (u y)) := hf.comp (fixed hu)

lemma post {u : Hy (F → G)} (hf : Live K f) (hu : Ev (ContDiff ℝ ∞ u)) :
    Live K (fun t y => u (f t y)) := (fixed hu).comp hf

lemma map (L : F →L[ℝ] G) (hf : Live K f) :
    Live K (fun t y => L (f t y)) := hf.post (.of_forall L.contDiff)

lemma deriv (hf : Live K f) : Live K (fun t => fderiv ℝ (f t)) :=
  fun _ ht _ hx => (hf ht hx).fderiv

lemma csmul [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {u : Hy (J → E → ℂ)}
    (hu : Live K u) (hf : Live K f) :
    Live K (fun t y => u t y • f t y) :=
  (hu.prodMk hf).post (u := fun p => p.1 • p.2)
    (.of_forall (by fun_prop))

lemma sum {ι : Type} {s : Finset ι} {w : Hy (ι → J → E → F)}
    (h : ∀ i ∈ s, Live K (w i)) : Live K (fun t y => ∑ i ∈ s, w i t y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact constant _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end Live

end

lemma cis_cd : ContDiff ℝ ∞ cis :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

section
variable {J : Type} [TopologicalSpace J] [FirstCountableTopology J] {K : Hy (Set J)}
  {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Hy (J → V n → E)} {s : Hy (Set (V n))}

lemma Live.ft (hf : Live K f) (hK : Ev (IsCompact K)) (hs : Ev (IsCompact s))
    (hsupp : Ev (∀ t ∈ K, Function.support (f t) ⊆ s)) :
    Live K (fun t => ft (f t)) := by
  apply streams_integral (g := fun t p => cis (-(p.1 ⬝ᵥ p.2)) • f t p.2) hK _ hs
  · refine hsupp.mono fun h t ht y a hy => h t ht (fun e => hy ?_)
    simp only [e, smul_zero]
  · apply Live.csmul _ (hf.pre (.of_forall contDiff_snd))
    apply Live.fixed
    exact .of_forall (cis_cd.comp (by unfold dotProduct; fun_prop))

lemma Live.ift (hf : Live K f) (hK : Ev (IsCompact K)) (hs : Ev (IsCompact s))
    (hsupp : Ev (∀ t ∈ K, Function.support (f t) ⊆ s)) :
    Live K (fun t y => ift (f t) y) := by
  simp only [ift_eq_ft]
  exact (Live.constant _).smul ((hf.ft hK hs hsupp).pre (.of_forall (by fun_prop)))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Radio
