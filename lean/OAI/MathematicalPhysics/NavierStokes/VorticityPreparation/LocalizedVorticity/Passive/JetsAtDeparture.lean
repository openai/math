module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Trial.Propagation


open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped ContDiff
namespace VorticityPreparation.LocalizedVorticity.Passive

open scoped FastVector FastNormed
open Trop (Trigger)

/-- A trial with additional geometry as in `DeparturePatch`. -/
structure Run extends Trial where
  x : R3
  h : ℝ
  r : ℝ
  scale : 1 / K ≤ h
  radius : r ∈ Icc (h / q ^ 20) (L / 4)
  covariance_le : ‖covariance V F a b x‖ ≤ 100 * h ^ 2

namespace Run

variable (p : Run)
local notation "q" => p.q
local notation "L" => p.L
local notation "M" => p.M
local notation "I" => Icc p.a p.b
local notation "J" => Ioo p.a p.b

@[trop_rule] theorem h_facts : Trop.Trigger p.h (1 / p.K ≤ p.h) := p.scale
@[trop_rule] theorem r_facts : Trop.Trigger p.r (p.h / q ^ 20 ≤ p.r ∧ p.r ≤ L / 4) := p.radius

theorem hpos : 0 < p.h := by pay
theorem rpos : 0 < p.r := by pay

/-- Noise at the center. -/
def T (t) := noise p.V p.F t p.x

def d (t) (i : Fin 3) := p.T t (unitVec i)

/-- Budget function via covariance. -/
def z (t) := max 1 (‖p.T t‖ / (16 * p.h))

theorem z_one (t) : 1 ≤ p.z t := le_max_left _ _

@[trop_rule] theorem z_fact (t) : Trop.Trigger (p.z t) (1 ≤ p.z t) := p.z_one t

@[trop_rule] theorem T_le (t) : ‖p.T t‖ ≤ 16 * p.h * p.z t := by
  have hz : ‖p.T t‖ / (16 * p.h) ≤ p.z t := le_max_right _ _
  pay

@[trop_rule] theorem d_le (t i) : ‖p.d t i‖ ≤ ‖p.T t‖ := by
  simpa [d] using (p.T t).le_opNorm (unitVec i)

theorem budget : Budget p.a p.b p.z := by
  refine p.noise_budget (x := p.x) (d := 16 * p.h) (by pay)
    (p.covariance_le.trans (by pay)) ?_
  exact fun t ht => ⟨p.z_one t, max_le_max (p.transient_one ht) le_rfl⟩

/-! ## Operator format -/

abbrev Index := Option (Fin 3)
abbrev State (E : Type) := Index → E

namespace FastState
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
cached_group high (State E)
cached_action high ℝ (State E)
end FastState

open scoped FastState

section

abbrev Row (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  State E →L[ℝ] E

def box := closedBall p.x p.r

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant-coefficient directional derivative. -/
def der (v : R3) (f : R3 → E) (y) := fderiv ℝ f y v

/-- `G` on a slice: the directional derivatives and the budgeted value. -/
def jet1 (t : ℝ) (f : R3 → E) (y : R3) : State E
  | none => p.z t • f y
  | some i => der (p.d t i) f y

def coord (j : Index) : Row E := ContinuousLinearMap.proj j

/-- Coefficients for unperturbed frozen diffusion. -/
def nominal : Index → Row E
  | none => 0
  | some i => coord (some i)

def applyRow (t) (B : R3 → Row E) (f : R3 → E) (y) := B y (p.jet1 t f y)

/-- Right-hand side of the equation: `Gᵗ B G f` in our notation. -/
def out (t) (B : Index → R3 → Row E) (f : R3 → E) :=
  p.z t • p.applyRow t (B none) f +
    ∑ i, der (p.d t i) (p.applyRow t (B (some i)) f)

def err (k : ℕ) := q ^ (3.75 : ℝ) / (2 ^ k) ^ 4

abbrev Reg (f : R3 → E) := SpatiallyPeriodic ∞ L f

/-- A coefficient close to the constant `c`, spatially smooth. -/
structure Small (k : ℕ) (f : R3 → E) (c : E) (A : ℝ) : Prop where
  reg : p.Reg f
  bound : ∀ y ∈ p.box, JetBoundAt k 2 p.h (fun u => f u - c) y A

def Tame (k : ℕ) (B : Index → R3 → Row E) :=
  ∀ j, p.Small k (B j) (nominal j) (p.err k)

/-- A path solving a divergence-form equation perturbatively close to
the frozen diffusion, to order k in coefficients. -/
structure Model (k : ℕ) (f f' : ℝ → R3 → E) : Prop where
  strong : p.Strong f f'
  slices : ∀ t ∈ J, ∃ B, p.Tame k B ∧ f' t = p.out t B (f t)

variable {p}

section
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : R3 → E}

namespace Reg

theorem diff (hf : p.Reg f) : Differentiable ℝ f :=
  hf.smooth.differentiable (by simp)

theorem const (c : E) : p.Reg (fun _ => c) := SpatiallyPeriodic.const c

theorem map (hf : p.Reg f) (S : E →L[ℝ] G) :
    p.Reg (fun y => S (f y)) :=
  ⟨S.contDiff.comp hf.smooth, hf.per.comp S⟩

theorem apply {B : R3 → E →L[ℝ] G} (hB : p.Reg B) (hf : p.Reg f) :
    p.Reg (fun y => B y (f y)) :=
  ⟨hB.smooth.clm_apply hf.smooth, fun i y => by rw [hB.per, hf.per]⟩

theorem smul (hf : p.Reg f) (c : ℝ) : p.Reg (c • f) :=
  SpatiallyPeriodic.smul hf c

theorem add (hf : p.Reg f) (hg : p.Reg g) : p.Reg (f + g) := SpatiallyPeriodic.add hf hg
theorem sub (hf : p.Reg f) (hg : p.Reg g) : p.Reg (f - g) := SpatiallyPeriodic.sub hf hg

theorem sum {fs : Fin 3 → R3 → E} (h : ∀ i, p.Reg (fs i)) :
    p.Reg (∑ i, fs i) := by
  rw [Fin.sum_univ_three]
  exact ((h _).add (h _)).add (h _)

theorem jac (hf : p.Reg f) : p.Reg (fderiv ℝ f) :=
  ⟨hf.smooth.fderiv_right (by simp), hf.per.fderiv⟩

theorem deriv (hf : p.Reg f) (v) : p.Reg (der v f) :=
  hf.jac.apply (const v)

theorem jet1 (hf : p.Reg f) (t) : p.Reg (p.jet1 t f) := by
  have h (j) : p.Reg (fun y => p.jet1 t f y j) := by
    cases j
    · exact hf.smul _
    · exact hf.deriv _
  exact ⟨contDiff_pi.mpr fun j => (h j).smooth,
    fun i y => funext fun j => (h j).per i y⟩

theorem applyRow {B} (hB : p.Reg B) (hf : p.Reg f) (t) :
    p.Reg (p.applyRow t B f) :=
  hB.apply (hf.jet1 t)

end Reg
end

theorem Tame.flux {B : Index → R3 → Row E} (hB : p.Tame 0 B)
    {f : R3 → E} (hf : p.Reg f) {s}
    (hs : ∀ y ∈ s, perDist L p.x y ≤ p.r) (t floor) :
    Flux L (fun i _ => p.d t i) (q ^ (3.75 : ℝ)) (p.z t) floor s f
      (p.out t B f) := by
  refine ⟨fun i => p.applyRow t (B (some i)) f,
    fun i => ((hB _).reg.applyRow hf t).of_le (nat_le_infty 1), fun y hy => ?_⟩
  simp only [out, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, advect_eq_fderiv, der,
    add_sub_cancel_right]
  intro A _ hw hd
  have hj : ‖p.jet1 t f y‖ ≤ A := by
    refine (pi_norm_le_iff_of_nonneg (by pay)).mpr ?_
    rintro (_ | i)
    · rw [jet1]
      pay
    · exact hd i
  have hm (j) : ‖B j y - nominal j‖ ≤ q ^ (3.75 : ℝ) :=
    p.lift_periodic ((hB j).reg.per.comp (· - nominal j))
      (fun u hu => by simpa [err] using ((hB j).bound u hu).norm_le) (hs _ hy)

  constructor
  · intro i
    change ‖(B (some i) y - nominal (some i) : Row E) (p.jet1 t f y)‖ ≤ _
    pay [hj, hm (some i)]
  · have h : ‖B none y‖ ≤ q ^ (3.75 : ℝ) := by simpa [nominal] using hm none
    unfold applyRow
    pay

/-! ## Entropy estimate -/

variable (p)

private theorem weight {A : ℝ} (hA : 0 < A) :
    ∃ μ, p.Reg μ ∧ (∀ y, μ y ∈ Ioc 0 (2 * A)⁻¹) ∧
      (∀ y, dist y p.x ≤ p.r / 4 → μ y = (2 * A)⁻¹) ∧
      (∀ y, p.r / 2 ≤ perDist L p.x y → μ y = (2 * A)⁻¹ * p.tiny) ∧
      (∀ t i y, |advect (fun _ => p.d t i) μ y| ≤ q ^ 4 * p.z t * μ y) := by
  have hr := p.rpos
  obtain ⟨φ, hφ, hv, hj, hi, ho⟩ := p.screen_raw p.x hr (s := p.r / 4) (t := p.r / 2)
    (by pay) (by linarith) (by pay)
  refine ⟨fun y => (2 * A)⁻¹ * Real.exp ((q⁻¹ / 16) * (φ y - 1)), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨contDiff_const.mul (contDiff_const.mul (hφ.smooth.sub contDiff_const)).exp,
      hφ.per.comp (fun s => (2 * A)⁻¹ * Real.exp ((q⁻¹ / 16) * (s - 1)))⟩
  · intro y
    exact ⟨by pay, mul_le_of_le_one_right (by pay)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by pay)
        (sub_nonpos.mpr (hv y).2)))⟩
  · intro y hy
    dsimp only
    rw [hi y, sub_self, mul_zero, Real.exp_zero, mul_one]
    exact (perDist_le ..).trans ((dist_comm _ _).trans_le hy)
  · intro y hy
    dsimp only
    rw [ho y hy, zero_sub, mul_neg_one]
    rfl
  · intro t i y
    have hd := hφ.smooth.differentiable (by simp) y
    rw [advect_eq_fderiv, ((((hd.hasFDerivAt.sub_const _).const_mul _).exp).const_mul _).fderiv,
      smul_apply, smul_apply, smul_apply, ← Real.norm_eq_abs]
    pay [hA, (hj y).fderiv_le hr (by decide)]

variable {p}

theorem Model.reg {k f f'} (h : p.Model (E := E) k f f') {t} (ht : t ∈ I) :
    p.Reg (f t) := h.strong.reg.slice _ ht

open Filter Topology

/-- Raw growth bound at order zero via entropy with weight and cutoff. -/
theorem Model.base {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {f f'} (h : p.Model (E := G) 0 f f') {A} (hA : 0 < A)
    (init : ∀ y ∈ p.box, ‖f p.a y‖ ≤ A)
    (crude : ∀ t ∈ I, ∀ y ∈ p.box, JetBoundAt 1 2 p.h (f t) y (A * p.K)) :
    ‖f p.b p.x‖ ≤ 2 * A := by
  have ha := left_mem_Icc.mpr p.ab
  have hb := right_mem_Icc.mpr p.ab
  obtain ⟨μ, rμ, vμ, iμ, oμ, dμ⟩ := p.weight hA
  suffices hw : ‖μ p.x • f p.b p.x‖ < 1 by
    rw [iμ _ (by rw [dist_self]; pay)] at hw
    pay [hw, hA]
  have hr := p.rpos
  obtain ⟨χ, hχ, hv, hj, hi, ho⟩ := p.screen_raw p.x hr (s := p.r / 2)
    (by pay) (by linarith) p.radius.2
  have hs (y) (hy : χ y ≠ 0) : perDist L p.x y ≤ p.r :=
    le_of_not_ge (fun hc => hy (ho y hc))
  have hq : 1 / 2 ≤ 1 - q / 4 := by linarith only [p.q_lt]
  refine p.no_spike (Y := fun t i _ => p.d t i) (fun _ _ => SpatiallyPeriodic.const _)
    (fun _ _ => by funext; simp [coordDivergence]) p.budget (rμ.of_le (nat_le_infty 2))
    (fun y => (vμ y).1) (fun t _ => dμ t) h.strong.journey
    (hχ.of_le (nat_le_infty 1)) hv ?_ ?_ ?_ hb ?_ ?_
  · intro t ht
    obtain ⟨B, hB, e⟩ := h.slices t ht
    rw [e]
    exact hB.flux (h.reg (Ioo_subset_Icc_self ht)) hs _ _
  · intro t ht y
    have ht' := Ioo_subset_Icc_self ht
    simp only [Entropy.Transition, advect_eq_fderiv]
    by_cases he : χ y = 0 ∨ χ y = 1
    · left; simp [Trial.edge hv he]
    right
    push Not at he
    have hu : ‖f t y‖ ≤ A * p.K :=
      p.lift_periodic (h.reg ht').per
        (fun u hu => (crude t ht' u hu).norm_le) (hs _ he.1)
    rw [oμ y (le_of_not_ge (fun hc => he.2 (hi y hc)))]
    refine ⟨fun i => ?_, by pay [hq, hu, hA]⟩
    rw [← Real.norm_eq_abs]
    pay [(hj y).fderiv_le hr (by decide)]
  · intro y hy
    have hu := p.lift_periodic (h.reg ha).per init (hs y hy)
    pay [hA, hq, hu, (vμ y).1, (vμ y).2]
  · intro y hy
    rw [mem_closedBall] at hy
    have he : (fun u => μ u • f p.b u) =ᶠ[𝓝 y] ((2 * A)⁻¹ • f p.b) := by
      filter_upwards [closedBall_mem_nhds_of_mem (show dist y p.x < p.r / 4 by pay [hy])]
        with u hu
      rw [iμ u hu]
      rfl
    rw [he.fderiv_eq, fderiv_const_smul_field, Pi.smul_apply]
    pay [hA, (crude _ hb y (show dist y p.x ≤ p.r by pay [hy])).fderiv_le p.hpos (by decide)]
  · intro y hy
    rw [mem_closedBall, dist_comm] at hy
    exact hi y ((perDist_le ..).trans (by pay [hy]))

end

/-! ## Calculus

The class `Small` measures coefficients by jets of their deviation from a
baseline constant. Also, rules for directional derivatives. -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

section
variable {p} (v : R3) {f g : R3 → E}

theorem der_map (hf : p.Reg f) (S : E →L[ℝ] G) :
    der v (fun y => S (f y)) = fun y => S (der v f y) := by
  funext y
  change fderiv ℝ (S ∘ f) y v = _
  rw [(S.hasFDerivAt.comp y (hf.diff y).hasFDerivAt).fderiv]
  rfl

theorem der_add (hf : p.Reg f) (hg : p.Reg g) :
    der v (f + g) = der v f + der v g := by
  funext y
  rw [der, fderiv_add (hf.diff y) (hg.diff y)]
  rfl

theorem der_smul (a : ℝ) (f : R3 → E) :
    der v (a • f) = a • der v f := by
  funext y
  rw [der, fderiv_const_smul_field]
  rfl

theorem der_sum {fs : Fin 3 → R3 → E} (h : ∀ i, p.Reg (fs i)) :
    der v (∑ i, fs i) = ∑ i, der v (fs i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three,
    der_add _ ((h _).add (h _)) (h _), der_add _ (h _) (h _)]

theorem der_apply {B : R3 → E →L[ℝ] G} (hB : p.Reg B) (hf : p.Reg f) :
    der v (fun y => B y (f y)) =
      fun y => B y (der v f y) + der v B y (f y) := by
  funext y
  rw [der, ((hB.diff y).hasFDerivAt.clm_apply (hf.diff y).hasFDerivAt).fderiv]
  rfl

theorem der_comm (w) (hf : p.Reg f) :
    der v (der w f) = der w (der v f) := by
  have e (v w) : der v (der w f) = fun y => fderiv ℝ (fderiv ℝ f) y v w :=
    der_map v hf.jac (ContinuousLinearMap.apply ℝ E w)
  rw [e, e]
  funext y
  exact hf.smooth.contDiffAt.isSymmSndFDerivAt (by simp) v w

theorem der_jet1 (hf : p.Reg f) (t) :
    der v (p.jet1 t f) = p.jet1 t (der v f) := by
  funext y j
  change coord j (der v (p.jet1 t f) y) = _
  rw [← congrFun (der_map _ (hf.jet1 t) (coord j)) y]
  cases j with
  | none => exact congrFun (der_smul v (p.z t) f) y
  | some i => exact congrFun (der_comm v (p.d t i) hf) y

end

variable {p} {k : ℕ}

variable {f g : R3 → E} {c d : E} {A B : ℝ}

namespace Small

theorem nonneg (hf : p.Small k f c A) : 0 ≤ A :=
  (hf.bound _ (mem_closedBall_self p.rpos.le)).nonneg

theorem weaken (hf : p.Small k f c A) (h : A ≤ B) : p.Small k f c B :=
  ⟨hf.reg, fun y hy => (hf.bound y hy).weaken h⟩

theorem adjust (hf : p.Small k f c A) (e : c = d) (h : A ≤ B) : p.Small k f d B :=
  e ▸ hf.weaken h

theorem pred (hf : p.Small (k + 1) f c A) : p.Small k f c A :=
  ⟨hf.reg, fun y hy => (hf.bound y hy).mono (Nat.le_succ _) le_rfl le_rfl⟩

theorem const {u : E} (h : ‖u - c‖ ≤ A) : p.Small k (fun _ => u) c A :=
  ⟨Reg.const u, fun _ _ => (JetBoundAt.const _).weaken h⟩

theorem map (hf : p.Small k f c A) (S : E →L[ℝ] G) :
    p.Small k (fun y => S (f y)) (S c) (‖S‖ * A) := by
  refine ⟨hf.reg.map _, fun y hy => ?_⟩
  simpa only [map_sub] using (hf.bound y hy).map S

theorem add (hf : p.Small k f c A) (hg : p.Small k g d B) :
    p.Small k (f + g) (c + d) (A + B) := by
  refine ⟨hf.reg.add hg.reg, fun y hy => ?_⟩
  simp only [Pi.add_apply, add_sub_add_comm]
  exact (hf.bound y hy).add (hg.bound y hy)

theorem sub (hf : p.Small k f c A) (hg : p.Small k g d B) :
    p.Small k (f - g) (c - d) (A + B) := by
  refine ⟨hf.reg.sub hg.reg, fun y hy => ?_⟩
  simp only [Pi.sub_apply, sub_sub_sub_comm _ _ c d]
  exact (hf.bound y hy).sub (hg.bound y hy)

theorem sum {fs : Fin 3 → R3 → E} {cs : Fin 3 → E} (h : ∀ i, p.Small k (fs i) (cs i) A) :
    p.Small k (∑ i, fs i) (∑ i, cs i) (4 * A) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  exact (((h _).add (h _)).add (h _)).weaken (by linarith only [(h 0).nonneg])

theorem bil {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hf : p.Small k f c A) {v : R3 → G} {e} (hv : p.Small k v e B)
    (S : E →L[ℝ] G →L[ℝ] H) :
    p.Small k (fun y => S (f y) (v y)) (S c e)
      (‖S‖ * (A * (B + ‖e‖)) + ‖S‖ * (‖c‖ * B)) := by
  refine ⟨(hf.reg.map S).apply hv.reg, fun y hy => ?_⟩
  have h : JetBoundAt k 2 p.h v y (B + ‖e‖) := by
    simpa using (hv.bound y hy).add (JetBoundAt.const e)
  have eqn :
      (fun u => S (f u) (v u) - S c e) =
      fun u => S (f u - c) (v u) + S c (v u - e) := by funext; simp
  rw [eqn]
  exact ((hf.bound y hy).bilin S h).add ((JetBoundAt.const c).bilin S (hv.bound y hy))

theorem jet_jac {y} (h : JetBoundAt (k + 1) 2 p.h f y A) :
    JetBoundAt k 2 p.h (fderiv ℝ f) y ((2 ^ k) ^ 2 / p.h * A) := by
  have hk : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  exact (h.fderiv p.hpos).weaken (by norm_num; pay [h.nonneg, hk])

theorem jet_der {y} (h : JetBoundAt (k + 1) 2 p.h f y A) (v : R3) :
    JetBoundAt k 2 p.h (der v f) y ((2 ^ k) ^ 2 / p.h * A * ‖v‖) :=
  (jet_jac h).clm_apply (JetBoundAt.const v)

theorem jac (hf : p.Small (k + 1) f c A) :
    p.Small k (fderiv ℝ f) 0 ((2 ^ k) ^ 2 / p.h * A) := by
  refine ⟨hf.reg.jac, fun y hy => ?_⟩
  have he : fderiv ℝ (fun u => f u - c) = fderiv ℝ f :=
    funext fun _ => fderiv_sub_const c
  simpa only [he, sub_zero] using jet_jac (hf.bound y hy)

theorem deriv (hf : p.Small (k + 1) f c A) (v) :
    p.Small k (der v f) 0 ((2 ^ k) ^ 2 / p.h * A * ‖v‖) := by
  refine ⟨hf.reg.deriv v, fun y hy => ?_⟩
  simpa only [sub_zero, der] using (hf.jac.bound y hy).clm_apply (JetBoundAt.const v)

end Small

variable (p)

@[trop_rule] theorem norm_coord (j : Index) : ‖coord (E := E) j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  exact norm_le_pi_norm u j

/-- We can afford order k. -/
abbrev Fits (k : ℕ) := 0 < (2 : ℝ) ^ k ∧ 2 ^ k ≤ q ^ (-(0.01 : ℝ))

theorem fits_pred (hk : p.Fits (k + 1)) : p.Fits k := by
  have hu := hk.2
  rw [pow_succ] at hu
  exact ⟨by positivity, by pay⟩

theorem err_lower (hk : p.Fits k) : q ^ (3.8 : ℝ) ≤ p.err k := by
  unfold err
  pay

theorem err_succ : p.err (k + 1) = p.err k / 16 := by
  unfold err
  rw [pow_succ (2 : ℝ) k, mul_pow]
  ring

end

/-! ## Differentiating and stacking

For the departure estimate. Given a direction of differentiation, possibly
time-dependent, we can stack the derivative along with the original field
and remain in the model class (of one lower order). The time derivative of
the direction must be controlled by the noise.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped FastPair

/-! ## The two-field stack -/

def proj : Bool → Pair E →L[ℝ] E
  | false => WithLp.fstL 2 ℝ E E
  | true => WithLp.sndL 2 ℝ E E

def inj (b : Bool) : E →L[ℝ] Pair E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap.comp
    (if b then .inr ℝ E E else .inl ℝ E E)

@[trop_rule] theorem norm_proj (b : Bool) : ‖proj (E := E) b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  cases b
  · exact WithLp.norm_fst_le E u
  · exact WithLp.norm_snd_le E u

@[trop_rule] theorem norm_inj (b : Bool) : ‖inj (E := E) b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  have h := WithLp.prod_norm_sq_eq_of_L2 (inj b u)
  cases b
  · change _ = ‖u‖ ^ 2 + ‖(0 : E)‖ ^ 2 at h
    simp at h
    pay
  · change _ = ‖(0 : E)‖ ^ 2 + ‖u‖ ^ 2 at h
    simp at h
    pay

def both (u v : E) := inj false u + inj true v

theorem first (u v : E) : proj false (both u v) = u :=
  (proj false).map_add _ _ |>.trans (add_zero u)

theorem second (u v : E) : proj true (both u v) = v :=
  (proj true).map_add _ _ |>.trans (zero_add v)

theorem assemble (u : Pair E) : both (proj false u) (proj true u) = u := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E E).injective
  apply Prod.ext
  · exact first _ _
  · exact second _ _

def duo (f g : R3 → E) (y) := both (f y) (g y)

variable {p} {f g : R3 → E}

theorem der_duo (hf : p.Reg f) (hg : p.Reg g) (v) :
    der v (duo f g) = duo (der v f) (der v g) := by
  refine (der_add v (hf.map (inj false)) (hg.map (inj true))).trans ?_
  rw [der_map _ hf, der_map _ hg]
  rfl

theorem smul_duo (a : ℝ) (f g : R3 → E) :
    a • duo f g = duo (a • f) (a • g) := by
  funext y
  simp [duo, both, smul_add]

theorem add_duo (f g f' g' : R3 → E) :
    duo f g + duo f' g' = duo (f + f') (g + g') := by
  funext y
  simp only [duo, both, Pi.add_apply, map_add]
  exact add_add_add_comm ..

theorem sum_duo (fs gs : Fin 3 → R3 → E) :
    (∑ i, duo (fs i) (gs i)) = duo (∑ i, fs i) (∑ i, gs i) := by
  simp only [Fin.sum_univ_three, add_duo]

def part (b : Bool) : State (Pair E) →L[ℝ] State E :=
  ContinuousLinearMap.pi fun j => (proj b).comp (coord j)

@[trop_rule] theorem norm_part (b) : ‖part (E := E) b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    (pi_norm_le_iff_of_nonneg (by pay)).mpr fun j => ?_
  change ‖proj b (coord j u)‖ ≤ _
  pay

theorem part_duo (hf : p.Reg f) (hg : p.Reg g) (t y) :
    part false (p.jet1 t (duo f g) y) = p.jet1 t f y ∧
    part true (p.jet1 t (duo f g) y) = p.jet1 t g y := by
  have h (j) : p.jet1 t (duo f g) y j = both (p.jet1 t f y j) (p.jet1 t g y j) := by
    cases j
    · exact congrFun (smul_duo (p.z t) f g) y
    · exact congrFun (der_duo hf hg _) y
  constructor <;> funext j
  · exact (congrArg (proj false) (h j)).trans (first ..)
  · exact (congrArg (proj true) (h j)).trans (second ..)

/-- A single populated block. -/
def block (i j : Bool) : Row E →L[ℝ] Row (Pair E) :=
  (ContinuousLinearMap.compL ℝ _ _ _ (inj i)).comp
    ((ContinuousLinearMap.compL ℝ _ _ _).flip (part j))

@[trop_rule] theorem norm_block (i j) : ‖block (E := E) i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B =>
    ContinuousLinearMap.opNorm_le_bound _ (by pay) fun u => ?_
  change ‖inj i (B (part j u))‖ ≤ _
  pay

/-- The nominal row for pairs, by two diagonal blocks. -/
theorem nominal_pair (j : Index) :
    block (E := E) false false (nominal (E := E) j) +
      block (E := E) true true (nominal j) = nominal (E := Pair E) j := by
  cases j with
  | none => simp [nominal]
  | some i =>
    apply ContinuousLinearMap.ext
    intro u
    let a := u (some i)
    exact assemble a

/-! ## Lifting the rows -/

/-- Cost from changing direction, for the time commutator. -/
def kick (v : R3) : Index → Row E
  | none => ∑ i, v i • coord (some i)
  | some _ => 0

theorem norm_kick (v : R3) (j) : ‖kick (E := E) v j‖ ≤ 4 * ‖v‖ := by
  cases j
  · exact three_sum (f := fun i => v i • coord (E := E) (some i)) fun i => by
      have h : ‖v i‖ ≤ ‖v‖ := by simpa using norm_dot_le (unitVec i) v
      pay
  · rw [kick, norm_zero]
    pay

theorem kick_eq (p : Run) (t) (f : R3 → E) (v : R3) (y) :
    kick v none (p.jet1 t f y) = der (p.T t v) f y := by
  conv_rhs => rw [← sum_unitVec v]
  simp only [kick, der, sum_apply, map_sum, map_smul]
  rfl

/-- Given direction X for spatial differentiation and a vector v
(so the direction's velocity is `z • T v`), the new array of rows. -/
def lifted (X v : R3) (B : Index → R3 → Row E) (j : Index) (y : R3) :
    Row (Pair E) :=
  block (E := E) false false (B j y) + block (E := E) true true (B j y) +
    block (E := E) true false (der X (B j) y + kick v j)

variable {k : ℕ} {B : Index → R3 → Row E}

theorem Tame.lifted (hB : p.Tame (k + 1) B) (hk : p.Fits k)
    {X v : R3} (hX : ‖X‖ ≤ q ^ 6 * p.h) (hv : ‖v‖ ≤ q ^ 6) :
    p.Tame k (Run.lifted X v B) := by
  intro j
  have h := hB j
  have hkick : p.Small k (fun _ => kick (E := E) v j) 0 (4 * ‖v‖) :=
    .const (by rw [sub_zero]; exact norm_kick v j)
  refine (((h.pred.map (block false false)).add (h.pred.map (block true true))).add
    (((h.deriv X).add hkick).map (block true false))).adjust ?_ ?_
  · rw [add_zero, map_zero, add_zero, nominal_pair]
  · rw [p.err_succ]
    pay [p.err_lower hk, hk, hX, hv]

theorem block_eq (X v : R3) (j) (y) (w) :
    lifted X v B j y w =
      both (B j y (part false w))
        (B j y (part true w) + der X (B j) y (part false w) + kick v j (part false w)) := by
  rw [both, add_assoc _ (der X (B j) y (part false w)), map_add, ← add_assoc]
  rfl

theorem out_lifted (hB : p.Tame k B) (hf : p.Reg f) (X v : R3) (t) :
    p.out t (lifted X v B) (duo f (der X f)) =
      duo (p.out t B f) (der X (p.out t B f) + der (p.z t • p.T t v) f) := by
  let F := fun j => p.applyRow t (B j) f
  have hF (j) : p.Reg (F j) := (hB j).reg.applyRow hf t
  have he (j) (y) :
      p.applyRow t (lifted X v B j) (duo f (der X f)) y =
        both (F j y) (der X (F j) y + kick v j (p.jet1 t f y)) := by
    have hu := part_duo hf (hf.deriv X) t y
    unfold F applyRow
    rw [block_eq, hu.1, hu.2, der_apply X (hB j).reg (hf.jet1 t), der_jet1 X hf]
  have h₀ :
      p.applyRow t (lifted X v B none) (duo f (der X f)) =
        duo (F none) (der X (F none) + der (p.T t v) f) := by
    funext y
    rw [he, kick_eq]
    rfl
  let G := fun i => der (p.d t i) (F (some i))
  have hG (i) : p.Reg (G i) := (hF _).deriv _
  have h₁ (i) :
      der (p.d t i) (p.applyRow t (lifted X v B (some i)) (duo f (der X f))) =
        duo (G i) (der X (G i)) := by
    have hs :
        p.applyRow t (lifted X v B (some i)) (duo f (der X f)) =
        duo (F (some i)) (der X (F (some i))) := by
      funext y
      rw [he, kick]
      simp [duo]
    rw [hs, der_duo (hF _) ((hF _).deriv _), der_comm _ X (hF _)]
  rw [out, h₀, smul_duo]
  simp only [h₁]
  rw [sum_duo, add_duo, smul_add]
  have eqn : p.out t B f = p.z t • F none + ∑ i, G i := rfl
  have hz : der (p.z t • p.T t v) f = p.z t • der (p.T t v) f :=
    funext fun _ => map_smul ..
  rw [eqn, hz, der_add _ ((hF _).smul _) (Reg.sum hG), der_sum _ hG, der_smul,
    add_right_comm _ (p.z t • der (p.T t v) f)]

/-! ## The differentiated model -/

variable (p)

structure Direction (X X' : ℝ → R3) : Prop where
  deriv : ∀ t, HasDerivAt X (X' t) t
  cont' : Continuous X'
  size : ∀ t ∈ I, ‖X t‖ ≤ q ^ 6 * p.h
  speed : ∀ t ∈ J, ∃ v, ‖v‖ ≤ q ^ 6 ∧ X' t = p.z t • p.T t v

variable {p} {X X' : ℝ → R3} {w w' : ℝ → R3 → E}

private theorem strong_der [CompleteSpace E] (hw : p.Strong w w')
    (hX : p.Direction X X') :
    p.Strong (fun t => der (X t) (w t))
      (fun t => der (X t) (w' t) + der (X' t) (w t)) := by
  have hL := p.setup.L_pos
  have hj : p.Strong (fun t => fderiv ℝ (w t)) (fun t => fderiv ℝ (w' t)) :=
    ⟨hw.reg.lin hL (.fderiv ℝ) (by simp), hw.vel.lin hL (.fderiv ℝ) (by simp),
      HasDtR.lin hw.dt hL (.fderiv ℝ) (hw.reg.of_le (nat_le_infty 1)) (hw.vel.of_le (nat_le_infty 1))⟩
  have hc : Continuous X := continuous_iff_continuousAt.mpr fun t => (hX.deriv t).continuousAt
  have hr {v : ℝ → R3} (hv : Continuous v) : CxPer ∞ L (fun t (_ : R3) => v t) I :=
    ⟨cxOn_param (hv.comp continuous_fst).continuousOn, fun _ _ _ _ => rfl⟩
  let S := ContinuousLinearMap.id ℝ (R3 →L[ℝ] E)
  have h₀ : CxPer ∞ L (fun t => der (X t) (w t)) I :=
    hj.reg.bil0 (hr hc) hL (.bilin S)
  refine ⟨h₀, ?_, fun y => ⟨h₀.continuousOn_apply y, fun t ht => ?_⟩⟩
  · exact (hj.vel.bil0 ((hr hc).cxRPer hL isCompact_Icc) hL (.bilin S)).add
      ((hj.reg.bil0 (hr hX.cont') hL (.bilin S)).cxRPer hL isCompact_Icc) hL
  · exact ((hj.dt y).deriv t ht).clm_apply (hX.deriv t).hasDerivWithinAt

private theorem strong_duo {u u' : ℝ → R3 → E}
    (hw : p.Strong w w') (hu : p.Strong u u') :
    p.Strong (fun t => duo (w t) (u t)) (fun t => duo (w' t) (u' t)) := by
  have hL := p.setup.L_pos
  exact ⟨(hw.reg.lin0 hL (.map (inj false))).add (hu.reg.lin0 hL (.map (inj true))),
    (hw.vel.lin0 hL (.map (inj false))).add (hu.vel.lin0 hL (.map (inj true))) hL,
    (hw.dt.map (inj false)).add (hu.dt.map (inj true))⟩

/-- Stack the field and its directional derivative: one order lower. -/
theorem Model.tower [CompleteSpace E]
    (h : p.Model (k + 1) w w') (hk : p.Fits k) (hX : p.Direction X X') :
    p.Model k (fun t => duo (w t) (der (X t) (w t)))
      (fun t => duo (w' t) (der (X t) (w' t) + der (X' t) (w t))) := by
  refine ⟨strong_duo h.strong (strong_der h.strong hX), fun t ht => ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨B, hB, e⟩ := h.slices t ht
  obtain ⟨v, hv, he⟩ := hX.speed t ht
  refine ⟨_, hB.lifted hk (hX.size t ht') hv, ?_⟩
  rw [out_lifted hB (h.reg ht'), he, e]

end Run
end VorticityPreparation.LocalizedVorticity.Passive

end

end OAI.MathematicalPhysics.NavierStokes
