module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Ball
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Holomorphic extensions in the analytic datum construction

Two tools in connection with Zd4:
* the cofactor expressions use only arithmetic and square root on their positive metric
  domain; we show preservation of any scalar predicate closed under these operations, to
  serve both for holomorphic extension and for effective evaluation;
* a three-lines argument transfers Gaussian bounds on real analytic expressions to a thin
  complex tube (given bounded holomorphic continuation). This lets the small-norm
  hypotheses of a correction theorem be entirely real.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

sb_fix_matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

open scoped RealArith

open Constraint Constraint.Change

/-! ## Arithmetic closure -/

local notation "M" => Mat 3 3
local notation "ι" => Fin 3

variable {X : Type} {P : (X → ℝ) → Prop}

/-- Scalar predicates used to express closure under the jet nonlinearities. -/
public structure ClosedOps (P : (X → ℝ) → Prop) : Prop where
  zero : P (fun _ => 0)
  one : P (fun _ => 1)
  add : ∀ {f g}, P f → P g → P (fun x => f x + g x)
  mul : ∀ {f g}, P f → P g → P (fun x => f x * g x)
  neg : ∀ {f}, P f → P (fun x => - f x)
  inv : ∀ {f}, P f → (∀ x, f x ≠ 0) → P (fun x => (f x)⁻¹)
  sqrt : ∀ {f}, P f → (∀ x, 0 < f x) → P (fun x => √(f x))

/-- Coordinatewise predicate. -/
public abbrev MatAll (P : (X → ℝ) → Prop) (A : X → Mat 3 3) :=
  ∀ i j, P (fun x => A x i j)

namespace ClosedOps

variable (c : ClosedOps P) {f g : X → ℝ}
include c

lemma two : P (fun _ => 2) := by simpa only [one_add_one_eq_two] using c.add c.one c.one

lemma half : P (fun _ => (2 : ℝ)⁻¹) := c.inv c.two (fun _ => two_ne_zero)

lemma div_two (hf : P f) : P (fun x => f x / 2) := by
  simp only [div_eq_mul_inv]; exact c.mul hf c.half

lemma sq (hf : P f) : P (fun x => f x ^ 2) := by
  simp only [pow_two]; exact c.mul hf hf

lemma sub (hf : P f) (hg : P g) : P (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]; exact c.add hf (c.neg hg)

lemma sum {f : X → ι → ℝ} (hf : ∀ i, P (fun x => f x i)) : P (fun x => ∑ i, f x i) := by
  simp only [Fin.sum_univ_three]
  exact c.add (c.add (hf _) (hf _)) (hf _)

variable {A B : X → M}

lemma subM (a : MatAll P A) (b : MatAll P B) : MatAll P (fun x => A x - B x) :=
  fun i j => c.sub (a i j) (b i j)

lemma addM (a : MatAll P A) (b : MatAll P B) : MatAll P (fun x => A x + B x) :=
  fun i j => c.add (a i j) (b i j)

lemma negM (a : MatAll P A) : MatAll P (fun x => -A x) :=
  fun i j => c.neg (a i j)

lemma smul (hf : P f) (a : MatAll P A) : MatAll P (fun x => f x • A x) :=
  fun i j => c.mul hf (a i j)

lemma mulM (a : MatAll P A) (b : MatAll P B) : MatAll P (fun x => A x * B x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact c.sum (fun k => c.mul (a i k) (b k j))

lemma trace (a : MatAll P A) : P (fun x => (A x).trace) := by
  change P (fun x => ∑ i, A x i i)
  exact c.sum (fun i => a i i)

lemma det (a : MatAll P A) : P (fun x => (A x).det) := by
  simp only [Matrix.det_fin_three]
  repeat' first | apply c.sub | apply c.add | apply c.mul | exact a _ _

lemma adj (a : MatAll P A) : MatAll P (fun x => (A x).adjugate) := by
  intro i j
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two,
    Matrix.submatrix_apply]
  apply c.mul
  · induction j.val + i.val with
    | zero => simpa only [pow_zero] using c.one
    | succ n ih =>
      simp only [pow_succ]; exact c.mul ih (c.neg c.one)
  · exact c.sub (c.mul (a _ _) (a _ _)) (c.mul (a _ _) (a _ _))

lemma invM (a : MatAll P A) (ha : ∀ x, (A x).det ≠ 0) :
    MatAll P (fun x => (A x)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact c.smul (c.inv (c.det a) ha) (c.adj a)

lemma metric (a : MatAll P A) (ha : ∀ x, 0 < (A x).det) :
    MatAll P (fun x => fromH (A x)) :=
  c.smul (c.sqrt (c.det a) ha) (c.invM a (fun x => (ha x).ne'))

lemma secondForm (a : MatAll P A) (b : MatAll P B) :
    MatAll P (fun x => fromK (A x) (B x)) :=
  c.subM (c.mulM (c.mulM a b) a) (c.smul (c.div_two (c.trace (c.mulM a b))) a)

public lemma decode_regular (F : X → M × M)
    (a : MatAll P (fun x => (F x).1)) (b : MatAll P (fun x => (F x).2))
    (ha : ∀ x, 0 < (F x).1.det) :
    MatAll P (fun x => (dec (F x)).1) ∧ MatAll P (fun x => (dec (F x)).2) :=
  ⟨c.metric a ha, c.secondForm (c.metric a ha) b⟩

lemma metric_derivative (a : MatAll P A) (b : MatAll P B) (ha : ∀ x, 0 < (A x).det) :
    MatAll P (fun x => fderiv ℝ fromH (A x) (B x)) := by
  have hn (x) := (ha x).ne'
  have e (x) :
      fderiv ℝ fromH (A x) (B x) =
        √(A x).det • (-((A x)⁻¹ * B x * (A x)⁻¹)) +
        ((2 * √(A x).det)⁻¹ * (B x * (A x).adjugate).trace) • (A x)⁻¹ := by
    have hd := differentiable_det (A x)
    unfold fromH
    rw [fderiv_fun_smul (hd.sqrt (hn x)) (differentiableAt_matrix_inv (hn x)),
      fderiv_sqrt hd (hn x), add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, fderiv_det_apply, fderiv_matrix_inv (hn x),
      one_div, smul_eq_mul]
  simp only [e]
  have ps := c.sqrt (c.det a) ha
  have pt := c.inv (c.mul c.two ps)
    (fun x => mul_ne_zero two_ne_zero (Real.sqrt_pos_of_pos (ha x)).ne')
  have ai := c.invM a hn
  exact c.addM (c.smul ps (c.negM (c.mulM (c.mulM ai b) ai)))
    (c.smul (c.mul pt (c.trace (c.mulM b (c.adj a)))) ai)

lemma gamma_regular (a : MatAll P A) (ha : ∀ x, (A x).det ≠ 0)
    {dA : X → ι → M} (da : ∀ i, MatAll P (fun x => dA x i)) (i j k : ι) :
    P (fun x => gamma (A x) (dA x) i j k) := by
  unfold gamma
  apply c.mul c.half
  apply c.sum
  intro l
  exact c.mul (c.invM a ha i l) (c.sub (c.add (da _ _ _) (da _ _ _)) (da _ _ _))

lemma extrinsic_regular (a : MatAll P A) (b : MatAll P B) (ha : ∀ x, (A x).det ≠ 0) :
    P (fun x => extrinsic 0 (A x) (B x)) := by
  have h := c.mulM (c.invM a ha) b
  exact c.mul (c.det a) (c.add (c.sub (c.trace (c.mulM h h)) (c.sq (c.trace h))) (c.mul c.two c.zero))

variable {Γ : X → ι → ι → ι → ℝ}

lemma scalar_regular (h : MatAll P A)
    {dA : X → ι → M} (d : ∀ i, MatAll P (fun x => dA x i))
    (g : ∀ i j k, P (fun x => Γ x i j k)) :
    P (fun x => lowScalar (A x) (dA x) (Γ x)) := by
  unfold lowScalar
  apply c.sum; intro a
  apply c.sum; intro b
  apply c.sum; intro i
  apply c.sub
  · exact c.sub (c.mul (d _ _ _) (g _ _ _)) (c.mul (d _ _ _) (g _ _ _))
  apply c.mul (h _ _)
  apply c.sum; intro j
  exact c.sub (c.mul (g _ _ _) (g _ _ _)) (c.mul (g _ _ _) (g _ _ _))

lemma mom_regular (b : MatAll P B)
    (g : ∀ i j k, P (fun x => Γ x i j k)) (i : ι) :
    P (fun x => lowMom (B x) (Γ x) i) := by
  unfold lowMom
  apply c.sum; intro j
  apply c.sum; intro a
  exact c.add (c.mul (g _ _ _) (b _ _)) (c.mul (g _ _ _) (b _ _))

public lemma lower_regular (F : X → Jet)
    (a : MatAll P (fun x => (F x).1.1)) (b : MatAll P (fun x => (F x).1.2))
    (d : ∀ i, MatAll P (fun x => (F x).2 i)) (ha : ∀ x, 0 < (F x).1.1.det) :
    P (fun x => (lower 0 (F x)).1) ∧ ∀ i, P (fun x => (lower 0 (F x)).2 i) := by
  let h x := (dec (F x).1).1
  obtain ⟨r, s⟩ := c.decode_regular _ a b ha
  have hn (x) : (h x).det ≠ 0 := by
    change (fromH _).det ≠ 0
    rw [det_fromH (ha x)]
    exact (Real.sqrt_pos_of_pos (ha x)).ne'
  let dh x i := fderiv ℝ fromH (F x).1.1 ((F x).2 i)
  have g := c.gamma_regular r hn (dA := dh) (fun i => c.metric_derivative a (d i) ha)
  exact ⟨c.add (c.scalar_regular a d g) (c.extrinsic_regular r s hn), c.mom_regular b g⟩

end ClosedOps

/-! ## Holomorphic interpretation -/

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {e : X → E}

def Germ (e : X → E) (f : X → F) : Prop :=
  ∃ F₁ : E → F, ∀ x, F₁ (e x) = f x ∧ AnalyticAt ℂ F₁ (e x)

lemma Germ.id : Germ e e := ⟨fun x => x, fun _ => ⟨rfl, analyticAt_id⟩⟩

lemma Germ.prod {f : X → F} {g : X → G} (hf : Germ e f) (hg : Germ e g) :
    Germ e (fun x => (f x, g x)) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨fun z => (a z, b z), fun x =>
    ⟨Prod.ext (ha x).1 (hb x).1, (ha x).2.prod (hb x).2⟩⟩

lemma Germ.pi {f : X → ι → F} (h : ∀ i, Germ e (fun x => f x i)) : Germ e f := by
  choose a ha using h
  exact ⟨fun z i => a i z, fun x =>
    ⟨funext (fun i => (ha i x).1), AnalyticAt.pi (fun i => (ha i x).2)⟩⟩

lemma Germ.clm {f : X → F} (hf : Germ e f) (L : F →L[ℂ] G) :
    Germ e (fun x => L (f x)) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨fun z => L (a z), fun x =>
    ⟨congrArg L (ha x).1, (L.analyticAt _).comp (ha x).2⟩⟩

lemma Germ.fst {f : X → F × G} (h : Germ e f) : Germ e (fun x => (f x).1) :=
  h.clm (.fst _ _ _)

lemma Germ.snd {f : X → F × G} (h : Germ e f) : Germ e (fun x => (f x).2) :=
  h.clm (.snd _ _ _)

lemma Germ.ap {f : X → ι → F} (h : Germ e f) (i : ι) : Germ e (fun x => f x i) :=
  h.clm (.proj i)

lemma germ_closed (e : X → E) : ClosedOps (fun f => Germ e (fun x => (f x : ℂ))) where
  zero := ⟨_, fun _ => ⟨rfl, analyticAt_const⟩⟩
  one := ⟨_, fun _ => ⟨rfl, analyticAt_const⟩⟩
  add := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨fun z => a z + b z, fun x =>
      ⟨by simp only [(ha x).1, (hb x).1, Complex.ofReal_add], (ha x).2.add (hb x).2⟩⟩
  mul := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨fun z => a z * b z, fun x =>
      ⟨by simp only [(ha x).1, (hb x).1, Complex.ofReal_mul], (ha x).2.mul (hb x).2⟩⟩
  neg := by
    rintro f ⟨a, ha⟩
    exact ⟨fun z => -a z, fun x => ⟨by simp only [(ha x).1, Complex.ofReal_neg], (ha x).2.neg⟩⟩
  inv := by
    rintro f ⟨a, ha⟩ h
    refine ⟨fun z => (a z)⁻¹, fun x =>
      ⟨by simp only [(ha x).1, Complex.ofReal_inv], (ha x).2.inv ?_⟩⟩
    rw [(ha x).1]; exact Complex.ofReal_ne_zero.mpr (h x)
  sqrt := by
    rintro f ⟨a, ha⟩ h
    refine ⟨fun z => a z ^ ((1/2 : ℝ) : ℂ), fun x =>
      ⟨?_, (ha x).2.cpow analyticAt_const ?_⟩⟩
    · simp only [(ha x).1, Real.sqrt_eq_rpow, Complex.ofReal_cpow (h x).le]
    · rw [(ha x).1]; exact .inl (h x)

lemma germ_mat (f : X → M) : Germ e (fun x => embMat.coe (f x)) ↔
    MatAll (fun g => Germ e (fun x => (g x : ℂ))) f := by
  change Germ e (fun x i j => (f x i j : ℂ)) ↔ _
  exact ⟨fun h i j => (h.ap i).ap j, fun h => .pi (fun i => .pi (h i))⟩

public lemma dec_ext :
    ∃ g : MatC × MatC → MatC × MatC, ∀ x : M × M, 0 < x.1.det →
      g (embPair.coe x) = embPair.coe (dec x) ∧ AnalyticAt ℂ g (embPair.coe x) := by
  let e (x : {x : M × M // 0 < x.1.det}) := embPair.coe x.val
  have he : Germ e e := .id
  obtain ⟨a, b⟩ := (germ_closed e).decode_regular Subtype.val
    ((germ_mat _).mp he.fst) ((germ_mat _).mp he.snd) (fun x => x.property)
  have h : Germ e (fun x => embPair.coe (dec x.val)) :=
    ((germ_mat _).mpr a).prod ((germ_mat _).mpr b)
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun x hx => hg ⟨x, hx⟩⟩

public lemma lower_ext :
    ∃ g : JetC → ℂ × Vc, ∀ x : Jet, 0 < x.1.1.det →
      g (embJet.coe x) = embSrc.coe (lower 0 x) ∧ AnalyticAt ℂ g (embJet.coe x) := by
  let e (x : {x : Jet // 0 < x.1.1.det}) := embJet.coe x.val
  have he : Germ e e := .id
  obtain ⟨a, b⟩ := (germ_closed e).lower_regular Subtype.val
    ((germ_mat _).mp he.fst.fst) ((germ_mat _).mp he.fst.snd)
    (fun i => (germ_mat _).mp (he.snd.ap i)) (fun x => x.property)
  have h : Germ e (fun x => ((lower 0 x.val).1 : ℂ)) := a
  have k : Germ e (fun x i => ((lower 0 x.val).2 i : ℂ)) := .pi b
  obtain ⟨g, hg⟩ := h.prod k
  exact ⟨g, fun x hx => hg ⟨x, hx⟩⟩

/-! ## Three-lines localization

Consider z = x + i t v with ‖v‖ < r, t small positive. Apply three-lines on
w ↦ exp(D w²) g(x+i w v) on the strip 0 ≤ Re w ≤ 1. For D large, Gaussian
decay on the left edge (real values of g) gives a Gaussian bound in x there
uniformly in Im w. Interpolate with boundedness on the right. Choosing t
sufficiently small preserves arbitrarily close to the real weighted bound
and decay exponent. -/

open Filter
open scoped Topology

variable {p q : ℝ}

lemma rSq_shift (hp : 0 ≤ p) (hpq : p < q) :
    ∃ D ≥ 0, ∀ x y, p * rSq x ≤ q * rSq (x - y) + D * rSq y := by
  have hq : 0 ≤ q := hp.trans hpq.le
  have h : 0 < q - p := sub_pos.mpr hpq
  let D := p*q / (q-p)
  have e : D * (q-p) = p*q := div_mul_cancel₀ _ h.ne'
  refine ⟨D, div_nonneg (mul_nonneg hp hq) h.le, fun x y => ?_⟩
  simp only [rSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply le_of_mul_le_mul_right _ h
  rw [Pi.sub_apply]
  rarith [e * (y i ^ 2), sq_nonneg ((q-p) * x i - q * y i)]

namespace ThreeLines

lemma shift (hp : 0 ≤ p) (hpq : p < q) (r : ℝ) :
    ∃ D ≥ 0, ∀ x v : V 3, ‖v‖ < r → ∀ y : ℝ,
      p * rSq x ≤ q * rSq (x - y • v) + D * y ^ 2 := by
  obtain ⟨D, hD, h⟩ := rSq_shift hp hpq
  refine ⟨D * (3 * r^2), by positivity, fun x v hv y => (h x (y • v)).trans ?_⟩
  apply add_le_add le_rfl
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD
  refine (rSq_le _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm (y ^ 2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv.le _) (by norm_num))
    (sq_nonneg _)

open Complex.HadamardThreeLines

-- The one-variable estimate with damping.

lemma damped {d A B t : ℝ} {f : ℂ → F}
    (hd : 0 ≤ d) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf : DifferentiableOn ℂ f (verticalClosedStrip 0 1))
    (hleft : ∀ w : ℂ, w.re = 0 → Real.exp (-(d * w.im ^ 2)) * ‖f w‖ ≤ A)
    (hbound : ∀ w ∈ verticalClosedStrip 0 1, ‖f w‖ ≤ B) :
    ‖f (t : ℂ)‖ ≤ A ^ (1-t) * (Real.exp d * B) ^ t := by
  let g (w : ℂ) := Complex.exp (d * (w*w)) • f w
  have hg : DifferentiableOn ℂ g (verticalClosedStrip 0 1) :=
    (differentiableOn_const _ |>.mul (differentiableOn_id.mul differentiableOn_id)).cexp.smul hf
  have e (w) : ‖g w‖ = Real.exp (d * (w.re * w.re - w.im * w.im)) * ‖f w‖ := by
    simp only [g, norm_smul, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have bound (w) (hw : w ∈ verticalClosedStrip 0 1) : ‖g w‖ ≤ Real.exp d * B := by
    rw [e]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hbound w hw) (norm_nonneg _) (Real.exp_pos _).le
    have h0 : 0 ≤ w.re := hw.1
    have h1 : w.re ≤ 1 := hw.2
    apply mul_le_of_le_one_right hd
    rarith [h1, h0 * h1, sq_nonneg w.im]
  have hlow : ‖f (t : ℂ)‖ ≤ ‖g (t : ℂ)‖ := by
    rw [e, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hd (mul_self_nonneg _)))
  apply hlow.trans
  refine norm_le_interp_of_mem_verticalClosedStrip₀₁' g (z := (t : ℂ)) ht ?_ ?_ ?_ ?_
  · refine (hg.mono ?_).diffContOnCl
    exact closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  · exact ⟨_, by rintro _ ⟨w, hw, rfl⟩; exact bound w hw⟩
  · intro w (hw : w.re = 0)
    rw [e, hw, mul_zero, zero_sub, mul_neg, ← pow_two]
    exact hleft w hw
  · intro w (hw : w.re = 1)
    exact bound w ⟨hw.ge.trans' zero_le_one, hw.le⟩

def L (x v : V 3) (w : ℂ) : Vc :=
  cpx x + (Complex.I * w) • cpx v

lemma imag_L (x v w) : imag (L x v w) = w.re • v := by
  ext i
  simp only [L, imag_apply, Pi.add_apply, Pi.smul_apply, cpx_apply, smul_eq_mul, Complex.add_im,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, zero_add,
    zero_mul, mul_zero, one_mul]

lemma L_left (x v w) (hw : w.re = 0) : L x v w = cpx (x - w.im • v) := by
  have e : Complex.I * w = -(w.im : ℂ) := by
    apply Complex.ext <;> simp [hw]
  ext i : 1
  simp only [L, e, Pi.add_apply, Pi.smul_apply, cpx_apply, Pi.sub_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_mul, neg_mul, ← sub_eq_add_neg]

variable {g : Vc → F} {r A B p' D t : ℝ}

lemma step
    (hg : DifferentiableOn ℂ g (tube r))
    (hreal : ∀ x, wt q x * ‖g (cpx x)‖ ≤ A)
    (hbound : ∀ z ∈ tube r, ‖g z‖ ≤ B)
    (hD : 0 ≤ D)
    (hshift : ∀ x v : V 3, ‖v‖ < r → ∀ y : ℝ,
      p' * rSq x ≤ q * rSq (x - y • v) + D * y ^ 2)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hp : p ≤ p' * (1 - t))
    (x v : V 3) (hv : ‖v‖ < r) :
    wt p x * ‖g (L x v t)‖ ≤ A ^ (1-t) * (Real.exp D * B) ^ t := by
  have maps : Set.MapsTo (L x v) (verticalClosedStrip 0 1) (tube r) := by
    intro w hw
    have h0 : 0 ≤ w.re := hw.1
    change ‖imag (L x v w)‖ < r
    rw [imag_L, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg v) hw.2).trans_lt hv
  have hL : Differentiable ℂ (L x v) := by
    unfold L; fun_prop
  have hl (w : ℂ) (hw : w.re = 0) :
      Real.exp (-(D * w.im ^ 2)) * ‖(g ∘ L x v) w‖ ≤ A / wt p' x := by
    rw [Function.comp_apply, L_left _ _ _ hw, le_div_iff₀' (wt_pos _ _), ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hreal _)
    rw [wt, wt, ← Real.exp_add, Real.exp_le_exp, ← sub_eq_add_neg, sub_le_iff_le_add]
    exact hshift x v hv w.im
  have h := damped hD ⟨ht, ht1⟩ (hg.comp hL.differentiableOn maps) hl
    (fun _ hw => hbound _ (maps hw))
  have ha : 0 ≤ A := (mul_nonneg (wt_nonneg _ _) (norm_nonneg _)).trans (hreal x)
  rw [Real.div_rpow ha (wt_nonneg _ _), div_mul_eq_mul_div,
    le_div_iff₀' (Real.rpow_pos_of_pos (wt_pos _ _) _)] at h
  have hw : wt p x ≤ wt p' x ^ (1 - t) := by
    rw [wt, wt, ← Real.exp_mul, mul_right_comm _ (rSq x)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp (rSq_nonneg _))
  exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans h

lemma choose_t {p p' A B C : ℝ} (hpp' : p < p') (ha : 0 < A) (hb : 0 < B) (hac : A < C) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p < p' * (1 - t) ∧ A ^ (1-t) * B ^ t < C := by
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := gt_mem_nhds zero_lt_one
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), p < p' * (1 - t) :=
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).eventually
      (lt_mem_nhds (by simpa))
  have hc : ContinuousAt (fun t : ℝ => A ^ (1-t) * B ^ t) 0 :=
    (continuousAt_const.rpow (continuousAt_const.sub continuousAt_id) (.inl ha.ne')).mul
      (continuousAt_const.rpow continuousAt_id (.inl hb.ne'))
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (h0.and
    ((ht.and (hp.and (hc.eventually (gt_mem_nhds (by simpa))))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists

end ThreeLines

open ThreeLines in
/-- Gaussian control on the real slice gives control in slightly weaker weight
with arbitrarily small loss on a sufficiently thin tube. -/
public lemma TBound.thin
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℝ F] {e : Emb E F} {f : V 3 → E} {a b : ℝ}
    (h : TBound e 0 f) (hf : ∀ x, wt q x * ‖f x‖ ≤ a)
    (hp : 0 ≤ p) (hpq : p < q) (hab : a < b) :
    ∃ r, TBall e p r f b := by
  obtain ⟨r, c, h⟩ := h
  obtain ⟨g, hg, hc⟩ := h.ext
  simp only [wt_zero, one_mul] at hc
  obtain ⟨p', hp', hpq'⟩ := exists_between hpq
  obtain ⟨D, hD, hshift⟩ := shift (hp.trans hp'.le) hpq' r
  obtain ⟨A, haA, hAb⟩ := exists_between hab
  have ha : 0 ≤ a := (mul_nonneg (wt_nonneg _ _) (norm_nonneg _)).trans (hf 0)
  have hc' : 0 < Real.exp D * (c+1) :=
    mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos h.nonneg zero_lt_one)
  obtain ⟨t, ht, ht1, htp, htA⟩ := choose_t hp' (ha.trans_lt haA) hc' hAb
  refine ⟨r*t, mul_pos h.pos ht, g,
    hg.shrink (mul_le_of_le_one_right h.pos.le ht1.le), fun z hz => ?_⟩
  let v := t⁻¹ • imag z
  have hv : ‖v‖ < r := by
    unfold v; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
      inv_mul_lt_iff₀ ht, mul_comm]
    exact hz
  have hl : L (real z) v t = z := by
    rw [ThreeLines.L, mul_smul, Complex.coe_smul, ← map_smul,
      show t • v = imag z from smul_inv_smul₀ ht.ne' _]
    exact cpx_real_add_imag _
  have hr x : wt q x * ‖g (cpx x)‖ ≤ A := by
    rw [hg.eq, Emb.norm_coe]; exact (hf x).trans haA.le
  have hb z hz' : ‖g z‖ ≤ c+1 := (hc z hz').trans (le_add_of_nonneg_right zero_le_one)
  have hh := step hg.diff hr hb hD hshift ht.le ht1.le htp.le (real z) v hv
  rw [hl] at hh
  exact hh.trans htA.le

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
