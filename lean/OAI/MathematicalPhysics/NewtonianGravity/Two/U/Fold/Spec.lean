module

public import OAI.MathematicalPhysics.NewtonianGravity.TransmitBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Soft
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.NumberTheory.Real.Irrational
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold

open Filter Set Transmit
open scoped ContDiff Topology RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-! ## Rotation -/

def ex : Q := !₂[1, 0]
def ey : Q := !₂[0, 1]

lemma eq_two {x y : Q} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y :=
  PiLp.ext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)

lemma dot_two (x y : Q) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct,
    Fin.sum_univ_two]

def J : Op Q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[-x 1, x 0]
      map_add' := fun _ _ => eq_two (neg_add _ _) rfl
      map_smul' := fun _ _ => eq_two (mul_neg _ _).symm rfl }

/-- Complex scalar multiplication on the real plane `Q`. -/
def combo (a b : ℝ) : Op Q := a • 1 + b • J

def rot (t : ℝ) : Op Q := combo (Real.cos t) (Real.sin t)

lemma J_fst (x : Q) : J x 0 = -x 1 := rfl
lemma J_snd (x : Q) : J x 1 = x 0 := rfl

lemma combo_fst (a b : ℝ) (x : Q) : combo a b x 0 = a * x 0 + b * (-x 1) := rfl
lemma combo_snd (a b : ℝ) (x : Q) : combo a b x 1 = a * x 1 + b * x 0 := rfl

lemma combo_mul (a b c d : ℝ) :
    combo a b * combo c d = combo (a*c-b*d) (b*c+a*d) :=
  ContinuousLinearMap.ext fun x => by
    change combo a b (combo c d x) = _
    apply eq_two <;> simp only [combo_fst, combo_snd] <;> est

lemma combo_one : combo 1 0 = 1 :=
  ContinuousLinearMap.ext fun x => by
    change combo 1 0 x = x
    apply eq_two <;> simp [combo_fst, combo_snd]

lemma rot_zero : rot 0 = 1 := by
  rw [rot, Real.cos_zero, Real.sin_zero, combo_one]

lemma rot_add (s t : ℝ) : rot (s + t) = rot s * rot t := by
  rw [rot, Real.cos_add, Real.sin_add]
  exact (combo_mul ..).symm

lemma adj_rot (t : ℝ) : adj (rot t) = rot (-t) :=
  adj_eq.mpr fun x y => by
    simp only [dot_two, rot, combo_fst, combo_snd, Real.cos_neg, Real.sin_neg]
    est

lemma rot_pow (t : ℝ) (n : ℕ) : rot t ^ n = rot (n * t) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, rot_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, rot_add]

lemma rot_apply (t : ℝ) (x : Q) :
    rot t x = Real.cos t • x + Real.sin t • J x := rfl

lemma rot_add_apply (s t : ℝ) (x : Q) :
    rot (s + t) x = rot s (rot t x) := by
  rw [rot_add]
  rfl

lemma norm_rot_apply (t : ℝ) (x : Q) : ‖rot t x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← adj_inner_left,
    adj_rot, ← rot_add_apply, neg_add_cancel, rot_zero]
  rfl

private lemma polar (x : Q) : ∃ t, rot t (‖x‖ • ex) = x := by
  let z : ℂ := ⟨x 0, x 1⟩
  have h : ‖x‖ = ‖z‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, dot_two, ← Complex.normSq_eq_norm_sq]
    exact (Complex.normSq_mk ..).symm
  refine ⟨z.arg, ?_⟩
  rw [map_smul, rot_apply, h]
  apply eq_two
  · change ‖z‖ * (Real.cos z.arg * 1 + Real.sin z.arg * -0) = z.re
    rw [neg_zero, mul_zero, add_zero, mul_one, Complex.norm_mul_cos_arg]
  · change ‖z‖ * (Real.cos z.arg * 0 + Real.sin z.arg * 1) = z.im
    rw [mul_zero, zero_add, mul_one, Complex.norm_mul_sin_arg]

lemma rot_span {x y : Q} (h : ‖x‖ = ‖y‖) : ∃ t, rot t x = y := by
  obtain ⟨s, hs⟩ := polar x
  obtain ⟨t, ht⟩ := polar y
  refine ⟨t - s, ?_⟩
  rw [← hs]
  rw [← rot_add_apply, sub_add_cancel, h, ht]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E)

private lemma smooth_combo {k : ℕ∞ω} :
    ContDiff ℝ k (fun t => Real.cos t • a + Real.sin t • b) :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

private lemma deriv_combo (t : ℝ) :
    HasDerivAt (fun t => Real.cos t • a + Real.sin t • b)
      (-Real.sin t • a + Real.cos t • b) t :=
  ((Real.hasDerivAt_cos t).smul_const a).add ((Real.hasDerivAt_sin t).smul_const b)

end

lemma contDiff_rot {k : ℕ∞ω} : ContDiff ℝ k rot :=
  smooth_combo 1 J

lemma hasDerivAt_rot (t : ℝ) : HasDerivAt rot (J * rot t) t := by
  have eq : J * rot t = combo (-Real.sin t) (Real.cos t) :=
    ContinuousLinearMap.ext fun x => by
      change J (rot t x) = _
      apply eq_two <;> simp only [J_fst, J_snd, rot, combo_fst, combo_snd] <;> est
  rw [eq]
  exact deriv_combo 1 J t

/-! ## Data for the saddle and the two marked stations

`Plane` has coordinates (fold splitting, rotation angle); `S.p0` is the
reference parameter. -/

abbrev Plane := ℝ × ℝ

structure Slide where
  m : Plane → ℝ
  b : Plane → ℝ
  S : Saddle Plane Q
  rho : Plane → ℝ
  rev : Plane → M Q
  /-- At the fold station. -/
  A : Station Plane Q
  /-- Unstable branch reaching the cone. -/
  C : Station Plane Q
  /-- Arc prescription in the second station's position coordinates. -/
  curve : ℝ → Q

namespace Slide

variable (D : Slide)

/-- Reversed branch at the fold station. -/
def B : Station Plane Q :=
  ⟨D.A.g, fun p x => -D.A.v p x⟩

def gap (p : Plane) (x : Q) : Q :=
  (2 : ℝ) • D.A.v p x

def arc (p : Plane) (t : ℝ) : PC 2 :=
  (pcIso 2).symm (D.C.point p (D.curve t))

def mirror : Mirror Plane Q :=
  ⟨fun p => D.rev p, id, Neg.neg⟩

/-- Jet witnessing quadratic contact and regular unfolding, in
a particular normalization. The first position axis is the kernel.
The linearized gap in position variables is diag(0,−1), and the gap
in the kernel component has leading coefficient 1 along that kernel.
The first control unfolds it to first order; the second varies the
angle without unfolding it to first order. -/
structure FoldJet : Prop where
  value : D.gap D.S.p0 0 = 0
  linear (x : Q) : fderiv ℝ (D.gap D.S.p0) 0 x = -(x 1) • ey
  quadratic : (fderiv ℝ (fderiv ℝ (D.gap D.S.p0)) 0 ex ex) 0 = 2
  transverse (v : Plane) : (fderiv ℝ (fun p => D.gap p 0) D.S.p0 v) 0 = 0 ↔ v.1 = 0

lemma FoldJet.splitting {D : Slide} (h : D.FoldJet) :
    (fderiv ℝ (fun p => D.gap p 0) D.S.p0 (1, 0)) 0 ≠ 0 :=
  mt (h.transverse _).mp one_ne_zero

/-- Station and controls at an unfolding contact, together with
a second station giving the arc. -/
structure Contact : Prop where
  zero : D.S.p0.1 = 0
  regular : (fderiv ℝ (fun p => (D.m p, D.b p)) D.S.p0).IsInvertible

  valid : Valid D.S
  origin (p) : D.S.o p = 0
  rho_smooth : ContDiffAt ℝ ω D.rho D.S.p0
  rotation (p) : D.S.d p = D.rho p • rot p.2
  rho_base : D.rho D.S.p0 = D.S.r

  m_smooth : ContDiffAt ℝ ω D.m D.S.p0
  b_smooth : ContDiffAt ℝ ω D.b D.S.p0
  params : ∀ᶠ p in 𝓝 D.S.p0, Soft.Params (D.m p) (D.b p)
  soft (p z) : D.S.f p (pcIso 2 z) = pcIso 2 (Soft.T (D.m p) (D.b p) z)
  rev (p z) : D.rev p (pcIso 2 z) = pcIso 2 (Soft.rev (D.m p) z)
  acts : Acts D.S true D.mirror

  stable : StableAt D.S D.A 0
  unstable : UnstableAt D.S D.B 0
  through : D.A.v D.S.p0 0 = 0
  hom_nonzero : D.A.point D.S.p0 0 ≠ 0
  rev_station : ∀ᶠ p in 𝓝 D.S.p0, ∀ z, D.rev p (D.A.g p z) = D.A.g p (z.1, -z.2)
  jet : D.FoldJet

  unstable_arc : UnstableAt D.S D.C (D.curve 0)
  curve_smooth : ContDiff ℝ ω D.curve
  arc : ∀ᶠ p in 𝓝 D.S.p0, Soft.Arc (D.m p) (D.b p) (D.arc p)

/-- The configurations from which the construction can proceed
(we ask also for irrational rotation). -/
structure Good : Prop extends D.Contact where
  irrational : Irrational (D.S.p0.2 / Real.pi)

end Slide

def FoldSpec : Prop := ∃ D : Slide, D.Good

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold
