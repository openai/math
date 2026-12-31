module

public import OAI.NumberTheory.Langlands.ED.LocalAPI
public import OAI.NumberTheory.Langlands.ED.Anomaly
import OAI.NumberTheory.Langlands.ED.Scalar.Horizontal.SkewPair
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.SkewExtend
import OAI.NumberTheory.Langlands.ED.Scalar.Ambient

/-! # Ambient skew form from anomaly amplification tests -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections FundamentalCurve.Renewal
open scoped InnerProductSpace

variable [Division] [Division.Laws] [PencilExtension.{0}]

namespace Scalar

variable {R : Arith}
variable [R.Coherent]

private structure Token (s : Scalar R) where
  {d : Type}
  [fin : Fintype d]
  {A : Diagram d R.B}
  h : s.Horizontal A
  row : d → ℂ

variable {s : Scalar R} (hs : s.Valid)

namespace Token

attribute [local instance] fin

private def v (x : Token s) : s.H := s.vec x.A x.row

private def p (x y : Token s) : ℂ := s.skewPair x.A y.A x.row y.row

private def energy (x : Token s) : ℝ := (gram x.A x.row x.row).re

include hs

private theorem dense : DenseRange (v (s := s)) := by
  apply hs.dense.mono
  rintro _ ⟨A,ha,rfl⟩
  exact ⟨⟨ha,1⟩, rfl⟩

omit [R.Coherent] in
private theorem skew (x y : Token s) : p x y = -p y x := x.h.skewPair_swap hs y.h ..

private theorem sub (y y' : Token s) :
    ∃ z, v z = v y - v y' ∧ ∀ x, p x z = p x y - p x y' := by
  have prod := y.h.product_cross hs y'.h
  have h := y.h.cross hs y'.h
  refine ⟨⟨h, leftRow y.row - rightRow y'.row⟩, ?_, ?_⟩
  · simp only [v, map_sub, y.h.vec_left hs y'.h prod, y.h.vec_right hs y'.h prod]
  intro x
  simp only [p, x.h.skewPair_sub_right hs h, x.h.skewPair_left hs y.h y'.h prod,
    x.h.skewPair_right hs y.h y'.h prod]

omit [R.Coherent] in
private theorem rot (y : Token s) :
    ∃ z, v z = Complex.I • v y ∧ ∀ x, p x z = Complex.I * p x y :=
  ⟨⟨y.h, Complex.I • y.row⟩, map_smul (s.vec y.A) .., fun x =>
    x.h.skewPair_smul_right hs y.h ..⟩

attribute [local instance] InnerProductSpace.complexToReal in
private theorem mean (y : Token s) :
    ∃ z, v z = v y ∧ (∀ x, p x z = p x y) ∧ energy z ≤ (energy y + ‖v y‖^2)/2 := by
  have prod := y.h.product_cross hs y.h
  have h := y.h.cross hs y.h
  refine ⟨⟨h, (2 : ℂ)⁻¹ • (leftRow y.row + rightRow y.row)⟩, ?_, ?_, ?_⟩
  · simp only [v, map_smul, map_add, y.h.vec_left hs y.h prod, y.h.vec_right hs y.h prod]
    rw [← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · intro x
    simp only [p, x.h.skewPair_smul_right hs h, x.h.skewPair_add_right hs h,
      x.h.skewPair_left hs y.h y.h prod, x.h.skewPair_right hs y.h y.h prod]
    ring
  · have eq := y.h.height_pairing hs y.h y.row y.row
    rw [real_inner_self_eq_norm_sq] at eq
    simp only [energy, v, h.gram_smul_left hs, h.gram_smul_right hs]
    rw [map_inv₀, map_ofNat]
    norm_num [Complex.mul_re]
    linarith

variable [AnomalyAPI]

private theorem bound (x y : Token s) : ‖p x y‖ ^ 2 ≤ energy x * energy y := by
  have prod := x.h.product_cross hs y.h
  have b := (AnomalyAPI.tests hs).hBound (x.h.cross hs y.h)
    (leftRow x.row) (rightRow y.row)
  rw [x.h.gram_left hs y.h prod, x.h.gram_right hs y.h prod] at b
  exact b

private theorem exists_skew : ∃ k, s.IsSkew k := by
  have nn (x : Token s) : 0 ≤ energy x := (sq_nonneg _).trans (x.h.norm_sq_le hs x.row)
  obtain ⟨k,h⟩ := exists_skewOp_of_bdd (dense hs) p (skew hs)
    (external_bound p v energy nn (skew hs) (bound hs) (mean hs)) (sub hs) (rot hs)
  refine ⟨k, ?_⟩
  intro d e _ _ A B ha hb x y
  exact h ⟨ha,x⟩ ⟨hb,y⟩

end Token

variable [AnomalyAPI]
include hs

public theorem Valid.isSkew : s.IsSkew s.skew := by
  have h := Token.exists_skew hs
  rw [skew, dite_eq_left h]
  exact h.choose_spec

public theorem Valid.skew_error
    {d : Type} [Fintype d] {A : Diagram d R.B} (h : s.Horizontal A) (x y : d → ℂ) :
    ‖s.homega A x y - s.omega (s.vec A x) (s.vec A y)‖^2 ≤
      ((gram A x x).re - ‖s.vec A x‖^2) * ((gram A y y).re - ‖s.vec A y‖^2) := by
  have prod := h.product_cross hs h
  have k := h.cross hs h
  have eq :
      s.homega (s.cross A A) (leftRow x - rightRow x) (leftRow y - rightRow y) =
      2 * (s.homega A x y - s.skewPair A A x y) := by
    rw [k.homega_sub hs, k.homega_sub_right hs, k.homega_sub_right hs,
      h.homega_left hs h prod, h.homega_right hs h prod, k.homega_swap hs (rightRow x),
      ← h.skewPair_eq hs h prod, ← h.skewPair_eq hs h prod, h.skewPair_swap hs h y x]
    ring
  have b := (AnomalyAPI.tests hs).hBound k
    (leftRow x - rightRow x) (leftRow y - rightRow y)
  rw [eq, norm_mul, Complex.norm_ofNat, mul_pow] at b
  rw [omega, hs.isSkew h h, h.defect hs, h.defect hs]
  linarith

end Scalar

public theorem SkewAPI.of_anomaly [AnomalyAPI] : SkewAPI where
  isSkew hs := hs.isSkew
  error hs := hs.skew_error

end OAI.NumberTheory.Langlands.ED
