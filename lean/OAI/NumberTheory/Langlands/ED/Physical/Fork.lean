module

public import Mathlib.Analysis.InnerProductSpace.Subspace
public import OAI.NumberTheory.Langlands.ED.Physical.Ever
public import OAI.NumberTheory.Langlands.ED.Physical.Compass
public import OAI.NumberTheory.Langlands.ED.Scalar.Ambient
public import OAI.NumberTheory.Langlands.ED.Scalar.AmbientSkew
import OAI.NumberTheory.Langlands.ED.AnomalyBasic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}
variable [Division.Laws] [PencilExtension.{0}]

open scoped InnerProductSpace

/-- Holds on marks from distinct external factors. -/
structure Fork (s : Scalar R) (A : Diagram d R.B) (x y : d → ℂ) : Prop where
  z : gram A x y = ⟪s.vec A y, s.vec A x⟫_ℂ
  w : s.homega A x y = s.omega (s.vec A x) (s.vec A y)

variable [R.Coherent] (hs : s.Valid)
variable {A : Diagram d R.B} {B : Diagram e R.B} {X : Diagram (d ⊕ e) R.B}
variable (ha : s.Horizontal A) (hb : s.Horizontal B) (h : s.Product A B X)
include hs

omit [R.Coherent] in
lemma fork_swap {x y : d → ℂ} (ha : s.Horizontal A) (p : Fork s A x y) :
    Fork s A y x where
  z := by rw [← inner_conj_symm, ← p.z, ha.conj_gram hs]
  w := by rw [ha.homega_swap hs,p.w,s.omega_apply,s.omega_apply,s.skew.skew]; ring

include ha hb h
lemma fork_left {x y : d → ℂ} (p : Fork s A x y) : Fork s X (leftRow x) (leftRow y) where
  z := by rw [ha.vec_left hs hb h, ha.vec_left hs hb h, ha.gram_left hs hb h, p.z]
  w := by rw [ha.vec_left hs hb h, ha.vec_left hs hb h, ha.homega_left hs hb h, p.w]

lemma fork_right {x y : e → ℂ} (p : Fork s B x y) : Fork s X (rightRow x) (rightRow y) where
  z := by rw [ha.vec_right hs hb h, ha.vec_right hs hb h, ha.gram_right hs hb h, p.z]
  w := by rw [ha.vec_right hs hb h, ha.vec_right hs hb h, ha.homega_right hs hb h, p.w]

lemma fork (sk : s.IsSkew s.skew) (x : d → ℂ) (y : e → ℂ) :
    Fork s X (leftRow x) (rightRow y) where
  z := by
    rw [ha.vec_left hs hb h, ha.vec_right hs hb h, hs.inner_vec ha hb,ha.pair_eq hs hb h]
  w := by
    rw [ha.vec_left hs hb h, ha.vec_right hs hb h]
    change _ = s.skew.omega _ _
    rw [sk ha hb]
    symm
    have i := (ha.product_cross hs hb).unique h hs.effective .univ .univ
    rw [joint_univ] at i
    unfold Scalar.skewPair
    simpa using! (ha.cross hs hb).homega_compare hs (ha.product hb h) i.compare
      (leftRow x) (rightRow y)

omit hb h
omit hs ha [R.Coherent] [Division.Laws] [PencilExtension] in
lemma face_fork {H : Submodule ℂ s.H} {Q : QuatStr H}
    (fit : s.skew.Fits H.subtypeₗᵢ Q)
    {x y : d → ℂ} (p : Fork s A x y)
    {u v : H} (hx : s.vec A x = u) (hy : s.vec A y = v) :
    horiz s A x y = face Q u v := by
  unfold horiz face
  rw [p.z,p.w,hx,hy,s.omega_apply,Q.omega_apply]
  change Label.mk _ ⟪s.skew.J (H.subtypeₗᵢ u), _⟫_ℂ = _
  rw [fit]; rfl

lemma external_shot {t : Tests R} (r : IsPhysical s t)
    {H : Submodule ℂ s.H} {Q : QuatStr H} (fit : s.skew.Fits H.subtypeₗᵢ Q)
    {x y : d → ℂ} (p : Fork s A x y)
    {u v : H} (hx : s.vec A x = u) (hy : s.vec A y = v)
    (q : Labels) (W : Matrix d d ℂ) :
    shotAt x y (pair s (t q) ⟨Set.univ,A⟩).deg W / brank (A 0) =
      (-2 * (⟪v,turn Q q.val u⟫_ℂ).re : ℝ) := by
  rw [(r.horizontalAt hs q ha x y W).2,face_fork fit p hx hy,face_halo]

end OAI.NumberTheory.Langlands.ED.Physical
