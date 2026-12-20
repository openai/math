module

public import Mathlib.Algebra.Order.Star.Real

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Calibration
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.MatrixFrame
import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast Matrix Matrix.Norms.Frobenius

variable {κ : Bool → ℝ} {m : ℕ}

/-- Rank-one matrix; projector if v unit. -/
def outer (v : Half m) : Mat m := Matrix.vecMulVec v v

theorem symm_of_psd {B : Mat m} (h : B.PosSemidef) : B.IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using h.1

theorem outer_psd (v : Half m) : (outer v).PosSemidef := by
  simpa only [outer, star_trivial] using Matrix.posSemidef_vecMulVec_self_star v

theorem outer_symm (v : Half m) : (outer v).IsSymm := symm_of_psd (outer_psd _)

theorem outer_norm {v : Half m} (hv : v ⬝ᵥ v = 1) : ‖outer v‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [outer, mat_vec_sq, hv]; norm_num)

theorem outer_self {v : Half m} (hv : v ⬝ᵥ v = 1) : outer v *ᵥ v = v := by
  simp [outer, Matrix.vecMulVec_mulVec, hv]

theorem outer_ortho {v w : Half m} (h : v ⬝ᵥ w = 0) : outer v *ᵥ w = 0 := by
  simp [outer, Matrix.vecMulVec_mulVec, h]

theorem outer_eigen {B : Mat m} {v : Half m} {t : ℝ} (h : B *ᵥ v = t • v) :
    B * outer v = t • outer v := by
  rw [outer, Matrix.mul_vecMulVec, h, Matrix.smul_vecMulVec]

theorem projector_decomposition {B : Mat m} (h : B.PosSemidef) :
    ∃ (v : Fin m → Half m) (a : Fin m → ℝ),
      (∀ i, v i ⬝ᵥ v i = 1) ∧
      (∀ i j, i ≠ j → v i ⬝ᵥ v j = 0) ∧
      (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ ‖B‖) ∧
      (∀ i, B *ᵥ v i = a i • v i) ∧
      (∑ i, outer (v i)) = 1 := by
  let v : Fin m → Half m := fun i => (h.1.eigenvectorBasis i).ofLp
  let a := h.1.eigenvalues
  have hv (i j) : v i ⬝ᵥ v j = if j = i then 1 else 0 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      using h.1.eigenvectorBasis.inner_eq_ite j i
  have hu (i) : v i ⬝ᵥ v i = 1 := by rw [hv, ite_eq_left rfl]
  have he (i) : B *ᵥ v i = a i • v i := h.1.mulVec_eigenvectorBasis i
  have ha (i) : 0 ≤ a i := h.eigenvalues_nonneg i
  refine ⟨v,a,hu,fun i j hij => (hv i j).trans (ite_eq_right (Ne.symm hij)),ha,?_,he,?_⟩
  · intro i
    simpa only [outer_eigen (he i), norm_smul, Real.norm_of_nonneg (ha i),
      outer_norm (hu i), mul_one] using norm_mul_le B (outer (v i))
  · let U : Mat m := h.1.eigenvectorUnitary
    have hU : U * star U = 1 := Unitary.coe_mul_star_self _
    refine Eq.trans ?_ hU
    ext i j
    simp only [Matrix.sum_apply, outer, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.star_apply, star_trivial]
    rfl

/-- Raise the eigenvalues to R one by one, paying a cost per step. -/
theorem raise_bound {B : Mat m} (hB : B.PosSemidef) {R c : ℝ} (hR : ‖B‖ ≤ R)
    (f : Mat m → ℝ)
    (step : ∀ {X : Mat m} {v : Half m} {a t : ℝ},
      X.IsSymm → ‖X‖ ≤ R + m * R →
      v ⬝ᵥ v = 1 → X *ᵥ v = a • v →
      0 ≤ a → a ≤ R → 0 ≤ t → t ≤ R →
      f X ≤ f (X + t • outer v) + c) :
    f B ≤ f (R • 1) + m * c := by
  obtain ⟨v,a,hu,ho,ha,hb,he,h1⟩ := projector_decomposition hB
  let t i := R - a i
  let D i := t i • outer (v i)
  have hr : 0 ≤ R := (norm_nonneg _).trans hR
  have ht (i) : 0 ≤ t i := sub_nonneg.mpr ((hb i).trans hR)
  have tl (i) : t i ≤ R := sub_le_self _ (ha i)
  let X (s : Finset (Fin m)) := B + ∑ i ∈ s, D i
  have xs (s) : (X s).IsSymm := symm_of_psd <| hB.add <|
    Matrix.posSemidef_sum s fun i _ => (outer_psd _).smul (ht i)
  have xn (s) : ‖X s‖ ≤ R + m * R := by
    refine (norm_add_le ..).trans (add_le_add hR ?_)
    have hs : (s.card : ℝ) ≤ m := by
      exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin m))
    apply le_trans _ (mul_le_mul_of_nonneg_right hs hr)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply norm_sum_le_of_le
    intro i _
    simpa only [D, norm_smul, Real.norm_of_nonneg (ht i), outer_norm (hu i), mul_one]
      using tl i
  have xe (s) (i) (hi : i ∉ s) : X s *ᵥ v i = a i • v i := by
    unfold X
    rw [Matrix.add_mulVec, he, Matrix.sum_mulVec, Finset.sum_eq_zero, add_zero]
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hi hj
    unfold D
    rw [Matrix.smul_mulVec, outer_ortho (ho j i hji), smul_zero]
  have allX : X Finset.univ = R • 1 := by
    have hd (i) : D i = R • outer (v i) - B * outer (v i) := by
      rw [outer_eigen (he i), ← sub_smul]
    simp only [X, hd, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.mul_sum,
      h1, mul_one]
    abel
  have h (s) : f B ≤ f (X s) + s.card * c := by
    induction s using Finset.induction with
    | empty => simp [X]
    | @insert i s hi ih =>
      have hx : X (insert i s) = X s + D i := by
        unfold X; rw [Finset.sum_insert hi]; abel
      rw [hx, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm (_ * c), ← add_assoc]
      exact ih.trans (add_le_add
        (step (xs s) (xn s) (hu i) (xe s i hi) (ha i) ((hb i).trans hR) (ht i) (tl i))
        le_rfl)
  simpa only [allX, Finset.card_univ, Fintype.card_fin] using h Finset.univ

/-! ## Geometry of the defect -/

namespace Arena

variable (A : Arena κ) (h : A.Grade)

/-- Excess pairing. -/
def excess (v y : A.U) := A.p h v ⬝ A.p h y - ⟪v,y⟫

theorem excess_symm (v y) : A.excess h v y = A.excess h y v := by
  unfold excess; rw [Room.symm, real_inner_comm]

variable [A.Valid]

@[fun_prop] theorem ple_excess : Pleasant (fun z : A.U × A.U => A.excess h z.1 z.2) := by
  unfold excess; fun_prop

theorem excess_nn (v y) : 0 ≤ A.excess h v y :=
  sub_nonneg.mpr (A.dot_p ..)

theorem excess_smul {t : ℝ} (ht : 0 ≤ t) (v y) : A.excess h v (t • y) = t * A.excess h v y := by
  unfold excess; rw [A.p_scale _ ht, scaleR ht, real_inner_smul_right, mul_sub]

private theorem excess_sector' (v y : A.U) :
    A.excess h (v+y) y ≤ A.excess h v y ∧
      ∀ a : (A.room h).F, A.p h v ⬝ a + A.p h y ⬝ a ≤
        A.p h (v+y) ⬝ a + Real.sqrt (2 * A.excess h v y) * ‖a‖ := by
  have s := (A.room h).sector (A.p h v) (A.p h y) (A.p h (v+y))
  simp only [self, norm_p] at s
  let D := 2 * (A.excess h v y - A.excess h v (v+y) - A.excess h y (v+y))
  have hd :
      ‖v‖ ^ 2 + ‖y‖ ^ 2 + 2 * (A.p h v ⬝ A.p h y) + ‖v+y‖ ^ 2 -
        2 * (A.p h v ⬝ A.p h (v+y) + A.p h y ⬝ A.p h (v+y)) = D := by
    simp only [D,excess, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_comm y v, norm_add_sq_real]
    ring
  rw [hd] at s
  have hv := A.excess_nn h v (v+y)
  constructor
  · rw [excess_symm]
    linarith only [s.1, hv]
  · intro a
    have le : D ≤ 2 * A.excess h v y := by
      linarith [A.excess_nn h y (v+y)]
    exact (s.2 a).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt le) (nn a)))

theorem excess_step {t : ℝ} (ht : 0 ≤ t) (v y) :
    A.excess h (v + t • y) y ≤ A.excess h v y := by
  rcases ht.eq_or_lt with h0|h0
  · simp [← h0]
  · simpa only [A.excess_smul h ht, mul_le_mul_iff_right₀ h0] using
      (A.excess_sector' h v (t • y)).1

theorem sector_p (v y : A.U) (a : (A.room h).F) :
    A.p h v ⬝ a + A.p h y ⬝ a ≤
      A.p h (v+y) ⬝ a + Real.sqrt (2 * A.excess h v y) * ‖a‖ :=
  (A.excess_sector' ..).2 a

theorem excess_add (v y z : A.U) :
    A.excess h v z ≤ A.excess h (v+y) z + Real.sqrt (2 * A.excess h v y) * ‖z‖ := by
  have a := A.sector_p h v y (A.p h z)
  rw [norm_p] at a
  rw [excess, excess, inner_add_left]
  linarith only [a, A.dot_p h y z]

end Arena

/-! ## Expected defect -/

namespace Plan

variable {A : Arena κ} {r : ℕ} (p : Plan A r)

def defect (B H : Mat m) :=
  avg (gauss (Col r m)) (fun w => A.excess p.h (design p.cxy w B) (design p.cxy w H))

variable [A.Valid]

theorem defect_ker {v : Half m} (hv : v ⬝ᵥ v = 1) {B : Mat m}
    (hs : B.IsSymm) (hb : B *ᵥ v = 0) :
    p.defect B (outer v) ≤ Real.sqrt (‖B‖ ^ 2 * p.S) * p.width := by
  let f (x : A.U) (z : Param r) := A.excess p.h x (p.c z)
  have eq (x) : avg (gauss _) (f x) = p.mean x := by
    unfold f
    simp_rw [A.excess_symm p.h x]
    simp only [Arena.excess, avg_pull, p.avg_c, inner_zero_left, sub_zero, mean, pc]
  let μ := gauss (Col r m)
  calc
    _ = avg μ (fun w => f (design p.cxy w B) (eval w (v,v))) := by
      simp only [defect, outer, design_vec, f, Shape.c_xy, μ]
    _ = avg μ (fun w => avg (gauss _) (f (design p.cxy w B))) :=
      avg_design_eval p.cxy hv hs hb (fun x => f x.1 x.2) (by unfold f; fun_prop)
    _ ≤ Real.sqrt (avg μ (fun w => ‖design p.cxy w B‖ ^ 2)) * p.width := by
      refine acs_const μ p.width_nn (fun w => ?_) (by unfold f; fun_prop)
      rw [eq, mul_comm]
      exact p.mean_width _
    _ = _ := by unfold μ; rw [avg_design_sq]; rfl

theorem defect_step {t : ℝ} (ht : 0 ≤ t) (X P : Mat m) :
    p.defect (X + t • P) P ≤ p.defect X P := by
  unfold defect
  refine amono _ fun w => ?_
  rw [map_add, map_smul]
  exact A.excess_step p.h ht _ _

/-- Also works if v has nonnegative eigenvalue. -/
theorem defect_eigen {v : Half m} (hv : v ⬝ᵥ v = 1) {X : Mat m}
    (hs : X.IsSymm) {a : ℝ} (ha : 0 ≤ a) (he : X *ᵥ v = a • v)
    {R : ℝ} (hR : ‖X‖ + a ≤ R) :
    p.defect X (outer v) ≤ Real.sqrt (R ^ 2 * p.S) * p.width := by
  let Y := X - a • outer v
  have hs' : Y.IsSymm := hs.sub ((outer_symm v).smul a)
  have he' : Y *ᵥ v = 0 := by
    rw [show Y = _ - _ from rfl, Matrix.sub_mulVec, he, Matrix.smul_mulVec, outer_self hv, sub_self]
  have hY : ‖Y‖ ≤ R := (norm_sub_le ..).trans (by
    rwa [norm_smul, Real.norm_of_nonneg ha, outer_norm hv, mul_one])
  calc
    _ ≤ p.defect Y (outer v) := by simpa [Y] using p.defect_step ha Y (outer v)
    _ ≤ _ := p.defect_ker hv hs' he'
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hY 2) p.S_nn)) p.width_nn

theorem defect_add {t : ℝ} (ht : 0 ≤ t) (X Y : Mat m)
    {P : Mat m} (hP : ‖P‖ = 1) :
    p.defect X P ≤ p.defect (X + t • Y) P +
      Real.sqrt (2 * (t * p.defect X Y)) * Real.sqrt p.S := by
  let f (w : Col r m) :=
    Real.sqrt (2 * (t * A.excess p.h (design p.cxy w X) (design p.cxy w Y)))
  have hf : Pleasant f := by unfold f; fun_prop
  let μ := gauss (Col r m)
  have eq : avg μ (fun w => f w ^ 2) = 2 * (t * p.defect X Y) := by
    rw [defect, ← avg_const_mul, ← avg_const_mul]
    exact avg_congr fun _ =>
      Real.sq_sqrt (mul_nonneg (by norm_num) (mul_nonneg ht (A.excess_nn ..)))
  have eq' : avg μ (fun w => ‖design p.cxy w P‖ ^ 2) = p.S := by
    unfold μ; rw [avg_design_sq, hP, one_pow, one_mul]; rfl
  rw [add_comm, ← sub_le_iff_le_add, defect, defect, ← avg_sub, ← eq, ← eq']
  refine acs _ fun w => ?_
  rw [map_add, map_smul, sub_le_iff_le_add, add_comm]
  simpa only [f, A.excess_smul _ ht] using
    A.excess_add p.h (design p.cxy w X) (t • design p.cxy w Y) (design p.cxy w P)

/-- Fixed-size bound. Only its asymptotic smallness matters. -/
def flatCap (m : ℕ) (R : ℝ) :=
  let d := Real.sqrt ((R + m*R + R) ^ 2 * p.S) * p.width
  d + m * (Real.sqrt (2 * (R * d)) * Real.sqrt p.S)

theorem defect_le {v : Half m} (hv : v ⬝ᵥ v = 1) {B : Mat m} (hb : B.PosSemidef)
    {R : ℝ} (hR : ‖B‖ ≤ R) :
    p.defect B (outer v) ≤ p.flatCap m R := by
  let d := Real.sqrt ((R + m*R + R) ^ 2 * p.S) * p.width
  have hd : 0 ≤ d := mul_nonneg (Real.sqrt_nonneg _) p.width_nn
  have hr : 0 ≤ R := (norm_nonneg _).trans hR
  let c := Real.sqrt (2 * (R * d)) * Real.sqrt p.S
  calc
    _ ≤ p.defect (R • 1) (outer v) + m * c := by
      refine raise_bound hb hR (fun X => p.defect X (outer v)) ?_
      intro X w a t hs hx hw he ha har ht htr
      have hx' : p.defect X (outer w) ≤ d :=
        p.defect_eigen hw hs ha he (add_le_add hx har)
      exact (p.defect_add ht X (outer w) (outer_norm hv)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg htr hx' ht hd) (by norm_num))) (Real.sqrt_nonneg _)))
    _ ≤ d + m * c := by
      apply add_le_add _ le_rfl
      apply p.defect_eigen hv (Matrix.isSymm_one.smul R) hr
        (by rw [Matrix.smul_mulVec, Matrix.one_mulVec])
      rw [norm_smul, Real.norm_of_nonneg hr]
      have hI : ‖(1 : Mat m)‖ ≤ 1 + m := by
        nlinarith [mat_one_sq (m := m)]
      linarith [mul_le_mul_of_nonneg_left hI hr]

end Plan

theorem Balanced.flatCap {u : Line} {A : ℕ → Arena κ} [∀ n, (A n).Valid]
    {r : ℕ → ℕ} {p : Plans A r} (b : Balanced u p) (m) (R) :
    u.g (fun n => (p n).flatCap m R) ≺ 1 := by
  gtrop u [b.S, b.width] with [Plan.flatCap]

end OAI.NumberTheory.BSD.RADCOM.Frames
