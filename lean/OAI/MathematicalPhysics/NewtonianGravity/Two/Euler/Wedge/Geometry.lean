module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Minimum
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wall
public import OAI.MathematicalPhysics.NewtonianGravity.Frames
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
import OAI.MathematicalPhysics.NewtonianGravity.Coordinates
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial

/-!
# The collinear wedge in Jacobi coordinates

`polar` is a unit-radius position for any of our two choices of outer
body. The explicit physical gaps show both descriptions agree. In
particular the wedge potential is the restriction of the Newtonian
potential to this circle (inside the wedge); the polar acceleration
therefore has components `−V` and `V'`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

open Triple Wall Real Set
open scoped RealInnerProductSpace Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

local notation "X" => axis 2 0

variable (m : Wedge)

/-- Unit-radius position on the line, in the split of this wall. -/
def polar (D : Wall) (θ : ℝ) : Q 2 :=
  (cos (m.ang D θ) • X, sin (m.ang D θ) • X)

/-- Unit tangent for increasing global θ. -/
def polar' (D : Wall) (θ : ℝ) : Q 2 :=
  ((-sin (m.ang D θ) * D.sgn) • X, (cos (m.ang D θ) * D.sgn) • X)

lemma hasDerivAt_polar (D θ) : HasDerivAt (m.polar D) (m.polar' D θ) θ := by
  unfold polar polar'
  cd [m.hasDerivAt_ang D θ]
  rw [one_smul]

lemma hasDerivAt_polar' (D θ) : HasDerivAt (m.polar' D) (-m.polar D θ) θ := by
  unfold polar' polar
  cd [m.hasDerivAt_ang D θ]
  vector [D.sgn_sq]

lemma yMode_red (D : Wall) : D.split.yMode.red m = m.mu D := by
  rw [Split.yMode_red, mu]
  cases D
  · rfl
  · rw [mul_comm (m _), add_comm (m _)]
    rfl

lemma xMode_red (D : Wall) : D.split.xMode.red m = m.muOut D := by
  rw [Split.xMode_red, Split.A.total_eq, muOut, mul_comm]
  cases D
  · rfl
  · rw [add_comm (m _)]; rfl

lemma k_eq (D : Wall) : D.split.k m = m.K0 D := by
  rw [Split.k, yMode_red, K0]
  cases D
  · rfl
  · rw [mul_comm (m _)]; rfl

private def pos (θ : ℝ) : Config (Fin 3) 2 :=
  ![-(m.gap B θ • X), 0, m.gap A θ • X]

namespace Pos
variable {m} (hm : m.Pos)
include hm

private lemma read_pos (D θ) :
    D.split.readQ m (m.pos θ) = m.polar D θ := by
  rw [polar]
  apply Prod.ext
  · rw [Split.readQ_fst _ hm, xMode_red]
    rw [← div_mul_cancel₀ (cos _) (hm.sqrt_muOut_pos D).ne', hm.cos_div]
    have a : m.pos θ 0 = -(m.gap B θ • X) := rfl
    have b : m.pos θ 1 = 0 := rfl
    have c : m.pos θ 2 = m.gap A θ • X := rfl
    cases D <;>
      simp only [split_A, split_B, Split.c, Split.a, Split.b, Split.sign,
        a, b, c, other_A, other_B, mass, idx] <;> vector
  · rw [Split.readQ_snd _ hm, yMode_red]
    have e : m.pos θ D.split.b - m.pos θ D.split.a = m.gap D θ • X := by
      cases D
      · exact sub_zero _
      · exact (zero_sub _).trans (neg_neg _)
    rw [e, smul_smul, gap, mul_div_cancel₀ _ (hm.sqrt_mu_pos D).ne']

lemma change_polar (D E : Wall) (θ) :
    D.split.changeQ E.split m (m.polar D θ) = m.polar E θ := by
  rw [← hm.read_pos, Split.changeQ_readQ _ _ hm, hm.read_pos]

lemma change_polar' (D E : Wall) (θ) :
    D.split.changeQ E.split m (m.polar' D θ) = m.polar' E θ := by
  have h : HasDerivAt (m.polar E) (D.split.changeQ E.split m (m.polar' D θ)) θ := by
    rw [← funext (hm.change_polar D E)]
    exact (D.split.changeQ E.split m).hasFDerivAt.comp_hasDerivAt θ (m.hasDerivAt_polar D θ)
  exact h.unique (m.hasDerivAt_polar E θ)

lemma change_polar_C (D : Wall) (θ) :
    (D.split.changeQ .C m (m.polar D θ)).2 =
      (√(Split.C.yMode.red m) * m.span θ) • X := by
  rw [← hm.read_pos, Split.changeQ_readQ _ _ hm, Split.readQ_snd _ hm, mul_smul, span, add_smul]
  exact congrArg (_ • ·) (sub_neg_eq_add _ _)

variable {θ : ℝ}

lemma norm_y_polar (D E : Wall) (h : θ ∈ Icc 0 m.alpha) :
    ‖(D.split.changeQ E.split m (m.polar D θ)).2‖ = sin (m.ang E θ) := by
  rw [hm.change_polar, polar, norm_smul, norm_axis (by decide), mul_one, Real.norm_eq_abs,
    abs_of_nonneg (hm.sin_nonneg (m.ang_mem_Icc E h))]

lemma norm_y_polar_C (D : Wall) (h : θ ∈ Icc 0 m.alpha) :
    ‖(D.split.changeQ .C m (m.polar D θ)).2‖ =
      √(Split.C.yMode.red m) * m.span θ := by
  rw [hm.change_polar_C, norm_smul, norm_axis (by decide), mul_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (hm.span_pos h).le)]

lemma y_polar_C_ne (D : Wall) (h : θ ∈ Icc 0 m.alpha) :
    (D.split.changeQ .C m (m.polar D θ)).2 ≠ 0 := by
  rw [← norm_pos_iff, hm.norm_y_polar_C D h]
  exact mul_pos (sqrt_pos_of_pos (Split.C.yMode_red_pos hm)) (hm.span_pos h)

lemma dom_polar (D : Wall) (h : θ ∈ Ioo 0 m.alpha) : m.polar D θ ∈ D.split.domQ m := by
  have hc := Ioo_subset_Icc_self h
  have g (E : Wall) : (D.split.changeQ E.split m (m.polar D θ)).2 ≠ 0 := by
    rw [← norm_pos_iff, hm.norm_y_polar D E hc]
    exact hm.sin_pos (m.ang_mem_Ioo E h)
  rintro (_ | _ | _)
  exact g B
  exact g A
  exact hm.y_polar_C_ne D hc

lemma gap_wall_unit (D : Wall) (t : Split) (ht : t ≠ D.split) :
    (D.split.changeQ t m (X, 0)).2 ≠ 0 := by
  have hc := m.ang_mem_Icc D ⟨le_refl 0, hm.alpha_pos.le⟩
  rw [show (X, 0) = m.polar D (m.ang D 0) by
    rw [polar, ang_ang, cos_zero, sin_zero, one_smul, zero_smul]]
  have e : t = .C ∨ t = D.other.split := by
    revert ht; cases t <;> cases D <;> decide
  rcases e with rfl | rfl
  · exact hm.y_polar_C_ne D hc
  rw [← norm_pos_iff, hm.norm_y_polar D _ hc, ang_other, ang_ang, sub_zero]
  exact hm.sin_alpha_pos

lemma gap_wall (D : Wall) {r : ℝ} (hr : r ≠ 0) (t : Split) (ht : t ≠ D.split) :
    (D.split.changeQ t m (r • X, 0)).2 ≠ 0 := by
  rw [← show r • (0 : OAI.MathematicalPhysics.NewtonianGravity.V 2) = 0 from smul_zero _,
    ← Prod.smul_mk, map_smul, smul_zero]
  exact smul_ne_zero hr (hm.gap_wall_unit D t ht)

lemma U_polar (D : Wall) (h : θ ∈ Icc 0 m.alpha) :
    D.split.U m (m.polar D θ) = m.V θ := by
  rw [Split.U, show Finset.univ = {A.split, B.split, Split.C} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hm.norm_y_polar D A h, hm.norm_y_polar D B h, k_eq, k_eq, ← m.div_gap, ← m.div_gap,
    hm.norm_y_polar_C D h, Split.k]
  rw [mul_comm (m _ * m _), mul_div_mul_left _ _ (sqrt_pos_of_pos (Split.C.yMode_red_pos hm)).ne',
    ← add_assoc]
  rfl

end Pos

/-! ## Polar expansion -/

lemma inner_X : ⟪X, X⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_axis (by decide), one_pow]

lemma norm_polar (D θ) : pairing 2 (m.polar D θ) (m.polar D θ) = 1 := by
  rw [pairing_apply, polar]
  vector [inner_X, sin_sq_add_cos_sq (m.ang D θ)]

lemma norm_polar' (D θ) : pairing 2 (m.polar' D θ) (m.polar' D θ) = 1 := by
  rw [pairing_apply, polar']
  vector [inner_X, sin_sq_add_cos_sq (m.ang D θ), D.sgn_sq]

lemma cross_polar (D θ) : pairing 2 (m.polar D θ) (m.polar' D θ) = 0 := by
  rw [pairing_apply, polar, polar']
  vector

local notation "M" => flipAxis 2 1

lemma flip_X : M X = X := by
  rw [flipAxis_axis, ite_eq_right (by decide)]

lemma flip_polar (D θ) : mapQ M (m.polar D θ) = m.polar D θ := by
  rw [polar, mapQ_apply, map_smul, map_smul, flip_X]

lemma flip_polar' (D θ) : mapQ M (m.polar' D θ) = m.polar' D θ := by
  rw [polar', mapQ_apply, map_smul, map_smul, flip_X]

lemma axial_of_flip {x} (h : M x = x) : x = ⟪x, X⟫ • X := by
  have h₁ : x 1 = 0 := by
    refine neg_eq_self.mp ?_
    rw [← show (M x) 1 = -x 1 by rw [flipAxis_apply_apply, ite_eq_left (by rfl)], h]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [PiLp.smul_apply, axis_apply, ite_eq_left (by rfl), smul_eq_mul, mul_one]
    exact (inner_axis_right_fin 0 x).symm
  · rw [h₁, PiLp.smul_apply, axis_apply, ite_eq_right (by decide), smul_zero]

lemma polar_expansion (D θ) {q} (hq : mapQ M q = q) :
    q = pairing 2 q (m.polar D θ) • m.polar D θ +
      pairing 2 q (m.polar' D θ) • m.polar' D θ := by
  have h₁ : q.1 = ⟪q.1, X⟫ • X := axial_of_flip (congrArg Prod.fst hq)
  have h₂ : q.2 = ⟪q.2, X⟫ • X := axial_of_flip (congrArg Prod.snd hq)
  rw [pairing_apply, pairing_apply, polar, polar']
  vector [h₁, h₂, sin_sq_add_cos_sq (m.ang D θ), D.sgn_sq]

lemma Pos.accel_polar {m : Wedge} (hm : m.Pos) (D : Wall) {θ} (h : θ ∈ Ioo 0 m.alpha) :
    D.split.accel m (m.polar D θ) = -m.V θ • m.polar D θ + m.V' θ • m.polar' D θ := by
  have hf : mapQ M (D.split.accel m (m.polar D θ)) = D.split.accel m (m.polar D θ) := by
    rw [← Split.accel_mapQ _ _ (isOrth_flipAxis 2 1), flip_polar]
  have hd := D.split.hasFDerivAt_U hm (hm.dom_polar D h)
  have htan : pairing 2 (D.split.accel m (m.polar D θ)) (m.polar' D θ) = m.V' θ := by
    apply (hd.comp_hasDerivAt θ (m.hasDerivAt_polar D θ)).unique
    apply (hm.hasDerivAt_V h).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds h] with _ ht
    exact hm.U_polar D (Ioo_subset_Icc_self ht)
  rw [m.polar_expansion D θ hf, Split.pairing_accel_self _ hm, htan,
    hm.U_polar D (Ioo_subset_Icc_self h)]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
