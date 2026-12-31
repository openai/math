module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Hinge.Hessian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.RigMPotentialDesignAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Slot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Box
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Choosing a weak hinge lens

Positive polar part of the mixed block; pinching and coercivity after
inserting the lens. (Ni, Nj.)

Main results:

* `Strong.lenses`: family of lenses, varying the target exponent.
* `Tuning.persist`: basis from approximately matching the model Hessian
  for the central ray of a lens.
* `Spring.stiff`: quantitative Hessian bounds (we will use this with
  arbitrary offsets from the center).
* At the end of this file, an application to finding the diagonal
  saddle: `Cushioned.rest` and `Cushioned.error`.

Briefly, for mixed block `b` and desired contraction `r` we use the
positive part `W` in the polar decomposition of `b`. Set `Z=W/r`;
thus `-b Z⁻¹` and its transpose scale norms by `r`. Target the diagonal
block `T=Z+b Z⁻¹ bᵗ` to get exactly these contractions as in
`Jacobi.basis`. The strong inequalities leave room for this: `Z`
is still small, and so `T` remains strictly below the original
diagonal block `D`. We go from `D` to `T` by realizing transverse
Hessian `T-D` via focusing lens.

In fact for every offset (also at infinity) we get good coercivity
inequalities with a common transfer form, since the transverse
Hessian is bounded below by its on-axis value. See the square
completion `Aim.square` and the strict inequality after a small change
in transfer form `Aim.strict_transfer`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Hinge

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith

open Hb Filter Function
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances Fast FastInstances.Elementwise
sb_fix_matrix

open ContinuousLinearMap renaming map_zero → cmap_zero, map_add → cmap_add,
  map_smul → cmap_smul, map_neg → cmap_neg, map_sub → cmap_sub

@[expose] public section

/-- Cut coordinate projection of the initial point. -/
def input : Ends →L[ℝ] V 3 :=
  (txCLE 2).toContinuousLinearMap.comp (ContinuousLinearMap.fst ..)

lemma input_apply (v : Ends) : input v = tx v.1.1 v.1.2 := rfl

/-- Hessian modified by the lens; offset `a` in hinge cut coordinates. -/
def model (H : Form) (p : Profile) (a : V 3) : Form :=
  H + (((Profile.d2 p.slice a).flip.comp input).flip.comp input)

lemma model_apply (H : Form) (p : Profile) (a : V 3) (v w : Ends) :
    model H p a v w = H v w + Profile.d2 p.slice a (input v) (input w) := rfl

/-- Strict Hessian inequalities with a transverse correction subtracted
on one side and added on the other. -/
structure Spring (S : Block) (H : Form) : Prop where
  axial : H along along < 0
  pos : ∀ x y, (x, y) ≠ (0, 0) →
    ⟪x, S x⟫ - ⟪y, S y⟫ <
      H (src 0 x + dst y) (src 0 x + dst y)

lemma Spring.saddle {H : Form} {S : Block} (h : Spring S H) : Saddle 0 H := by
  refine ⟨fun x hx => ?_, h.axial⟩
  have := h.pos x x (fun e => hx (congrArg Prod.fst e))
  rw [sub_self] at this
  exact this

structure Tuning (P rate : ℝ) (H : Form) : Prop where
  saddle : Saddle 0 H
  exact_blocks : ∃ Z,
    Factor (B 0 H) Z ∧ D 0 H = target (B 0 H) Z ∧
    exponent (blocks (B 0 H) Z) = rate * P ∧
    ∀ gap > 0, Pinched rate gap P (blocks (B 0 H) Z)

/-- Lens properties at a dial value. -/
structure Installed (P rate : ℝ) (H : Form) (p : Profile) : Prop where
  good : p.Good
  critical : fderiv ℝ p.slice 0 = 0
  tuning : Tuning P rate (model H p 0)
  spring : ∃ S, Spring S H ∧ ∀ a, Spring S (model H p a)

end

/-! ## Polar part of the mixed block -/

def Self (W : Block) : Prop := ∀ x y, ⟪W x, y⟫ = ⟪x, W y⟫

structure SPD (W : Block) : Prop where
  sym : Self W
  pos : ∀ x, x ≠ 0 → 0 < ⟪x, W x⟫

structure Polar (b W : Block) : Prop where
  spd : SPD W
  norm_eq : ∀ x, ‖W x‖ = ‖b x‖

section

lemma adj_inner (b : Block) (x y : Side) : ⟪x, adj b y⟫ = ⟪b x, y⟫ :=
  b.adjoint_inner_right ..

lemma diagonal {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ Side)
    (v : ι → ℝ) : ∃ W : Block, ∀ x i, ⟪e i, W x⟫ = v i * ⟪e i, x⟫ := by
  let c (i : ι) : Side →L[ℝ] ℝ := v i • InnerProductSpace.toDual ℝ Side (e i)
  refine ⟨∑ i, (c i).smulRight (e i), fun x i => ?_⟩
  rw [sum_apply]
  exact e.orthonormal.inner_right_fintype (fun j => c j x) i

lemma polar_diag {ι : Type} [Fintype ι] {b : Block}
    (hi : Injective b) (e : OrthonormalBasis ι ℝ Side) (d : ι → ℝ)
    (he : ∀ i, adj b (b (e i)) = d i • e i) :
    ∃ W, Polar b W := by
  have hb (x : Side) (i : ι) : ⟪b x, b (e i)⟫ = d i * ⟪x, e i⟫ := by
    rw [← adj_inner, he, real_inner_smul_right]
  have hd i : 0 < d i := by
    have hz : b (e i) ≠ 0 := fun h => e.orthonormal.ne_zero i ((clm_inj _).mp hi _ h)
    have := real_inner_self_pos.mpr hz
    rwa [hb, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow, mul_one] at this
  obtain ⟨W, hw⟩ := diagonal e (fun i => Real.sqrt (d i))
  have parseval (x y : Side) : ⟪x, y⟫ = ∑ i, ⟪e i, x⟫ * ⟪e i, y⟫ := by
    rw [← e.sum_inner_mul_inner x y]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm x]
  refine ⟨W, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    rw [parseval (W x), parseval x]
    exact Finset.sum_congr rfl fun i _ => by rw [hw, hw, mul_assoc, mul_left_comm]
  · intro x hx
    obtain ⟨j, hj⟩ : ∃ j, ⟪e j, x⟫ ≠ 0 := by
      by_contra! h
      have ht := real_inner_self_pos.mpr hx
      rw [parseval, Finset.sum_eq_zero (fun i _ => by rw [h i, zero_mul])] at ht
      exact lt_irrefl _ ht
    rw [parseval]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · rw [hw, mul_left_comm]
      exact mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
    · rw [hw, mul_left_comm]
      exact mul_pos (Real.sqrt_pos.2 (hd j)) (mul_self_pos.2 hj)
  · intro x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← adj_inner b, parseval (W x), parseval x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw, adj_inner, real_inner_comm (b x), hb, real_inner_comm (e i),
      mul_mul_mul_comm, Real.mul_self_sqrt (hd i).le, mul_left_comm]

lemma polar {b : Block} (hi : Injective b) : ∃ W, Polar b W := by
  have hs : (adj b * b : Block).toLinearMap.IsSymmetric := by
    intro x y
    change ⟪adj b (b x), y⟫ = ⟪x, adj b (b y)⟫
    rw [real_inner_comm, adj_inner, adj_inner, real_inner_comm]
  exact polar_diag hi (hs.eigenvectorBasis rfl) (hs.eigenvalues rfl)
    (hs.apply_eigenvectorBasis rfl)

end

/-! ## Exact scaling of the two blocks -/

lemma abs_det_of_isometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] E) (hf : ∀ x, ‖f x‖ = ‖x‖) : |LinearMap.det f| = 1 := by
  let b := stdOrthonormalBasis ℝ E
  let g : E →ₗᵢ[ℝ] E := ⟨f, hf⟩
  have hs : Surjective f := LinearMap.injective_iff_surjective.mp g.injective
  let k := LinearIsometryEquiv.ofSurjective g hs
  have hb : ⇑(b.map k) = f ∘ b.toBasis := funext fun i => by
    rw [b.map_apply, comp_apply, OrthonormalBasis.coe_toBasis]
    rfl
  have hd := b.det_to_matrix_orthonormalBasis (b.map k)
  rwa [hb, Module.Basis.det_comp, Module.Basis.det_self, mul_one, Real.norm_eq_abs] at hd

structure Ratio (T : Block) (r : ℝ) : Prop where
  pos : 0 < r
  eq : ∀ x, ‖T x‖ = r * ‖x‖

section

variable {T : Block} {r : ℝ}

lemma Ratio.det (h : Ratio T r) : |T.det| = r^2 := by
  have hd := abs_det_of_isometry (r⁻¹ • T.toLinearMap) fun x => by
    change ‖r⁻¹ • T x‖ = ‖x‖
    rw [norm_smul_of_nonneg (inv_pos.mpr h.pos).le, h.eq, inv_mul_cancel_left₀ h.pos.ne']
  have hr := sq_pos_of_pos h.pos
  have hn : Module.finrank ℝ Side = 2 := finrank_euclideanSpace_fin
  rw [LinearMap.det_smul, hn, inv_pow, abs_mul, abs_of_pos (inv_pos.mpr hr),
    inv_mul_eq_one₀ hr.ne'] at hd
  exact hd.symm

lemma Ratio.inv (h : Ratio T r) : T.IsInvertible := by
  refine invertible_of_inj ((clm_inj _).mpr fun x hx => ?_) rfl
  have he := (h.eq x).symm
  rwa [hx, norm_zero, mul_eq_zero, or_iff_right h.pos.ne', norm_eq_zero] at he

lemma Ratio.inverse (h : Ratio T r) : Ratio T.inverse r⁻¹ := by
  refine ⟨inv_pos.mpr h.pos, fun x => ?_⟩
  have he := h.eq (T.inverse x)
  rw [h.inv.self_apply_inverse] at he
  rw [he, inv_mul_cancel_left₀ h.pos.ne']

lemma Ratio.norm (h : Ratio T r) : ‖T‖ ≤ r :=
  T.opNorm_le_bound h.pos.le fun x => (h.eq x).le

lemma Ratio.transpose (h : Ratio T r) {V : Block}
    (ht : ∀ x y, ⟪x, V y⟫ = ⟪T x, y⟫) :
    Ratio V r := by
  refine ⟨h.pos, fun z => ?_⟩
  obtain ⟨y, rfl⟩ := h.inv.surjective z
  have he : V (T y) = r^2 • y := by
    apply ext_inner_left ℝ
    intro x
    rw [ht, real_inner_smul_right,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← cmap_add, h.eq, h.eq, h.eq]
    ring
  rw [he, norm_smul_of_nonneg (sq_nonneg _), h.eq, sq, mul_assoc]

lemma Ratio.pinched (h : Ratio T r) {c gap P : ℝ} (hc : Real.exp (c * P) = r)
    (hg : 0 < gap) (hP : 0 < P) (x : Side) (hx : x ≠ 0) :
    ‖T x‖ ∈ Set.Ioo (Real.exp ((c - gap)*P) * ‖x‖) (Real.exp ((c + gap)*P) * ‖x‖) := by
  rw [h.eq, ← hc]
  constructor <;> apply mul_lt_mul_of_pos_right _ (norm_pos_iff.mpr hx) <;>
    apply Real.exp_lt_exp.mpr <;> apply mul_lt_mul_of_pos_right _ hP
  · exact sub_lt_self _ hg
  · exact lt_add_of_pos_right _ hg

end

/-! ## Choosing the target -/

section
variable {W : Block}

lemma Self.rev (h : Self W) (x y : Side) : ⟪x, W y⟫ = ⟪y, W x⟫ := by
  rw [← h, real_inner_comm]

lemma SPD.inv (h : SPD W) : W.IsInvertible := by
  refine invertible_of_inj ((clm_inj _).mpr fun x hx => ?_) rfl
  by_contra hn
  have := h.pos _ hn
  rw [hx, inner_zero_right] at this
  exact lt_irrefl _ this

lemma SPD.nonneg (h : SPD W) (x : Side) : 0 ≤ ⟪x, W x⟫ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [inner_zero_left]
  · exact (h.pos _ hx).le

lemma SPD.sym_inv (h : SPD W) : Self W.inverse := by
  intro x y
  have he := h.sym (W.inverse x) (W.inverse y)
  rwa [h.inv.self_apply_inverse, h.inv.self_apply_inverse, eq_comm] at he

lemma SPD.smul (h : SPD W) {t : ℝ} (ht : 0 < t) : SPD (t • W) := by
  constructor
  · intro x y
    change ⟪t • W x, y⟫ = ⟪x, t • W y⟫
    rw [real_inner_smul_left, real_inner_smul_right, h.sym]
  · intro x hx
    change 0 < ⟪x, t • W x⟫
    rw [real_inner_smul_right]
    exact mul_pos ht (h.pos _ hx)

lemma SPD.margin (h : SPD W) : ∃ c, 0 < c ∧ Larger W c := by
  have hc : Continuous (fun x => ⟪x, W x⟫) := continuous_id.inner W.continuous
  obtain ⟨x, hx, hm⟩ := (isCompact_sphere 0 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  rw [mem_sphere_zero_iff_norm] at hx
  obtain ⟨c, hc, hc'⟩ := exists_between
    (h.pos x (by rintro rfl; rw [norm_zero] at hx; exact zero_ne_one hx))
  exact ⟨c, hc, fun _ hy => lt_of_lt_of_le hc' (hm (mem_sphere_zero_iff_norm.mpr hy))⟩

end

structure Aim (b Z : Block) (r : ℝ) : Prop where
  spd : SPD Z
  ratio : Ratio (backward b Z) r
  lt_one : r < 1

section
variable {b W Z : Block} {r : ℝ}

lemma backward_apply (b Z : Block) (x : Side) :
    backward b Z x = -b (Z.inverse x) := rfl

lemma forward_apply (b Z : Block) (x : Side) :
    forward b Z x = -Z.inverse (adj b x) := rfl

lemma Polar.aim (h : Polar b W) (hp : 0 < r) (hr : r < 1)
    (hz : Z = r⁻¹ • W) : Aim b Z r := by
  have hr' := inv_pos.mpr hp
  have hs : SPD Z := hz.symm ▸ h.spd.smul hr'
  refine ⟨hs, ⟨hp, fun x => ?_⟩, hr⟩
  obtain ⟨y, rfl⟩ := hs.inv.surjective x
  rw [backward_apply, hs.inv.inverse_apply_self, norm_neg, hz, ← h.norm_eq]
  change ‖W y‖ = r * ‖r⁻¹ • W y‖
  rw [norm_smul_of_nonneg hr'.le, mul_inv_cancel_left₀ hp.ne']

namespace Aim
variable (h : Aim b Z r)
include h

lemma ratio_forward : Ratio (forward b Z) r := by
  refine h.ratio.transpose fun x y => ?_
  rw [forward_apply, backward_apply, inner_neg_right, inner_neg_left, ← h.spd.sym_inv, adj_inner]

lemma factor : Factor b Z :=
  ⟨h.spd.inv, h.ratio_forward.inv, h.ratio.inv,
    lt_of_le_of_lt h.ratio_forward.norm h.lt_one, lt_of_le_of_lt h.ratio.norm h.lt_one⟩

lemma cross (x y : Side) :
    ⟪y, Z (forward b Z x)⟫ = -⟪x, b y⟫ := by
  rw [forward_apply, cmap_neg, h.spd.inv.self_apply_inverse, inner_neg_right, adj_inner,
    real_inner_comm x]

lemma target_inner (x y : Side) :
    ⟪x, target b Z y⟫ = ⟪x, Z y⟫ + ⟪forward b Z x, Z (forward b Z y)⟫ := by
  rw [h.spd.sym.rev (forward b Z x), h.cross]
  exact inner_sub_right ..

lemma spd_target : SPD (target b Z) := by
  constructor
  · intro x y
    rw [real_inner_comm, h.target_inner, h.target_inner, h.spd.sym.rev y,
      h.spd.sym.rev (forward b Z y)]
  · intro x hx
    rw [h.target_inner]
    exact add_pos_of_pos_of_nonneg (h.spd.pos x hx) (h.spd.nonneg _)

/-- The gap after accounting for the unmodified transfer form
`x ↦ ⟪x, (Z-C)x⟫` is a perfect square. -/
lemma square (x y : Side) :
    ⟪x, target b Z x⟫ - ⟪x, Z x⟫ + 2 * ⟪x, b y⟫ + ⟪y, Z y⟫ =
      ⟪y - forward b Z x, Z (y - forward b Z x)⟫ := by
  rw [h.target_inner, cmap_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    h.spd.sym.rev (forward b Z x) y, h.cross x y]
  ring

lemma tuning {H : Form} {P rate : ℝ} (hp : 0 < P) (hr : Real.exp (-rate*P) = r)
    (hb : B 0 H = b) (hd : D 0 H = target b Z) (hs : Saddle 0 H) :
    Tuning P rate H := by
  have hr' : Real.exp (rate * P) = r⁻¹ := by rw [← hr, neg_mul, Real.exp_neg, inv_inv]
  refine ⟨hs, ?_⟩
  rw [hb]
  refine ⟨Z, h.factor, hd, ?_, fun _ hg =>
    ⟨h.ratio_forward.pinched hr hg hp, h.ratio.inverse.pinched hr' hg hp⟩⟩
  rw [exponent, blocks, h.ratio.inverse.det, ← hr', Real.log_pow, Real.log_exp]
  norm_num

/-- Strictness after subtracting an additional negative diagonal
from the transfer form. -/
lemma strict :
    ∃ t : ℝ, ∀ x y, (x, y) ≠ (0, 0) →
      t * (‖y‖^2 - ‖x‖^2) < ⟪y - forward b Z x, Z (y - forward b Z x)⟫ := by
  obtain ⟨c, hc, hc'⟩ := h.spd.margin
  have hp := sub_pos.mpr h.lt_one
  have ht := mul_pos hc (sq_pos_of_pos hp)
  refine ⟨c * (1-r)^2, fun x y hxy => ?_⟩
  rcases lt_or_ge ‖y‖ ‖x‖ with hl | hl
  · apply lt_of_lt_of_le _ (h.spd.nonneg _)
    exact mul_neg_of_pos_of_neg ht (sub_neg.mpr (pow_lt_pow_left₀ hl (norm_nonneg _) (by decide)))
  · have hy : 0 < ‖y‖ := by
      refine lt_of_not_ge fun he => hxy ?_
      exact Prod.ext (norm_le_zero_iff.mp (hl.trans he)) (norm_le_zero_iff.mp he)
    have hn : (1-r) * ‖y‖ ≤ ‖y - forward b Z x‖ := by
      rw [sub_mul, one_mul]
      apply le_trans _ (norm_sub_norm_le _ _)
      rw [h.ratio_forward.eq]
      exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hl h.ratio.pos.le)
    have hz := mul_pos hp hy
    apply lt_of_le_of_lt _ (hc'.lt (norm_pos_iff.mp (lt_of_lt_of_le hz hn)))
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) ht.le)
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hn 2) hc.le

end Aim

namespace Polar
variable (h : Polar b W)
include h

lemma target_small (hp : 0 < r) (hr : r < 1)
    (hz : Z = r⁻¹ • W) (hb : ‖b‖ < r / 2) :
    ‖target b Z‖ < 1 := by
  have hw : ‖W‖ ≤ ‖b‖ := by
    exact W.opNorm_le_bound (norm_nonneg _) (fun x => (h.norm_eq x).le.trans (b.le_opNorm _))
  have hz' : ‖Z‖ < 1/2 := by
    rw [hz, norm_smul_of_nonneg (inv_pos.mpr hp).le, inv_mul_lt_iff₀ hp, mul_one_div]
    exact lt_of_le_of_lt hw hb
  have hb' := norm_mul_le_of_le hb.le (h.aim hp hr hz).factor.norm_forward.le
  apply lt_of_le_of_lt (norm_sub_le_of_le le_rfl hb')
  linarith only [hr, hz']

end Polar

end

/-! ## Applying lens design -/

def matrix : Block ≃L[ℝ] Mat 2 2 :=
  (plane.arrowCongr plane).trans (matCL 2 2).symm

lemma matrix_bil (T : Block) (x y : Side) :
    bil (matrix T) (plane x) (plane y) = ⟪x, T y⟫ := by
  have he : matCL 2 2 (matrix T) = (plane.arrowCongr plane) T :=
    (matCL 2 2).apply_symm_apply _
  change plane x ⬝ᵥ (matCL 2 2 (matrix T)) (plane y) = _
  rw [he]
  change plane x ⬝ᵥ plane (T (plane.symm (plane y))) = _
  rw [plane.symm_apply_apply, plane_dot]

def axisVec (i : Fin 2) := plane.symm (Pi.single i 1)

lemma axis_norm (i : Fin 2) : ‖axisVec i‖ = 1 := by
  exact (PiLp.norm_single 2 (fun _ : Fin 2 => ℝ) i 1).trans norm_one

lemma matrix_entry (T : Block) (i j : Fin 2) :
    matrix T i j = ⟪axisVec i, T (axisVec j)⟫ := by
  rw [← matrix_bil, axisVec, axisVec, plane.apply_symm_apply,
    plane.apply_symm_apply, bil_single]

lemma Self.matrix_sym {T : Block} (h : Self T) : (matrix T).IsSymm := by
  apply Matrix.ext
  intro i j
  rw [Matrix.transpose_apply, matrix_entry, matrix_entry, h.rev]

lemma SPD.matrix_pos {T : Block} (h : SPD T) : (matrix T).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · simpa [Matrix.IsHermitian] using h.sym.matrix_sym.eq
  intro v hv
  obtain ⟨x, rfl⟩ := plane.surjective v
  rw [star_trivial]
  change 0 < bil _ _ _
  rw [matrix_bil]
  exact h.pos x (fun e => hv (by rw [e, map_zero]))

section

variable {H : Form} {Λ P : ℝ} {T : Block}

lemma Sym.D_self (hs : Sym H) : Self (D 0 H) := by
  intro x y
  rw [real_inner_comm, D_inner, D_inner, hs (src 0 x), hs (dst x)]

lemma Strong.spd_diff (h : Strong Λ P H) (hs : Sym H)
    (ht : Self T) (hn : ‖T‖ < 1) : SPD (D 0 H - T) := by
  constructor
  · intro x y
    change ⟪D 0 H x - T x, y⟫ = ⟪x, D 0 H y - T y⟫
    rw [inner_sub_left, inner_sub_right, hs.D_self, ht]
  · intro x hx
    change 0 < ⟪x, D 0 H x - T x⟫
    rw [inner_sub_right, sub_pos]
    apply lt_of_le_of_lt _ (h.larger.lt hx)
    exact (inner_bound ..).trans (mul_le_mul_of_nonneg_right
      (hn.le.trans (by norm_num)) (sq_nonneg _))

lemma trace_bound (H : Form) (ht : SPD T) :
    (matrix (D 0 H - T)).trace ≤ 2 * ‖D 0 H‖ := by
  have he (i) : matrix (D 0 H - T) i i ≤ ‖D 0 H‖ := by
    rw [matrix_entry]
    change ⟪_, D 0 H (axisVec i) - T (axisVec i)⟫ ≤ _
    rw [inner_sub_right]
    apply le_trans (sub_le_self _ (ht.nonneg _))
    simpa [axis_norm] using inner_bound (D 0 H) (axisVec i)
  rw [Matrix.trace, Fin.sum_univ_two, two_mul]
  exact add_le_add (he _) (he _)

lemma input_along : input along = axis := by
  rw [along, input_apply, axis]
  exact tx_single_zero ..

lemma input_src (x : Side) : input (src 0 x) = tx 0 (plane x) := by
  rw [src_apply, zero_dotProduct, input_apply]

lemma input_dst (x : Side) : input (dst x) = 0 := by
  rw [dst_apply, input_apply]
  exact tx_zero_zero

variable {p : Profile}

/-- The lens implements the target on the axis. -/
lemma model_center (ht : Self T) (hs : Sym H)
    (hf : Profile.Focus p.slice (matrix (D 0 H - T))) :
    B 0 (model H p 0) = B 0 H ∧ D 0 (model H p 0) = T := by
  constructor
  · refine ContinuousLinearMap.ext fun y => ext_inner_left ℝ fun x => ?_
    rw [B_inner, B_inner, model_apply, input_dst, cmap_zero]
    exact add_zero _
  · refine ContinuousLinearMap.ext fun y => ext_inner_left ℝ fun x => ?_
    have he : model H p 0 (dst y) (dst x) = H (dst y) (dst x) := by
      rw [model_apply, input_dst, cmap_zero]
      exact add_zero _
    rw [D_inner, he, model_apply, input_src, input_src, hf.transverse, matrix_bil]
    change H _ _ + -⟪y, D 0 H x - T x⟫ + H _ _ = _
    rw [inner_sub_right, hs.D_self.rev y, D_inner, ht.rev y]
    abel

lemma Strong.model_axial (h : Strong Λ P H) (ht : SPD T)
    (hf : Profile.Focus p.slice (matrix (D 0 H - T))) (a : V 3) :
    model H p a along along < 0 := by
  rw [model_apply, input_along]
  have hb := (le_abs_self _).trans (((hf.bound a axis).trans hf.axial).trans (trace_bound H ht))
  linarith only [h.axial, hb, norm_nonneg (D 0 H)]

def energy (M : Form) (x y : Side) :=
  M (src 0 x + dst y) (src 0 x + dst y)

lemma model_lower (hf : Profile.Focus p.slice (matrix (D 0 H - T)))
    (a : V 3) (x y : Side) :
    energy H x y - ⟪x, (D 0 H - T : Block) x⟫ ≤ energy (model H p a) x y := by
  rw [energy, energy, model_apply, cmap_add input, input_src, input_dst, add_zero]
  have hl := (abs_le.mp (hf.bound a (tx 0 (plane x)))).1
  rw [neg_neg, hf.transverse, matrix_bil] at hl
  exact add_le_add le_rfl hl

lemma Sym.energy_eq (hs : Sym H) (x y : Side) :
    energy H x y = ⟪x, D 0 H x⟫ - ⟪x, C H x⟫ +
      2 * ⟪x, B 0 H y⟫ + ⟪y, C H y⟫ := by
  rw [D_inner, C_inner, add_sub_cancel_right, B_inner, C_inner, energy,
    form_add, cmap_add, cmap_add, hs (src 0 x) (dst y), two_mul, add_assoc]
  abel

def transfer (Z : Block) (H : Form) (t : ℝ) : Block := Z - C H - t • (1 : Block)

lemma transfer_inner (Z : Block) (H : Form) (t : ℝ) (x : Side) :
    ⟪x, transfer Z H t x⟫ = ⟪x, Z x⟫ - ⟪x, C H x⟫ - t * ‖x‖ ^ 2 := by
  change ⟪x, Z x - C H x - t • x⟫ = _
  rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]

variable {b Z : Block} {r : ℝ}

lemma Aim.strict_transfer (ha : Aim b Z r) (hs : Sym H) (hb : B 0 H = b)
    (ht : T = target b Z) :
    ∃ S : Block, ∀ x y, (x, y) ≠ (0, 0) →
      ⟪x, S x⟫ - ⟪y, S y⟫ < energy H x y - ⟪x, (D 0 H - T : Block) x⟫ := by
  obtain ⟨t, ht'⟩ := ha.strict
  refine ⟨transfer Z H t, fun x y hxy => ?_⟩
  have he := ht' x y hxy
  rw [← ha.square, ← ht] at he
  rw [transfer_inner, transfer_inner, hs.energy_eq, hb, sub_apply, inner_sub_right]
  linarith only [he]

lemma Strong.installed (h : Strong Λ P H) (hs : Sym H) (hp : 0 < P)
    (ha : Aim b Z r) (hb : B 0 H = b)
    (ht : T = target b Z) (hn : ‖T‖ < 1)
    {rate : ℝ} (hr : Real.exp (-rate*P) = r)
    (hf : Profile.Focus p.slice (matrix (D 0 H - T))) (hg : p.Good) :
    Installed P rate H p := by
  have hspd : SPD T := ht.symm ▸ ha.spd_target
  obtain ⟨S, hl⟩ := ha.strict_transfer hs hb ht
  have hall (a : V 3) : Spring S (model H p a) :=
    ⟨h.model_axial hspd hf a,
      fun x y hxy => lt_of_lt_of_le (hl x y hxy) (model_lower hf a x y)⟩
  have hm := model_center hspd.sym hs hf
  have hu := ha.tuning hp hr (hm.1.trans hb) (hm.2.trans ht) (hall 0).saddle
  refine ⟨hg, hf.critical, hu, S, ⟨?_, ?_⟩, hall⟩
  · linarith only [h.axial, norm_nonneg (D 0 H)]
  · intro x y hxy
    have hv := (h.spd_diff hs hspd.sym hn).nonneg x
    exact lt_of_lt_of_le (hl x y hxy) (sub_le_self _ hv)

end

/-! ## Dial family -/

open Set

def radius (P rate : ℝ) := Real.exp (-rate * P)

lemma continuous_radius (P : ℝ) : Continuous (radius P) :=
  Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)

def factorAt (P : ℝ) (W : Block) (rate : ℝ) := (radius P rate)⁻¹ • W

def tune (P : ℝ) (b W : Block) (rate : ℝ) := target b (factorAt P W rate)

lemma continuous_tune (P : ℝ) (b : Block) {W : Block} (hw : SPD W) :
    Continuous (tune P b W) := by
  have hp rate : 0 < radius P rate := Real.exp_pos _
  have hc : Continuous (factorAt P W) :=
    ((continuous_radius P).inv₀ (fun x => (hp x).ne')).smul continuous_const
  apply continuous_iff_continuousAt.mpr
  intro rate
  have hs : SPD (factorAt P W rate) := hw.smul (inv_pos.mpr (hp rate))
  exact (continuous_target b hs.inv).comp hc.continuousAt

section
variable {Λ P rate : ℝ} {H : Form}

lemma Strong.dial_room (h : Strong Λ P H) (hp : 0 < P)
    (hΛ : 0 < Λ) (hr : rate ∈ Icc Λ (2 * Λ)) :
    ∀ᶠ x in 𝓝 rate, radius P x < 1 ∧ ‖B 0 H‖ < radius P x / 2 := by
  have hl := hΛ.trans_le hr.1
  have hu : radius P rate < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hl) hp)
  have ht : ‖B 0 H‖ < radius P rate / 2 := by
    have he : -3 * Λ * P ≤ -rate * P := by
      exact mul_le_mul_of_nonneg_right (by linarith only [hΛ, hr.2]) hp.le
    apply lt_of_lt_of_le h.tiny
    rw [Real.exp_sub]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr he)
      (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp 10))
  have hc := (continuous_radius P).tendsto rate
  exact (hc.eventually (gt_mem_nhds hu)).and
    ((hc.div_const 2).eventually (lt_mem_nhds ht))

lemma Strong.tune_data (h : Strong Λ P H) (hp : 0 < P)
    (hΛ : 0 < Λ) (hr : rate ∈ Icc Λ (2 * Λ))
    {W : Block} (hw : Polar (B 0 H) W) :
    ∀ᶠ x in 𝓝 rate,
      Aim (B 0 H) (factorAt P W x) (radius P x) ∧ ‖tune P (B 0 H) W x‖ < 1 := by
  filter_upwards [h.dial_room hp hΛ hr] with x hx
  have hp : 0 < radius P x := Real.exp_pos _
  exact ⟨hw.aim hp hx.1 rfl, hw.target_small hp hx.1 rfl hx.2⟩

/-- Installing lenses on a neighborhood of the target rate. -/
public theorem Strong.lenses [Profile.ImpulseDesign]
    (h : Strong Λ P H) (hs : Sym H) (hi : Injective (B 0 H))
    (hp : 0 < P) (hΛ : 0 < Λ) (hr : rate ∈ Icc Λ (2 * Λ))
    {s : Set (V 3)} {w : V 3} (hu : rad w = 1) (hs' : w ∈ interior s) (ha : w 0 < 0) :
    ∃ lens : ℝ → Profile,
      (∀ᶠ x in 𝓝 rate, Installed P x H (lens x)) ∧
      ∃ I ∈ 𝓝 rate, Profile.Family lens I ∧ ∀ x ∈ I, (lens x).Support s := by
  obtain ⟨W, hw⟩ := polar hi
  let T := tune P (B 0 H) W
  have hd := h.tune_data hp hΛ hr hw
  have hspd : ∀ᶠ x in 𝓝 rate, SPD (D 0 H - T x) := by
    filter_upwards [hd] with x hx
    exact h.spd_diff hs hx.1.spd_target.sym hx.2
  let M x := matrix (D 0 H - T x)
  have hc : Continuous M :=
    matrix.continuous.comp (continuous_const.sub (continuous_tune P _ hw.spd))
  obtain ⟨p, t, ht, hf, hl⟩ := Profile.lens hu hs' ha
    (show (M rate).PosDef from hspd.self_of_nhds.matrix_pos)
  have he := hc.tendsto rate ht
  refine ⟨p ∘ M, ?_, _, he, hf.comp hc.continuousOn (fun _ h => h),
    fun _ h => (hl _ h).1⟩
  filter_upwards [hd, hspd, he] with x h1 h2 h3
  exact h.installed hs hp h1.1 rfl (show T x = _ from rfl) h1.2 rfl
    ((hl _ h3).2 h2.sym.matrix_sym) (hf.good _ h3)

end

/-! ## Robustness of the lens conclusions -/

/-- Basis existence with pinching and nearly prescribed exponent,
stable under changes in the angle and the Hessian. -/
public theorem Tuning.persist {P rate : ℝ} {H : Form} (h : Tuning P rate H)
    {gap : ℝ} (hg : 0 < gap) {I : Set ℝ} (hI : I ∈ 𝓝 (rate*P))
    {ι : Type*} {l : Filter ι} {p : ι → V 2} {M : ι → Form}
    (hp : Tendsto p l (𝓝 0)) (hm : Tendsto M l (𝓝 H)) :
    ∀ᶠ i in l, ∀ f d j, Jacobi f d (M i) j → d.2 = p i →
      ∃ k b, IsBasis f d k b ∧ Pinched rate gap P b ∧ exponent b ∈ I := by
  obtain ⟨Z, hf, hd, he, hpch⟩ := h.exact_blocks
  have he' : Hyperbolic (blocks (B 0 H) Z) :=
    contracting_blocks hf.inv_forward hf.inv_backward hf.norm_forward hf.norm_backward
  have hi := (he'.cd_exponent (n := 0)).continuousAt.tendsto
  rw [he] at hi
  have hu := inter_mem ((Pinched.isOpen _ _ _).mem_nhds (hpch gap hg)) (hi hI)
  have ht := tendsto_D hp hm
  rw [hd] at ht
  filter_upwards [hf.persist (tendsto_B hp hm) ht hu, h.saddle.eventually hp hm] with i hi hs
  rintro f d j hj hdp
  rw [← hdp] at hi hs
  obtain ⟨z, hz, hu, he⟩ := hi
  obtain ⟨k, hk⟩ := hj.basis hs rfl he hz
  exact ⟨k, _, hk, hu⟩

@[expose] public section

/-- Quantitative spring inequalities in the original norms. -/
structure Stiff (K : ℝ) (S : V 2 → ℝ) (H : Form) : Prop where
  norm : ‖H‖ ≤ K
  bound : ∀ x, |S x| ≤ K * ‖x‖^2
  axial : H along along ≤ -K⁻¹
  pos : ∀ x y : V 2,
    K⁻¹ * (‖x‖^2 + ‖y‖^2) + S x - S y ≤ H ((0, x), y) ((0, x), y)

def transferValue (S : Block) (x : V 2) := ⟪plane.symm x, S (plane.symm x)⟫

end

lemma transfer_smul (S : Block) (x : V 2) (r : ℝ) :
    transferValue S (r • x) = r^2 * transferValue S x := by
  rw [transferValue, plane.symm.map_smul, cmap_smul, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, ← sq, transferValue]

lemma eventually_quad {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]
    (F : X × Y → ℝ) (hc : Continuous F)
    (hs : ∀ (x : X) (y : Y) (r : ℝ), F (x, r • y) = r^2 * F (x, y))
    {x : X} (hx : ∀ y, y ≠ 0 → 0 < F (x, y)) :
    ∀ᶠ z in 𝓝 x, ∀ y, 0 ≤ F (z, y) := by
  have he : ∀ᶠ z in 𝓝 x, ∀ y ∈ Metric.sphere 0 1, 0 < F (z, y) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun y hy => ?_
    have hn : y ≠ 0 := by rintro rfl; simp at hy
    exact (hc.tendsto (x, y)).eventually (lt_mem_nhds (hx y hn))
  filter_upwards [he] with z hz
  intro y
  rcases eq_or_ne y 0 with rfl | hn
  · have := hs z 0 0
    rw [zero_smul, sq, zero_mul, zero_mul] at this
    exact this.ge
  · have hp := hz (‖y‖⁻¹ • y)
      (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hn))
    rw [hs] at hp
    exact (pos_of_mul_pos_right hp (sq_nonneg _)).le

lemma continuous_transfer (S : Block) : Continuous (transferValue S) :=
  plane.symm.continuous.inner (S.continuous.comp plane.symm.continuous)

lemma eventually_bound (S : Block) :
    ∀ᶠ K : ℝ in atTop, ∀ x, |transferValue S x| ≤ K * ‖x‖^2 := by
  let p := plane.symm.toContinuousLinearMap
  filter_upwards [eventually_ge_atTop (‖S‖ * ‖p‖^2)] with K hK
  intro x
  apply le_trans (abs_real_inner_le_norm (p x) (S (p x)))
  calc
    _ ≤ ‖p x‖ * (‖S‖ * ‖p x‖) :=
      mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)
    _ = ‖S‖ * ‖p x‖ ^ 2 := by rw [mul_left_comm, sq]
    _ ≤ ‖S‖ * (‖p‖ * ‖x‖)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (p.le_opNorm _) _) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hK (sq_nonneg _)

lemma sq_norm_smul (r : ℝ) (x : V 2) :
    ‖r • x‖^2 = r^2 * ‖x‖^2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

def horiz (v : V 2 × V 2) : Ends := ((0, v.1), v.2)

lemma horiz_smul (v : V 2 × V 2) (r : ℝ) : horiz (r • v) = r • horiz v :=
  Prod.ext (Prod.ext (mul_zero _).symm rfl) rfl

lemma horiz_plane (x y : Side) :
    horiz (plane x, plane y) = src 0 x + dst y := by
  simp [horiz, src_apply, dst_apply]

section
variable {S : Block} {H : Form}

def loss (S : Block) (t : ℝ) (H : Form) (v : V 2 × V 2) :=
  H (horiz v) (horiz v) -
    (t * (‖v.1‖^2 + ‖v.2‖^2) + transferValue S v.1 - transferValue S v.2)

lemma loss_smul (v : V 2 × V 2) (r t : ℝ) :
    loss S t H (r • v) = r^2 * loss S t H v := by
  simp only [loss, horiz_smul, cmap_smul, smul_apply, smul_eq_mul,
    Prod.smul_fst, Prod.smul_snd, transfer_smul, sq_norm_smul]
  rw [← mul_assoc, ← sq, ← mul_add, mul_left_comm t,
    ← mul_add, ← mul_sub, ← mul_sub]

lemma Spring.loss_pos (h : Spring S H) (v : V 2 × V 2) (hv : v ≠ 0) :
    0 < loss S 0 H v := by
  obtain ⟨u, w⟩ := v
  obtain ⟨x, rfl⟩ := plane.surjective u
  obtain ⟨y, rfl⟩ := plane.surjective w
  rw [loss, horiz_plane, zero_mul, zero_add, sub_pos]
  change transferValue S (plane x) - transferValue S (plane y) < _
  rw [transferValue, transferValue, plane.symm_apply_apply, plane.symm_apply_apply]
  apply h.pos
  intro he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact hv (by rw [map_zero]; rfl)

lemma continuous_loss (S : Block) :
    Continuous (fun p : (ℝ × Form) × (V 2 × V 2) => loss S p.1.1 p.1.2 p.2) := by
  have hc : Continuous horiz :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  exact ((continuous_fst.snd.clm_apply (hc.comp continuous_snd)).clm_apply
      (hc.comp continuous_snd)).sub
    (((continuous_fst.fst.mul ((continuous_snd.fst.norm.pow 2).add
      (continuous_snd.snd.norm.pow 2))).add
      ((continuous_transfer S).comp continuous_snd.fst)).sub
      ((continuous_transfer S).comp continuous_snd.snd))

lemma norm_form : Continuous (fun x : Form => ‖x‖) :=
  @continuous_norm Form (by infer_instance)

/-- Robustness in the Hessian and any sufficiently large bound. -/
public lemma Spring.stiff (h : Spring S H)
    {ι : Type*} {l : Filter ι} {K : ι → ℝ} {M : ι → Form}
    (hk : Tendsto K l atTop) (hm : Tendsto M l (𝓝 H)) :
    ∀ᶠ i in l, Stiff (K i) (transferValue S) (M i) := by
  have hl := eventually_quad _ (continuous_loss S)
    (fun _ y r => loss_smul y r _) (x := (0, H)) h.loss_pos
  have ht := tendsto_inv_atTop_zero.comp hk
  have hp := (ht.prodMk_nhds hm).eventually hl
  have ha := (tendsto_along hm).eventually_lt ht.neg (by rw [neg_zero]; exact h.axial)
  obtain ⟨c, hc⟩ := exists_gt ‖H‖
  have hn : Tendsto (fun i => ‖M i‖) l (𝓝 ‖H‖) :=
    (norm_form.tendsto H).comp hm
  filter_upwards [hp, ha, hk.eventually (eventually_bound S),
    hn.eventually (gt_mem_nhds hc), hk.eventually (eventually_ge_atTop c)]
    with i hi ha hb hn hc
  exact ⟨le_trans (le_of_lt hn) hc, hb, ha.le, fun x y => sub_nonneg.mp (hi (x, y))⟩

end

/-! ## Quantitative saddle

For any leg satisfying the stiffness inequalities, choose the
critical point of `L((u,x),x)-u` in a small ball. It is unique by
signed strong monotonicity. It exists if we have an approximate
solution, with a distance estimate.

This is our source of an exact scalar detuning test: ask whether
the critical **value** vanishes.

Existence: minimize the norm of the residual (diagonal gradient)
in a closed ball where the estimates hold. Its derivative is
positive definite after testing with the first coordinate sign
flipped, by Hessian symmetry and stiffness. Thus the map is
open and lower Lipschitz. So if we can produce an approximate
solution towards the middle, the minimum cannot be at the
boundary and must give a zero.
-/

open Bichar.Cut (Pos)
open Metric

lemma small_zero {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R K : ℝ}
    {f : E → F} (k : 0 < K) (localHome : ∀ z, ‖z‖ ≤ R → map f (𝓝 z) = 𝓝 (f z))
    (anti : ∀ y z, ‖y‖ ≤ R → ‖z‖ ≤ R → ‖y-z‖ ≤ K * ‖f y - f z‖)
    {a : E} (ha : ‖a‖ + 2*K*‖f a‖ < R) :
    ∃ z, ‖z‖ ≤ R ∧ f z = 0 := by
  have han : ‖a‖ ≤ R := by rarith [ha, k * norm_nonneg (f a)]
  have ham : a ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr han
  have hc : ContinuousOn f (closedBall 0 R) := by
    intro z hz
    have h : ContinuousAt f z := le_of_eq (localHome z (mem_closedBall_zero_iff.mp hz))
    exact h.continuousWithinAt
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_, ham⟩ hc.norm
  have hn := mem_closedBall_zero_iff.mp hz
  have hb : ‖f z‖ ≤ ‖f a‖ := hm ham
  have hi : ‖z‖ < R := by
    rarith [ha, anti z a hn han, k * norm_sub_le (f z) (f a), k * hb, norm_le_norm_sub_add z a]
  refine ⟨z, hn, ?_⟩
  have hsmall : ∀ᶠ v in 𝓝 (f z), ‖f z‖ ≤ ‖v‖ := by
    rw [← localHome z hn, eventually_map]
    filter_upwards [continuous_norm.continuousAt.eventually (ge_mem_nhds hi)]
      with x hx using hm (mem_closedBall_zero_iff.mpr hx)
  have ht : Tendsto (fun t : ℝ => t • f z) (𝓝[<] 1) (𝓝 (f z)) := by
    simpa only [id_eq, one_smul] using
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (1:ℝ)))).smul_const (f z)
  obtain ⟨t, ht1, ht2⟩ := (show (∀ᶠ t in (𝓝[<] (1:ℝ)), t ∈ Set.Ioo 0 1) from
    Ioo_mem_nhdsLT one_pos).and (ht.eventually hsmall) |>.exists
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht1.1] at ht2
  exact by_contra fun hw => by rarith [ht2, ht1.2 * norm_pos_iff.mpr hw]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → E →L[ℝ] ℝ} {K : ℝ}

lemma onto_dual (L : E →L[ℝ] E →L[ℝ] ℝ) (h : Injective L) :
    L.toLinearMap.range = ⊤ := by
  have d : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq]
    simp
  exact LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp h)

variable {R : ℝ} {df : E → E →L[ℝ] (E →L[ℝ] ℝ)}
  (k : 0 < K) (hf : ∀ z, ‖z‖ < R → HasStrictFDerivAt f (df z) z)
  (lower : ∀ v : E, ∃ w : E, ‖w‖ = ‖v‖ ∧ ∀ z, ‖z‖ < R →
    K⁻¹ * ‖v‖^2 ≤ df z v w)
include k hf lower

lemma open_of_lower (z : E) (hz : ‖z‖ < R) : map f (𝓝 z) = 𝓝 (f z) := by
  apply (hf z hz).map_nhds_eq_of_surj
  apply onto_dual
  rw [injective_iff_map_eq_zero]
  intro v he
  obtain ⟨w, _, h⟩ := lower v
  have a := h z hz
  rw [he, zero_apply] at a
  exact by_contra fun hv => (mul_pos (inv_pos.mpr k) (pow_pos (norm_pos_iff.mpr hv) _)).not_ge a

omit [FiniteDimensional ℝ E] in
lemma anti_of_lower (y z : E) (hy : ‖y‖ < R) (hz : ‖z‖ < R) :
    ‖y-z‖ ≤ K * ‖f y - f z‖ := by
  obtain ⟨w, hw, h⟩ := lower (y-z)
  have ym := mem_ball_zero_iff.mpr hy
  have zm := mem_ball_zero_iff.mpr hz
  let A := ContinuousLinearMap.apply ℝ ℝ w
  have diff : ∀ x ∈ ball 0 R, HasFDerivWithinAt (A ∘ f) (A.comp (df x)) (ball 0 R) x :=
    fun x hx => (A.hasFDerivAt.comp x
      (hf x (mem_ball_zero_iff.mp hx)).hasFDerivAt).hasFDerivWithinAt
  obtain ⟨x, hx, e⟩ := domain_mvt diff (convex_ball ..) zm ym
  change (f y - f z) w = df x (y-z) w at e
  have a := h x (mem_ball_zero_iff.mp ((convex_ball ..).segment_subset zm ym hx))
  rw [← e] at a
  have b := a.trans ((le_abs_self _).trans ((f y - f z).le_opNorm w))
  rw [hw, inv_mul_le_iff₀ k, ← mul_assoc, sq] at b
  rcases (norm_nonneg (y-z)).eq_or_lt with hn|hp
  · rw [← hn]; exact mul_nonneg k.le (norm_nonneg _)
  · exact le_of_mul_le_mul_right b hp

end

@[expose] public section

structure Cushioned (K R : ℝ) (L : Ends → ℝ) : Prop where
  pos : 0 < K
  radius : 0 < R
  cd : ∀ q, ‖q‖ < R → ContDiffAt ℝ 2 L q
  stiff : ∃ S, ∀ q, ‖q‖ < R → Stiff K S (form L q)

def stitch : Pos →L[ℝ] Ends :=
  (ContinuousLinearMap.id ℝ Pos).prod (ContinuousLinearMap.snd ..)

lemma stitch_apply (z : Pos) : stitch z = (z, z.2) := rfl

lemma norm_stitch (z : Pos) : ‖stitch z‖ = ‖z‖ :=
  max_eq_left (norm_snd_le z)

def gap (L : Ends → ℝ) (z : Pos) := L (stitch z) - z.1

def onDiagonal : (Ends →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Pos Ends ℝ).flip stitch

def residual (L : Ends → ℝ) (q : Ends) : Pos →L[ℝ] ℝ :=
  onDiagonal (fderiv ℝ L q) - ContinuousLinearMap.fst ..

lemma residual_apply (L : Ends → ℝ) (q : Ends) (z : Pos) :
    residual L q z = fderiv ℝ L q (stitch z) - z.1 := rfl

def foot (R : ℝ) (L : Ends → ℝ) : Pos :=
  Classical.epsilon fun z => ‖z‖ ≤ R/2 ∧ residual L (stitch z) = 0

structure Rest (R : ℝ) (L : Ends → ℝ) : Prop where
  small : ‖foot R L‖ ≤ R/2
  critical : residual L (stitch (foot R L)) = 0

end

variable {K R : ℝ} {L : Ends → ℝ}

public lemma return_iff {z : Pos} (hp : lu L (stitch z) ≠ 0) :
    gap L z = 0 ∧ residual L (stitch z) = 0 ↔
      land L (stitch z) = launch L (stitch z) ∧ lu L (stitch z) = 1 := by
  let q := stitch z
  constructor
  · rintro ⟨hg, hr⟩
    have hd (v : Pos) : fderiv ℝ L q (stitch v) = v.1 :=
      sub_eq_zero.mp (DFunLike.congr_fun hr v)
    have hu : lu L q = 1 := hd (1, 0)
    refine ⟨Prod.ext (Prod.ext (sub_eq_zero.mp hg) rfl) ?_, hu⟩
    have he (x : V 2) : (land L q).2 ⬝ᵥ x = (launch L q).2 ⬝ᵥ x := by
      have w := leg_formula (q := q) hp (stitch (0, x))
      rw [hd, hu, one_mul] at w
      exact sub_right_injective w
    funext i
    simpa using he (Pi.single i 1)
  · rintro ⟨he, hu⟩
    change land L q = launch L q at he
    change lu L q = 1 at hu
    refine ⟨sub_eq_zero.mpr (congrArg (fun d => d.1.1) he), ?_⟩
    refine ContinuousLinearMap.ext fun v => sub_eq_zero.mpr ?_
    have w := leg_formula (q := q) hp (stitch v)
    rw [he, hu, one_mul] at w
    exact sub_left_injective w

lemma signed_lower {S H} (k : 0 < K) (h : Stiff K S H)
    (sym : ∀ x y, H x y = H y x) (t : ℝ) (x : V 2) :
    K⁻¹ * ‖(t, x)‖^2 ≤ H (stitch (t, x)) (stitch (-t, x)) := by
  let a := stitch (0, x)
  let b := t • along
  have ha : K⁻¹ * (‖x‖^2 + ‖x‖^2) ≤ H a a := by
    have hi := h.pos x x
    rw [add_sub_cancel_right] at hi
    exact hi
  have hb : H b b ≤ -K⁻¹ * t^2 := by
    unfold b
    rw [cmap_smul, cmap_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    rarith [h.axial * sq_nonneg t]
  have sl : stitch (t, x) = a+b := by simp [a, b, stitch_apply, along]
  have sr : stitch (-t, x) = a-b := by simp [a, b, stitch_apply, along]
  rw [sl, sr, cmap_add, add_apply, cmap_sub, cmap_sub]
  change K⁻¹ * (max |t| ‖x‖)^2 ≤ _
  have kp := inv_pos.mpr k
  rcases le_total |t| ‖x‖ with hm|hm
  · rw [max_eq_right hm]
    rarith [ha, hb, sym a b, kp * sq_nonneg ‖x‖, kp * sq_nonneg t]
  · rw [max_eq_left hm, sq_abs]
    rarith [ha, hb, sym a b, kp * sq_nonneg ‖x‖]

namespace Cushioned

variable (h : Cushioned K R L)
include h

lemma cd' (q) (hq : ‖q‖ < R) : ContDiffAt ℝ 1 (fderiv ℝ L) q :=
  (h.cd q hq).fderiv_right (by decide)

def df (L : Ends → ℝ) (z : Pos) :=
  onDiagonal.comp ((form L (stitch z)).comp stitch)

lemma deriv (z) (hz : ‖z‖ < R) :
    HasStrictFDerivAt (residual L ∘ stitch) (df L z) z := by
  have hd := (h.cd' (stitch z) (by rwa [norm_stitch])).hasStrictFDerivAt (by decide)
  exact (onDiagonal.hasStrictFDerivAt.comp z
    (hd.comp z stitch.hasStrictFDerivAt)).sub_const _

lemma lower (v : Pos) : ∃ w : Pos, ‖w‖ = ‖v‖ ∧ ∀ z, ‖z‖ < R →
    K⁻¹ * ‖v‖^2 ≤ df L z v w := by
  obtain ⟨S, hS⟩ := h.stiff
  obtain ⟨t, x⟩ := v
  refine ⟨(-t, x), congrArg (max · ‖x‖) (abs_neg _), fun z hz => ?_⟩
  have hz' := (norm_stitch z).trans_lt hz
  exact signed_lower h.pos (hS _ hz') ((h.cd _ hz').isSymmSndFDerivAt (by simp)) t x

lemma anti (y z : Pos) (hy : ‖y‖ < R) (hz : ‖z‖ < R) :
    ‖y-z‖ ≤ K * ‖residual L (stitch y) - residual L (stitch z)‖ :=
  anti_of_lower h.pos h.deriv h.lower y z hy hz

public lemma rest {a : Pos} (ha : ‖a‖ + 2*K*‖residual L (stitch a)‖ < R/2) :
    Rest R L := by
  have h2 := half_lt_self h.radius
  have hex := small_zero h.pos
    (fun z hz => open_of_lower h.pos h.deriv h.lower z (hz.trans_lt h2))
    (fun y z hy hz => h.anti y z (hy.trans_lt h2) (hz.trans_lt h2)) (a := a) ha
  have e := Classical.epsilon_spec hex
  exact ⟨e.1, e.2⟩

public lemma error (hr : Rest R L) {a : Pos} (ha : ‖a‖ < R) :
    ‖foot R L - a‖ ≤ K * ‖residual L (stitch a)‖ := by
  have hx := h.anti _ _ ha (hr.small.trans_lt (half_lt_self h.radius))
  rwa [hr.critical, sub_zero, norm_sub_rev] at hx

public lemma gradient {p q} (hp : ‖p‖ < R) (hq : ‖q‖ < R) :
    ‖fderiv ℝ L q - fderiv ℝ L p‖ ≤ K * ‖q-p‖ := by
  obtain ⟨_, hs⟩ := h.stiff
  exact (convex_ball (0 : Ends) R).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hx => (h.cd' _ (mem_ball_zero_iff.mp hx)).differentiableAt (by decide))
    (fun _ hx => (hs _ (mem_ball_zero_iff.mp hx)).norm)
    (mem_ball_zero_iff.mpr hp) (mem_ball_zero_iff.mpr hq)

public lemma taylor {p q} (hp : ‖p‖ < R) (hq : ‖q‖ < R) :
    |L q - L p - fderiv ℝ L p (q-p)| ≤ K * ‖q-p‖^2 := by
  have pm := mem_ball_zero_iff.mpr hp
  have qm := mem_ball_zero_iff.mpr hq
  obtain ⟨z, hz, e⟩ := domain_mvt (fun _ hx =>
    ((h.cd _ (mem_ball_zero_iff.mp hx)).differentiableAt
      (by decide)).hasFDerivAt.hasFDerivWithinAt) (convex_ball ..) pm qm
  have gz := h.gradient hp (mem_ball_zero_iff.mp ((convex_ball ..).segment_subset pm qm hz))
  have b : dist z p ≤ dist q p := (convex_closedBall p (dist q p)).segment_subset
    (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl) hz
  rw [dist_eq_norm, dist_eq_norm] at b
  rw [e, sq, ← mul_assoc, ← sub_apply]
  apply le_trans ((fderiv ℝ L z - fderiv ℝ L p).le_opNorm _)
  exact mul_le_mul_of_nonneg_right
    (gz.trans (mul_le_mul_of_nonneg_left b h.pos.le)) (norm_nonneg _)

end Cushioned

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Hinge
