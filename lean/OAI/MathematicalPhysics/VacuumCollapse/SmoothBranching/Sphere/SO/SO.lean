module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Angular frames and centered stereographic coordinates

We encode fields on the unit sphere by components in moving oriented orthonormal frames
`g : SO`. The base point is `ang g`, and the frame `up g` carries tangent coordinates into
ambient space. For differential calculations we have explicit centered charts: moving off
center corresponds to right multiplication of g by a universal matrix `r ξ`. The differential
of the parametrization is `up (g * r ξ)` scaled by `c ξ`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

abbrev SO : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

namespace SO
open SmoothBranching.Extensions
open scoped RealArith

theorem val_mul (g h : SO) : (g * h).1 = g.1 * h.1 := rfl

theorem val_one : (1 : SO).1 = 1 := rfl

theorem val_inv (g : SO) : g⁻¹.1 = g.1ᵀ := rfl

theorem transpose_mul (g : SO) : g.1ᵀ * g.1 = 1 := g.2.1.1

theorem mul_transpose (g : SO) : g.1 * g.1ᵀ = 1 := g.2.1.2

theorem det (g : SO) : g.1.det = 1 := g.2.2

theorem dot (g : SO) (x y : V 3) :
    (g.1 *ᵥ x) ⬝ᵥ (g.1 *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_mul, one_mulVec]

theorem rad_mulVec (g : SO) (x : V 3) : rad (g.1 *ᵥ x) = rad x := by
  rw [rad, rad, dot]

theorem rad_col (g : SO) (i : Fin 3) : rad (g.1.col i) = 1 := by
  rw [← mulVec_single_one, rad_mulVec, rad_eq_one]
  simp

theorem norm_val_le (g : SO) : ‖g.1‖ ≤ 1 := by
  refine (Matrix.norm_le_iff zero_le_one).mpr (fun i j => ?_)
  exact (norm_le_pi_norm (g.1.col j) i).trans ((norm_le_rad _).trans_eq (rad_col g j))

instance : IsTopologicalGroup SO where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.matrix_transpose

instance : CompactSpace SO := by
  let S : Set (Mat 3 3) := specialOrthogonalGroup (Fin 3) ℝ
  change CompactSpace S
  rw [← isCompact_iff_compactSpace]
  refine (isCompact_closedBall 0 1).of_isClosed_subset ?_ (fun x hx => ?_)
  · have e : S = {x | xᵀ * x = 1} ∩ {x | x.det = 1} := by
      ext x
      change x ∈ specialOrthogonalGroup _ _ ↔ _
      rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
      rfl
    rw [e]
    exact (isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_val_le ⟨x, hx⟩

/-! ## Frames -/

def ang (g : SO) : V 3 := g.1.col 2

def up (g : SO) : Mat 3 2 := of fun i j => g.1 i j.castSucc

theorem rad_ang (g : SO) : rad (ang g) = 1 := rad_col g _

theorem dot_ang (g : SO) : ang g ⬝ᵥ ang g = 1 := rad_eq_one.mp (rad_ang _)

theorem ang_one : ang 1 = Pi.single 2 1 := by rw [ang, val_one, ← mulVec_single_one, one_mulVec]

theorem ang_mul (g h : SO) : ang (g * h) = g.1 *ᵥ ang h := rfl

theorem up_mul (g h : SO) : up (g * h) = g.1 * up h := rfl

theorem up_col (g : SO) (j : Fin 2) : (up g).col j = g.1.col j.castSucc := rfl

theorem mulVec_snoc (g : SO) (x : V 2) (a : ℝ) :
    g.1 *ᵥ Fin.snoc x a = up g *ᵥ x + a • ang g := by
  funext i
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [_root_.mul_comm _ a]
  rfl

theorem transpose_mulVec_last (g : SO) (x : V 3) :
    (g.1ᵀ *ᵥ x) (Fin.last 2) = ang g ⬝ᵥ x := rfl

theorem transpose_mulVec (g : SO) (x : V 3) :
    g.1ᵀ *ᵥ x = Fin.snoc ((up g)ᵀ *ᵥ x) (ang g ⬝ᵥ x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [transpose_mulVec_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]; rfl

theorem decomp (g : SO) (x : V 3) :
    up g *ᵥ ((up g)ᵀ *ᵥ x) + (ang g ⬝ᵥ x) • ang g = x := by
  rw [← mulVec_snoc, ← transpose_mulVec, mulVec_mulVec, mul_transpose, one_mulVec]

theorem up_mulVec (g : SO) (x : V 2) :
    up g *ᵥ x = g.1 *ᵥ Fin.snoc x 0 := by
  rw [mulVec_snoc, zero_smul, add_zero]

theorem transpose_mulVec_up (g : SO) (x : V 2) :
    g.1ᵀ *ᵥ (up g *ᵥ x) = Fin.snoc x 0 := by
  rw [up_mulVec, mulVec_mulVec, transpose_mul, one_mulVec]

theorem ang_dot_up (g : SO) (x : V 2) : ang g ⬝ᵥ (up g *ᵥ x) = 0 := by
  rw [← transpose_mulVec_last, transpose_mulVec_up, Fin.snoc_last]

theorem down_up (g : SO) (x : V 2) : (up g)ᵀ *ᵥ (up g *ᵥ x) = x := by
  funext i
  change (g.1ᵀ *ᵥ (up g *ᵥ x)) i.castSucc = _
  rw [transpose_mulVec_up, Fin.snoc_castSucc]

theorem down_mul_up (g : SO) : (up g)ᵀ * up g = 1 := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, down_up, one_mulVec]

theorem dot_up (g : SO) (x y : V 2) :
    (up g *ᵥ x) ⬝ᵥ (up g *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, down_up]

theorem rad_up (g : SO) (x : V 2) : rad (up g *ᵥ x) = rad x := by
  rw [rad, rad, dot_up]

theorem up_down (g : SO) {x : V 3} (hx : ang g ⬝ᵥ x = 0) : up g *ᵥ ((up g)ᵀ *ᵥ x) = x := by
  simpa only [hx, zero_smul, add_zero] using decomp g x

theorem down_ang (g : SO) : (up g)ᵀ *ᵥ ang g = 0 := by
  have h := decomp g (ang g)
  rw [dot_ang, one_smul, add_eq_right] at h
  rw [← down_up g ((up g)ᵀ *ᵥ ang g), h, mulVec_zero]

theorem transpose_mulVec_ang (g : SO) : g.1ᵀ *ᵥ ang g = ang 1 := by
  rw [← val_inv, ← ang_mul, inv_mul_cancel]

theorem continuous_ang : Continuous ang :=
  continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _

theorem continuous_up : Continuous up :=
  continuous_matrix fun _ _ => continuous_subtype_val.matrix_elem _ _

variable {k : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffAt_ang {f : E → SO} {x : E} (hf : ContDiffAt ℝ k (fun t => (f t).1) x) :
    ContDiffAt ℝ k (fun t => ang (f t)) x :=
  contDiffAt_pi.mpr fun _ => hf.matrix_elem _ _

theorem contDiffAt_up {f : E → SO} {x : E} (hf : ContDiffAt ℝ k (fun t => (f t).1) x) :
    ContDiffAt ℝ k (fun t => up (f t)) x :=
  contDiffAt_matrix.mpr fun _ _ => hf.matrix_elem _ _

/-! ## Centered stereo -/

def mirVec (y : V 2) : V 3 := Fin.snoc y 1

def mir (y : V 2) : Mat 3 3 :=
  1 - sph.factor y • vecMulVec (mirVec y) (mirVec y)

theorem factor_dot_mirVec (y : V 2) :
    sph.factor y * (mirVec y ⬝ᵥ mirVec y) = 2 := by
  rw [mirVec, sph.dot_snoc, one_mul, add_comm, sph.factor_mul]

theorem transpose_mir (y : V 2) : (mir y)ᵀ = mir y := by
  rw [mir, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

theorem mir_mulVec (y : V 2) (v : V 3) :
    mir y *ᵥ v = v - (sph.factor y * (mirVec y ⬝ᵥ v)) • mirVec y := by
  rw [mir, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    smul_smul]

theorem mir_mul_self (y : V 2) : mir y * mir y = 1 := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, mir_mulVec, mir_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    one_mulVec, sub_sub, ← add_smul]
  generalize mirVec y ⬝ᵥ Pi.single i 1 = t
  convert sub_zero _ using 2
  apply (smul_eq_zero.mpr ∘ Or.inl)
  rarith [factor_dot_mirVec y * (sph.factor y * t)]

theorem det_mir (y : V 2) : (mir y).det = -1 := by
  rw [mir, sub_eq_add_neg, ← neg_smul, ← smul_vecMulVec, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul, neg_mul,
    factor_dot_mirVec]
  norm_num

theorem contDiff_mirVec : ContDiff ℝ k mirVec := by
  refine contDiff_pi.mpr fun i => Fin.lastCases ?_ (fun j => ?_) i
  · simp only [mirVec, Fin.snoc_last]
    exact contDiff_const
  · simp only [mirVec, Fin.snoc_castSucc]
    exact contDiff_apply ..

theorem contDiff_mir : ContDiff ℝ k mir :=
  contDiff_const.sub ((sph.contDiff_factor k).smul <| contDiff_matrix.mpr fun i j =>
    (contDiff_pi.mp contDiff_mirVec i).mul (contDiff_pi.mp contDiff_mirVec j))

/-- Change of frame under moving off center. -/
def r (ξ : V 2) : SO := by
  let y := (2⁻¹ : ℝ) • ξ
  refine ⟨mir y * mir 0, ?_⟩
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, det_mul, det_mir, det_mir]
  rw [Matrix.transpose_mul, transpose_mir, transpose_mir, Matrix.mul_assoc,
    ← Matrix.mul_assoc (mir 0), mir_mul_self, Matrix.one_mul, mir_mul_self]
  exact ⟨rfl, by norm_num⟩

theorem val_r (ξ : V 2) : (r ξ).1 = mir ((2⁻¹ : ℝ) • ξ) * mir 0 := rfl

@[simp] theorem r_zero : r 0 = 1 := Subtype.ext (by rw [val_r, smul_zero, mir_mul_self, val_one])

private def half : V 2 →L[ℝ] V 2 := (2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (V 2)

theorem contDiff_r : ContDiff ℝ k (fun ξ => (r ξ).1) :=
  (contDiff_mir.comp half.contDiff).matrix_mul contDiff_const

theorem continuous_r : Continuous r :=
  continuous_induced_rng.mpr (contDiff_r (k := 1)).continuous

def param (g : SO) (ξ : V 2) : V 3 := ang (g * r ξ)

@[simp] theorem param_zero (g : SO) : param g 0 = ang g := by rw [param, r_zero, mul_one]

theorem ang_r (ξ : V 2) :
    ang (r ξ) = sph.param true ((2⁻¹ : ℝ) • ξ) := by
  have hz : (Pi.single 2 1 : V 3) = mirVec 0 := by ext i; fin_cases i <;> rfl
  have h : mir 0 *ᵥ mirVec 0 = -mirVec 0 := by
    rw [mir_mulVec, factor_dot_mirVec, two_smul, ← sub_sub, sub_self, zero_sub]
  rw [ang, ← mulVec_single_one, val_r, ← mulVec_mulVec, hz, h, mulVec_neg, mir_mulVec,
    mirVec, mirVec, sph.dot_snoc, dotProduct_zero, zero_add, one_mul, mul_one, neg_sub]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_last, Fin.snoc_last,
      sph.param_last, show sph.sign true = 1 from rfl, one_mul, mul_one]
  · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, Fin.snoc_castSucc,
      Pi.zero_apply, sub_zero, sph.param_castSucc]

theorem param_eq (g : SO) (ξ : V 2) :
    param g ξ = g.1 *ᵥ sph.param true ((2⁻¹ : ℝ) • ξ) := by rw [param, ang_mul, ang_r]

theorem contDiff_param (g : SO) : ContDiff ℝ k (param g) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_ang (contDiff_const.matrix_mul contDiff_r).contDiffAt

/-- Length scaling in centered stereographic coordinates. -/
def c (ξ : V 2) : ℝ := sph.factor ((2⁻¹ : ℝ) • ξ) / 2

theorem c_pos (ξ : V 2) : 0 < c ξ := half_pos (sph.factor_pos _)

theorem c_eq (ξ : V 2) : c ξ = (1 + (ξ ⬝ᵥ ξ) / 4)⁻¹ := by
  rw [c, sph.factor, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring_nf

@[simp] theorem c_zero : c 0 = 1 := by simp [c_eq]

theorem contDiff_c : ContDiff ℝ k c :=
  ((sph.contDiff_factor k).comp half.contDiff).div_const _

private theorem stereo_diff (y v : V 2) :
    fderiv ℝ (sph.param true) y v =
      sph.factor y • (mir y *ᵥ Fin.snoc v 0) := by
  rw [sph.fderiv_param, mir_mulVec, mirVec, sph.dot_snoc, mul_zero, add_zero,
    smul_sub, smul_smul, ← _root_.mul_assoc, ← sq]
  rfl

theorem up_r (ξ v : V 2) :
    up (r ξ) *ᵥ v = mir ((2⁻¹ : ℝ) • ξ) *ᵥ Fin.snoc v 0 := by
  rw [up_mulVec, val_r, ← mulVec_mulVec, mir_mulVec 0, mirVec,
    sph.dot_snoc, zero_dotProduct, mul_zero, add_zero, mul_zero, zero_smul, sub_zero]

theorem fderiv_param (g : SO) (ξ v : V 2) :
    fderiv ℝ (param g) ξ v = c ξ • (up (g * r ξ) *ᵥ v) := by
  let L := matCL 3 3 g.1
  let p := sph.param (n := 2) true
  have hp : DifferentiableAt ℝ p (half ξ) :=
    (sph.contDiff_param true 1).differentiable one_ne_zero _
  have e : param g = L ∘ (p ∘ half) := funext (param_eq g)
  rw [e, fderiv_comp ξ L.differentiableAt (hp.comp ξ half.differentiableAt),
    fderiv_comp ξ hp half.differentiableAt, L.fderiv, half.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    show half v = (2⁻¹ : ℝ) • v from rfl, map_smul, stereo_diff, smul_smul, map_smul,
    up_mul, ← mulVec_mulVec, up_r, c, div_eq_inv_mul]
  rfl

theorem fderiv_c (ξ v : V 2) :
    fderiv ℝ c ξ v = -(c ξ ^ 2 / 2) * (ξ ⬝ᵥ v) := by
  have hp := sph.differentiableAt_factor (half ξ)
  have e : c = fun ξ => 2⁻¹ * (sph.factor ∘ half) ξ :=
    funext fun _ => div_eq_inv_mul _ _
  rw [e, fderiv_const_mul (hp.comp ξ half.differentiableAt),
    fderiv_comp ξ hp half.differentiableAt, half.fderiv,
    _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, sph.fderiv_factor,
    show half v = (2⁻¹ : ℝ) • v from rfl]
  simp only [Function.comp_apply]
  rw [show half ξ = (2⁻¹ : ℝ) • ξ from rfl, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul]
  rarith

def proj (g : SO) (x : V 3) : V 2 := (2 : ℝ) • sph.proj true (g.1ᵀ *ᵥ x)

theorem proj_param (g : SO) (ξ : V 2) : proj g (param g ξ) = ξ := by
  rw [proj, param_eq, mulVec_mulVec, transpose_mul, one_mulVec, sph.proj_param,
    smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]

private theorem denom_proj (g : SO) (x : V 3) :
    sph.denom true (g.1ᵀ *ᵥ x) = 1 + ang g ⬝ᵥ x := by
  rw [sph.denom, transpose_mulVec_last, show sph.sign true = 1 from rfl, one_mul]

theorem dot_ang_param (g : SO) (ξ : V 2) :
    ang g ⬝ᵥ param g ξ = 2 * c ξ - 1 := by
  rw [← add_right_inj (a := 1), ← denom_proj, param_eq, mulVec_mulVec, transpose_mul,
    one_mulVec, sph.denom_param, c]
  rarith

theorem one_add_dot_ang_param_pos (g : SO) (ξ : V 2) :
    0 < 1 + ang g ⬝ᵥ param g ξ := by rw [dot_ang_param]; rarith [c_pos ξ]

theorem param_proj (g : SO) {x : V 3} (hx : rad x = 1) (hd : 1 + ang g ⬝ᵥ x ≠ 0) :
    param g (proj g x) = x := by
  have h : rad (g.1ᵀ *ᵥ x) = 1 := by rw [← val_inv, rad_mulVec, hx]
  rw [param_eq, proj, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul,
    sph.param_proj true (rad_eq_one.mp h) (by rwa [denom_proj]),
    mulVec_mulVec, mul_transpose, one_mulVec]

theorem contDiffAt_proj (g : SO) {x : V 3} (hd : 1 + ang g ⬝ᵥ x ≠ 0) :
    ContDiffAt ℝ k (proj g) x := by
  have h := sph.contDiffAt_proj true k (show sph.denom true (g.1ᵀ *ᵥ x) ≠ 0 by rwa [denom_proj])
  have hc : ContDiffAt ℝ k (fun _ => (2 : ℝ)) x := contDiffAt_const
  exact hc.smul (h.comp x (matCL 3 3 g.1ᵀ).contDiff.contDiffAt)

def south : SO := by
  refine ⟨diagonal ![1,-1,-1], ?_⟩
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, det_diagonal,
    diagonal_transpose, diagonal_mul_diagonal]
  constructor
  · rw [← diagonal_one]; congr 1; ext i; fin_cases i <;> norm_num
  · rw [Fin.prod_univ_three]
    change (1 : ℝ) * -1 * -1 = 1
    norm_num

theorem ang_south : ang south = -ang 1 := by
  rw [ang_one]
  funext i
  change diagonal ![1,-1,-1] i 2 = -(Pi.single (M := fun _ : Fin 3 => ℝ) 2 1 i)
  fin_cases i <;> simp

theorem exists_ang {x : V 3} (hx : rad x = 1) : ∃ g : SO, ang g = x := by
  by_cases h : 1 + ang 1 ⬝ᵥ x = 0
  · have h' : 1 + ang south ⬝ᵥ x ≠ 0 := by
      rw [ang_south, neg_dotProduct]
      intro he
      rarith [h, he]
    exact ⟨south * r (proj south x), param_proj south hx h'⟩
  · exact ⟨1 * r (proj 1 x), param_proj 1 hx h⟩

end SO

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
