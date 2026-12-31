module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EllTransportCov
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Basin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectExteriorEllTransportVolterra
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Meridian transport

Near the equator use vertical coordinate `z` and centered radial
coordinate `s = r² - 11.5`. Each such pair represents a time-and-rotation
orbit; `base` parametrizes its intersection with the meridian at zero
time and zero longitude. Extend smoothly outside a large enough
rectangle by clipping the coordinates.

We restrict the possible stresses to a four-dimensional ansatz
`patch`. Its coefficients depend only on (s,z); symmetry imposes
evenness in z. Divergence reduces to a vertical derivative on three
of them plus an order-zero term. The Christoffel tt vector provides the
fourth direction, provided it is transverse to constant-radius
hypersurfaces.

With this ansatz solve the divergence equation for a source with
support near the equator. Vertical ODE uniqueness implies symmetry,
hence one can view the solution as integrating from above or from
below, and it enjoys sharp support properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Meridian

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ax Cal EE.Spot Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section Orbit
open Real

private def surplus (x : ℝ) := x * smoothTransition (x / 0.2)
private def clip (m x : ℝ) := x - surplus (x - m) + surplus (-x - m)

private lemma clip_neg (m x : ℝ) : clip m (-x) = -clip m x := by
  simp only [clip, neg_neg]
  abel

private lemma clip_cd (m) : ContDiff ℝ ∞ (clip m) := by
  unfold clip surplus
  fun_prop

private lemma surplus_zero {x} (h : x ≤ 0) : surplus x = 0 := by
  rw [surplus, smoothTransition.zero_iff_nonpos.mpr
    (div_nonpos_of_nonpos_of_nonneg h (by norm_num)), mul_zero]

private lemma surplus_pos {x} (h : 0 ≤ x) : x - surplus x ∈ Set.Icc 0 0.2 := by
  rw [surplus]
  refine ⟨sub_nonneg.mpr (mul_le_of_le_one_right h (smoothTransition.le_one _)), ?_⟩
  rcases le_total x 0.2 with h' | h'
  · exact (sub_le_self x (mul_nonneg h (smoothTransition.nonneg _))).trans h'
  · rw [smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr h'), mul_one, sub_self]
    norm_num

private lemma clip_eq {x m} (h : |x| ≤ m) : clip m x = x := by
  rw [clip, surplus_zero (sub_nonpos.mpr ((le_abs_self x).trans h)),
    surplus_zero (sub_nonpos.mpr ((neg_le_abs x).trans h)), sub_zero, add_zero]

private lemma clip_large_pos {x m} (hm : 0 ≤ m) (h : m ≤ x) :
    |clip m x| ∈ Set.Icc m (m + 0.2) := by
  have hx : -x ≤ m := (neg_nonpos.mpr (hm.trans h)).trans hm
  rw [clip, surplus_zero (sub_nonpos.mpr hx), add_zero]
  obtain ⟨lo, hi⟩ := surplus_pos (sub_nonneg.mpr h)
  rw [sub_right_comm] at lo hi
  have h₁ := sub_nonneg.mp lo
  rw [abs_of_nonneg (hm.trans h₁)]
  exact ⟨h₁, sub_le_iff_le_add'.mp hi⟩

private lemma clip_large {x m} (hm : 0 ≤ m) (h : m ≤ |x|) :
    |clip m x| ∈ Set.Icc m (m + 0.2) := by
  rcases le_abs.mp h with h | h
  · exact clip_large_pos hm h
  · rw [← abs_neg, ← clip_neg]
    exact clip_large_pos hm h

private lemma clip_bound {m} (hm : 0 ≤ m) (x) : |clip m x| ≤ m + 0.2 := by
  rcases le_total m |x| with h | h
  · exact (clip_large hm h).2
  · rw [clip_eq h]; linarith

abbrev Coord := ℝ × ℝ

def proj (x : V 4) : Coord := (srad x ^ 2 - 11.5, x 3)

@[no_expose] def base (p : Coord) : V 4 :=
  vec4 0 (√(11.5 + clip 5 p.1 - clip 1 p.2 ^ 2)) 0 (clip 1 p.2)

def rect : Set Coord := {p | |p.1| ≤ 5 ∧ |p.2| ≤ 1}
def core : Set Coord := {p | |p.1| ≤ 4.9 ∧ |p.2| ≤ 0.8}
def box : Set (V 4) := proj ⁻¹' core

variable {p : Coord} {x : V 4}

theorem proj_cd : ContDiff ℝ ∞ proj := by
  unfold proj; simp only [srad_sq]; fun_prop

theorem proj_shift (t : ℝ) (x : V 4) : proj (shiftT t x) = proj x := by
  rw [proj, proj, srad_shiftT]; rfl

theorem proj_rot (z : ℝ) (x : V 4) : proj (rot z x) = proj x := by
  rw [proj, proj, srad_rot]; rfl

theorem proj_rev (x : V 4) : proj (rev x) = ((proj x).1, -(proj x).2) := by
  rw [proj, srad_rev]; rfl

private lemma radicand (p : Coord) : 0 < 11.5 + clip 5 p.1 - clip 1 p.2 ^ 2 := by
  have lo := (abs_le.mp (clip_bound (show (0 : ℝ) ≤ 5 by norm_num) p.1)).1
  have hi := sq_le_sq' (abs_le.mp (clip_bound zero_le_one p.2)).1
    (abs_le.mp (clip_bound zero_le_one p.2)).2
  linarith

theorem base_cd : ContDiff ℝ ∞ base :=
  have z := (clip_cd 1).comp (contDiff_snd (E := ℝ))
  have r := (contDiff_const (c := (11.5 : ℝ))).add ((clip_cd 5).comp contDiff_fst)
  contDiff_vec4 contDiff_const ((r.sub (z.pow 2)).sqrt (fun p => (radicand p).ne'))
    contDiff_const z

private theorem forward (p) : proj (base p) = (clip 5 p.1, clip 1 p.2) := by
  rw [proj, srad_sq, base, vec4_1, sq_sqrt (radicand p).le, vec4_2, vec4_3]
  congr 1
  ring

theorem proj_base (hp : p ∈ rect) : proj (base p) = p := by
  rw [forward, clip_eq hp.1, clip_eq hp.2]

theorem pos (p) : 0 < base p 1 := sqrt_pos.2 (radicand p)

theorem base_rev (s z : ℝ) : base (s, -z) = rev (base (s, z)) := by
  simp [base, rev, clip_neg]

theorem core_rect : core ⊆ rect := fun _ hp =>
  ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩

private theorem ann_of_proj (hx : |(proj x).1| ≤ 5.2) : x ∈ sourceAnn := by
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  dsimp only [proj] at lo hi
  change srad x ∈ Set.Icc 2.5 4.1
  rw [le_sub_iff_add_le] at lo
  rw [sub_le_iff_le_add] at hi
  exact ⟨le_of_sq_le_sq (le_trans (by norm_num) lo) (srad_nonneg _),
    le_of_sq_le_sq (hi.trans (by norm_num)) (by norm_num)⟩

theorem ann (p) : base p ∈ sourceAnn := by
  apply ann_of_proj
  rw [forward]
  exact (clip_bound (by norm_num) _).trans (by norm_num)

theorem box_ann : box ⊆ sourceAnn := fun _ hx =>
  ann_of_proj (hx.1.trans (by norm_num))

theorem base_box (h : base p ∈ box) : p ∈ core := by
  change proj (base p) ∈ core at h
  have hr : p ∈ rect := by
    rw [forward] at h
    constructor
    · by_contra! l
      exact (clip_large (by norm_num) l.le).1.not_gt (h.1.trans_lt (by norm_num))
    · by_contra! l
      exact (clip_large (by norm_num) l.le).1.not_gt (h.2.trans_lt (by norm_num))
  rwa [proj_base hr] at h

theorem closed_box : IsClosed box :=
  ((isClosed_le continuous_fst.abs continuous_const).inter
    (isClosed_le continuous_snd.abs continuous_const)).preimage proj_cd.continuous

theorem terminal_box {D} (h : Terminal D) : D ⊆ box := by
  intro x hx
  refine ⟨?_, (h.low x hx).trans (by norm_num)⟩
  have lo := pow_le_pow_left₀ (by norm_num) (h.radial _ hx).1 2
  have hi := pow_le_pow_left₀ (srad_nonneg _) (h.radial _ hx).2 2
  dsimp only [proj]
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  exact ⟨le_trans (by norm_num) lo, hi.trans (by norm_num)⟩

theorem same_radius {y : V 4} (h : (proj x).1 = (proj y).1) :
    srad x = srad y :=
  (sq_eq_sq₀ (srad_nonneg _) (srad_nonneg _)).mp (sub_left_inj.mp h)

theorem orbit (hx : proj x ∈ rect) :
    ∃ t u : ℝ, shiftT t (rot u (base (proj x))) = x := by
  let z := Complex.mk (x 1) (x 2)
  use x 0, z.arg
  have e : base (proj x) = vec4 0 ‖z‖ 0 (x 3) := by
    rw [base, clip_eq hx.1, clip_eq hx.2]
    dsimp only [proj]
    rw [show 11.5 + (srad x ^ 2 - 11.5) - x 3 ^ 2 = ‖z‖ ^ 2 by
          rw [srad_sq, Complex.sq_norm, Complex.normSq_mk]; ring,
        sqrt_sq (norm_nonneg _)]
  rw [e, shiftT_eq_add_smul]
  apply ext4 <;>
    simp [rot, dt, mul_comm _ ‖z‖, Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg] <;> rfl

end Orbit

open Matrix (vecMulVec)

/-- Coefficients: one scalar and a triple with vertical derivatives. -/
abbrev Coeff := ℝ × V 3

def tt : Mat 4 4 := vecMulVec dt dt

/-- Vertical field, polynomial even off-region. -/
def up (x : V 4) : V 4 :=
  vec4 0 (-x 3 * x 1) (-x 3 * x 2) (cylrad x ^ 2)

/-- Combination of three tangent fields. -/
def tangent (x : V 4) : V 3 →L[ℝ] V 4 := LinearMap.toContinuousLinearMap {
  toFun := fun v => v 0 • dt + v 1 • axis x + v 2 • up x
  map_add' := by
    intro _ _
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' := by
    intro _ _
    simp only [Pi.smul_apply, smul_add, smul_eq_mul, mul_smul, RingHom.id_apply]
}

/-- Matrix ansatz. -/
def patch (x : V 4) : Coeff →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => p.1 • tt + (vecMulVec (up x) (tangent x p.2) +
      vecMulVec (tangent x p.2) (up x))
    map_add' := by
      intro _ _
      simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add,
        Matrix.vecMulVec_add, Matrix.add_vecMulVec]
      abel
    map_smul' := by
      intro _ _
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, mul_smul, RingHom.id_apply,
        smul_add, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec]
  }

lemma tangent_apply (x : V 4) (v : V 3) :
    tangent x v = v 0 • dt + v 1 • axis x + v 2 • up x := rfl

lemma patch_apply (x) (c : Coeff) :
    patch x c = c.1 • tt + (vecMulVec (up x) (tangent x c.2) +
      vecMulVec (tangent x c.2) (up x)) := rfl

theorem patch_cd : ContDiff ℝ ∞ patch := by
  refine contDiff_clm_apply_iff.mpr fun c => ?_
  have u : ContDiff ℝ ∞ up := by
    unfold up
    simp only [cylrad_sq]
    apply contDiff_vec4 <;> fun_prop
  have v : ContDiff ℝ ∞ (fun x => tangent x c.2) := by
    simp only [tangent_apply]
    exact (contDiff_const.add ((contDiff_const (c := c.2 1)).smul contDiff_axis)).add
      ((contDiff_const (c := c.2 2)).smul u)
  simp only [patch_apply]
  apply contDiff_const.add
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    ((contDiff_pi.mp u i).mul (contDiff_pi.mp v j)).add
      ((contDiff_pi.mp v i).mul (contDiff_pi.mp u j))

lemma patch_shift (x : V 4) (t : ℝ) : patch (shiftT t x) = patch x := by
  have hu : up (shiftT t x) = up x := by rw [up, cylrad_shiftT]; rfl
  have ha : axis (shiftT t x) = axis x := rfl
  exact ContinuousLinearMap.ext fun c => by
    simp only [patch_apply, tangent_apply, hu, ha]

lemma patch_symm (x : V 4) (c : Coeff) : (patch x c).IsSymm := by
  simp only [patch_apply, tt, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec]
  congr 1
  exact add_comm ..

lemma patch_rot (x : V 4) (z : ℝ) (c : Coeff) :
    patch (rot z x) c = rotM z * patch x c * (rotM z)ᵀ := by
  have d : rotM z *ᵥ dt = dt := by
    rw [rotM_mulVec]; apply ext4 <;> simp [rot, dt]
  have u : rotM z *ᵥ up x = up (rot z x) := by
    rw [rotM_mulVec, up, up, cylrad_rot]
    apply ext4 <;> simp [rot] <;> ring
  have a : rotM z *ᵥ axis x = axis (rot z x) := by
    rw [rotM_mulVec]
    apply ext4 <;> simp [axis, rot] <;> ring
  simp only [patch_apply, tt, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, tangent_apply,
    Matrix.mulVec_add, Matrix.mulVec_smul, d, u, a]

lemma patch_rev (x : V 4) (c : Coeff) :
    patch (rev x) c = revM * patch x c * revMᵀ := by
  have d : revM *ᵥ dt = -dt := by
    rw [revM_mulVec]; apply ext4 <;> simp [rev, dt]
  have u : revM *ᵥ up x = -up (rev x) := by
    rw [revM_mulVec, up, up, cylrad_rev]
    apply ext4 <;> simp [rev]
  have a : revM *ᵥ axis x = -axis (rev x) := by
    rw [revM_mulVec]
    apply ext4 <;> simp [axis, rev]
  simp only [patch_apply, tt, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, tangent_apply,
    Matrix.mulVec_add, Matrix.mulVec_smul, d, u, a, smul_neg, ← neg_add]
  simp only [Matrix.neg_vecMulVec, Matrix.vecMulVec_neg, neg_neg]

/-- Normal covector to constant-radius hypersurfaces (not normalized). -/
def normal (x : V 4) : V 4 := vec4 0 (x 1) (x 2) (x 3)

lemma normal_patch (x : V 4) (c : Coeff) : normal x ᵥ* patch x c = 0 := by
  have d : normal x ⬝ᵥ dt = 0 := by rw [dotProduct_comm, dt_dotProduct]; rfl
  have u : normal x ⬝ᵥ up x = 0 := by
    simp only [dotProduct, Fin.sum_univ_four, normal, up, cylrad_sq,
      vec4_0, vec4_1, vec4_2, vec4_3]
    ring
  have a : normal x ⬝ᵥ axis x = 0 := by
    simp [dotProduct, Fin.sum_univ_four, normal, axis]; ring
  simp only [patch_apply, tt, tangent_apply, Matrix.vecMul_add, Matrix.vecMul_smul,
    Matrix.vecMul_vecMulVec, dotProduct_add, dotProduct_smul, d, a, u,
    smul_zero, add_zero, zero_smul]

def last : Mat 4 4 →L[ℝ] V 4 := LinearMap.toContinuousLinearMap {
  toFun := fun S => S 3
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
}

/-- Vectors multiplying vertical derivatives. -/
def band (x : V 4) : V 3 →L[ℝ] V 4 :=
  last ∘L patch x ∘L ContinuousLinearMap.inr ℝ ℝ (V 3)

lemma patch_fst (x : V 4) (a : ℝ) : patch x (a, 0) = a • tt := by
  simp [patch_apply]

lemma last_patch (x : V 4) (c : Coeff) : last (patch x c) = band x c.2 := by
  have h : last tt = 0 := by
    funext i
    change dt 3 * _ = 0
    exact zero_mul _
  conv_lhs => rw [show c = (c.1, 0) + (0, c.2) by simp]
  rw [map_add, map_add, patch_fst, map_smul, h, smul_zero, zero_add]
  rfl

lemma band_normal (x : V 4) (v : V 3) : normal x ⬝ᵥ band x v = 0 := by
  have e := normal_patch x (0, v)
  rw [← (patch_symm x (0, v)).eq] at e
  exact congrFun e 3

lemma band_rev (x : V 4) (v : V 3) : band (rev x) (-v) = revM *ᵥ band x v := by
  rw [map_neg]
  change -patch (rev x) (0, v) 3 = revM *ᵥ patch x (0, v) 3
  rw [patch_rev]
  funext j
  simp [revM]
  rw [Matrix.mulVec_diagonal, mul_comm]

lemma band_kernel {x : V 4} (hx : 0 < x 1) (hz : x 2 = 0)
    {v : V 3} (h : band x v = 0) : v = 0 := by
  have eq (i : Fin 4) :
      up x 3 * tangent x v i + tangent x v 3 * up x i = 0 := by
    change patch x (0, v) 3 = 0 at h
    rw [patch_apply] at h
    simpa only [zero_smul, zero_add] using! congrFun h i
  have pos : 0 < cylrad x ^ 2 := by rw [cylrad_sq]; positivity
  have top : tangent x v 3 = 0 := by
    apply (mul_eq_zero.mp (show up x 3 * tangent x v 3 = 0 by linarith [eq 3])).resolve_left
    exact pos.ne'
  have u (i) : tangent x v i = 0 :=
    (mul_eq_zero.mp (by simpa only [top, zero_mul, add_zero] using! eq i)).resolve_left pos.ne'
  have h₀ := u 0
  have h₂ := u 2
  simp [tangent_apply, dt, axis, up, hz, pos.ne', hx.ne'] at top h₀ h₂
  exact vecExt3 h₀ h₂ top

private lemma proj_deriv (x : V 4) (i : Fin 4) :
    fderiv ℝ proj x (Pi.single i 1) =
      normal x i • (2, (0 : ℝ)) + (if i = 3 then (1 : ℝ) else 0) • ((0 : ℝ), (1 : ℝ)) := by
  have h := fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).hasFDerivAt
    (x := x)
  unfold proj; simp only [srad_sq]; simp only [pow_two]
  erw [((((h 1).mul (h 1) |>.add ((h 2).mul (h 2))).add
    ((h 3).mul (h 3))).sub_const 11.5 |>.prodMk (h 3)).fderiv]
  apply Prod.ext <;> simp [Pi.single_apply]
  · fin_cases i <;> simp [normal, mul_two]
  · by_cases e : i = 3 <;> simp [e, eq_comm]

private lemma symbol (x : V 4) (L : Coord →L[ℝ] Coeff) :
    leading (patch x ∘L (L ∘L fderiv ℝ proj x)) =
      band x (L (0, 1)).2 := by
  rw [← last_patch]
  funext j
  change (∑ i, patch x (L (fderiv ℝ proj x (Pi.single i 1))) i j) = patch x (L (0, 1)) 3 j
  simp only [proj_deriv, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib]
  have h : ∑ i, normal x i * patch x (L (2, 0)) i j = 0 :=
    congrFun (normal_patch x _) j
  rw [h, zero_add]
  simp

abbrev Lower := Mat 4 4 →L[ℝ] V 4
abbrev Here := V 4 × Lower

def drag (h : Here) : Coeff →L[ℝ] V 4 :=
  leading ∘L (fderiv ℝ patch h.1).flip + h.2 ∘L patch h.1

def drift (g : FieldM) (x : V 4) : Coeff →L[ℝ] V 4 :=
  drag (x, lower g x)

lemma div_patch (g : FieldM) (x : V 4) (c : Coeff) :
    divDen g (fun y => patch y c) x = drift g x c := by
  have h := patch_cd.clm_apply (contDiff_const (c := c))
  rw [div_eq _ (niceM_real.mpr (.of_contDiff h)),
    fderiv_clm_apply (patch_cd.differentiable (by simp) x) (differentiableAt_const c)]
  simp [drift, drag]

def spread (c : Coord → Coeff) (x : V 4) : Mat 4 4 := patch x (c (proj x))

lemma spread_cd {c} (h : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (spread c) :=
  patch_cd.clm_apply (h.comp proj_cd)

lemma spread_sym (c) (h : ∀ s z, c (s, -z) = c (s, z)) : SymM (spread c) := by
  refine ⟨fun _ => patch_symm .., fun x => ⟨fun t => ?_, fun z => ?_⟩, fun x => ?_⟩
  · rw [spread, spread, patch_shift, proj_shift]
  · rw [spread, spread, patch_rot, proj_rot]
  · rw [ReversibleAt, spread, spread, patch_rev, proj_rev, h, Prod.mk.eta, transpose_revM]

lemma div_spread (g : FieldM) {c} (h : ContDiff ℝ ∞ c)
    {x : V 4} {v : V 3}
    (hd : HasDerivAt (fun z => (c ((proj x).1, z)).2) v (proj x).2) :
    divDen g (spread c) x = drift g x (c (proj x)) + band x v := by
  have dx := (h.differentiable (by simp) (proj x)).hasFDerivAt
  have hv := hd.unique (dx.snd.comp_hasDerivAt _
    ((hasDerivAt_const _ (proj x).1).prodMk (hasDerivAt_id' (proj x).2)))
  have dd := (patch_cd.differentiable (by simp) x).hasFDerivAt.clm_apply
    (dx.comp x (proj_cd.differentiable (by simp) x).hasFDerivAt)
  rw [div_eq _ (niceM_real.mpr (.of_contDiff (spread_cd h)))]
  erw [dd.fderiv, map_add, symbol, hv]
  rw [add_assoc, add_comm]
  rfl

open AxMean

lemma drift_rev [EE.Theory] {g} (h : Body g) {x} (hx : x ∈ sourceAnn) (c : Coeff) :
    drift g (rev x) c = revM *ᵥ drift g x c := by
  rw [← div_patch, ← div_patch, ← revM_mulVec,
    show revM = R true 0 by rw [R_true, rotM_zero, one_mul]]
  exact h.div_R hx (niceM_real.mpr (.of_contDiff (patch_cd.clm_apply contDiff_const)))
    (.of_forall fun y => by rw [R_true, rotM_zero, one_mul, revM_mulVec, patch_rev])

lemma drift_time (g x) (a : ℝ) :
    drift g x (a, 0) = a • lower g x tt := by
  rw [← div_patch]
  simp only [patch_fst]
  rw [div_eq _ (.const _)]
  simp

lemma lower_tt (g x i) : lower g x tt i = christ g x i 0 0 := by
  change ∑ j, ∑ k, christ g x i j k * tt j k = _
  simp [tt, dt_eq, Matrix.vecMulVec_apply, Pi.single_apply]

/-! ## Feedback

Given current coefficients `v` and force `F`, solve for the algebraic
scalar and the vertical derivative `(a,w)`. Invertibility uses the
transverse tt term.
-/

abbrev Input := V 3 × V 4
abbrev Map := Input →L[ℝ] Coeff

open ContinuousLinearMap

def frame (h : Here) : Coeff →L[ℝ] V 4 :=
  (fst ℝ ℝ (V 3)).smulRight (h.2 tt) + band h.1 ∘L snd ℝ ℝ (V 3)

def feed (h : Here) : Map :=
  (frame h).inverse ∘L
    (snd ℝ (V 3) (V 4) - drag h ∘L (inr ℝ ℝ (V 3) ∘L fst ℝ (V 3) (V 4)))

def feedback (g : FieldM) (p : Coord) : Map :=
  feed (base p, lower g (base p))

lemma frame_cd : ContDiff ℝ ∞ frame := by
  refine contDiff_clm_apply_iff.mpr fun c => ?_
  exact ((contDiff_const (c := c.1)).smul (contDiff_snd.clm_apply (contDiff_const (c := tt)))).add
    (last.contDiff.comp ((patch_cd.comp contDiff_fst).clm_apply
      (contDiff_const (c := ((0 : ℝ), c.2)))))

lemma drag_cd : ContDiff ℝ ∞ drag := by
  have d : ContDiff ℝ ∞ (fderiv ℝ patch) := patch_cd.fderiv_right (by simp)
  have t : ContDiff ℝ ∞ (fun x => (fderiv ℝ patch x).flip) :=
    contDiff_clm_apply_iff.mpr fun c => contDiff_clm_apply_iff.mpr fun v =>
      (d.clm_apply (contDiff_const (c := v))).clm_apply (contDiff_const (c := c))
  exact (contDiff_const.clm_comp (t.comp contDiff_fst)).add
    (contDiff_snd.clm_comp (patch_cd.comp contDiff_fst))

lemma feed_cd {h} (hi : (frame h).IsInvertible) : ContDiffAt ℝ ∞ feed h :=
  (hi.contDiffAt_map_inverse.comp h frame_cd.contDiffAt).clm_comp
    (contDiffAt_const.sub (drag_cd.contDiffAt.clm_comp contDiffAt_const))

lemma base_cross (p) : base p 2 = 0 := by rw [base, vec4_2]

lemma frame_invertible (p : Coord) (l : Lower)
    (h : normal (base p) ⬝ᵥ l tt ≠ 0) :
    (frame (base p, l)).IsInvertible := by
  let f := (frame (base p, l)).toLinearMap
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr ?_
    rintro ⟨a, v⟩ (e : a • l tt + band (base p) v = 0)
    have he := congrArg (dotProduct (normal (base p))) e
    rw [dotProduct_add, dotProduct_smul, band_normal, dotProduct_zero, add_zero,
      smul_eq_mul] at he
    obtain rfl := (mul_eq_zero.mp he).resolve_right h
    rw [zero_smul, zero_add] at e
    rw [band_kernel (pos p) (base_cross p) e]
    rfl
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Coeff, V])).mp hi
  exact ⟨(LinearEquiv.ofBijective f ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

structure Ready (g : FieldM) : Prop extends Body g where
  cd : ∀ x ∈ sourceAnn, ContDiffAt ℝ ∞ (lower g) x
  rad : ∀ x ∈ sourceAnn, normal x ⬝ᵥ lower g x tt ≠ 0

namespace Ready

variable {g : FieldM} (h : Ready g)
include h

lemma inv (p : Coord) :
    (frame (base p, lower g (base p))).IsInvertible :=
  frame_invertible _ _ (h.rad _ (ann _))

lemma feedback_cd : ContDiff ℝ ∞ (feedback g) :=
  contDiff_iff_contDiffAt.mpr fun p => (feed_cd (h.inv p)).comp p
    (base_cd.contDiffAt.prodMk ((h.cd _ (ann p)).comp _ base_cd.contDiffAt))

lemma eq_iff {p v F a w} :
    feedback g p (v, F) = (a, w) ↔
      drift g (base p) (a, v) + band (base p) w = F := by
  rw [← (h.inv p).injective.eq_iff, feedback, feed, comp_apply,
    (h.inv p).self_apply_inverse]
  change F - drift g (base p) (0, v) = a • lower g (base p) tt + band (base p) w ↔ _
  rw [sub_eq_iff_eq_add', ← drift_time, ← add_assoc, ← map_add]
  rw [show ((0 : ℝ), v) + (a, 0) = (a, v) by simp]
  exact eq_comm

lemma feedback_rev [EE.Theory] (s z v F) :
    feedback g (s, -z) (v, revM *ᵥ F) =
      ((feedback g (s, z) (v, F)).1, -(feedback g (s, z) (v, F)).2) := by
  rw [h.eq_iff, base_rev, drift_rev h.toBody (ann _), band_rev, ← Matrix.mulVec_add]
  congr 1
  exact h.eq_iff.mp rfl

end Ready

/-! ## Vertical ODE -/

def coeff : Map →L[ℝ] V 3 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun m => snd ℝ ℝ (V 3) ∘L m ∘L inl ℝ (V 3) (V 4)
    map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
    map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
  }

def drive (g : FieldM) (f : FieldV) (p : Coord) : V 3 :=
  (feedback g p (0, f (base p))).2

lemma split (g : FieldM) (f : FieldV) (p : Coord) (v : V 3) :
    (feedback g p (v, f (base p))).2 =
      coeff (feedback g p) v + drive g f p := by
  rw [show (v, f (base p)) = (v, 0) + (0, f (base p)) by simp, map_add]
  rfl

def state (g : FieldM) (f : FieldV) (p : Coord) : V 3 :=
  Volterra.solve (fun t => coeff (feedback g (p.1, 1 + t)))
    (fun t => drive g f (p.1, 1 + t)) (p.2 - 1)

def data (g : FieldM) (f : FieldV) (p : Coord) : Coeff :=
  ((feedback g p (state g f p, f (base p))).1, state g f p)

def stress (g : FieldM) (f : FieldV) : FieldM := spread (data g f)

def ride (p : Coord) (t : ℝ) : Coord := (p.1, 1 + (p.2 - 1) * t)

lemma ride_cd : ContDiff ℝ ∞ (Function.uncurry ride) := by
  unfold Function.uncurry ride
  fun_prop

namespace Ready

variable {g : FieldM} (h : Ready g) {f : FieldV}
include h

lemma drive_cd (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (drive g f) :=
  (h.feedback_cd.clm_apply (contDiff_const.prodMk (hf.comp base_cd))).snd

lemma matrix_cd : ContDiff ℝ ∞ (fun p => coeff (feedback g p)) :=
  coeff.contDiff.comp h.feedback_cd

private lemma matrix_line (s : ℝ) :
    Continuous (fun t => coeff (feedback g (s, 1 + t))) :=
  h.matrix_cd.continuous.comp
    (continuous_const.prodMk (continuous_const.add continuous_id))

private lemma drive_line (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    Continuous (fun t => drive g f (s, 1 + t)) :=
  (h.drive_cd hf).continuous.comp
    (continuous_const.prodMk (continuous_const.add continuous_id))

lemma state_eq (hf : ContDiff ℝ ∞ f) (p : Coord) :
    state g f p = (p.2 - 1) •
      Volterra.solve (fun t => (p.2 - 1) • coeff (feedback g (ride p t)))
        (fun t => drive g f (ride p t)) 1 :=
  Volterra.compress (h.matrix_line _) (h.drive_line hf _) _

lemma state_cd (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (state g f) := by
  rw [funext (h.state_eq hf)]
  have d : ContDiff ℝ ∞ (fun p : Coord => p.2 - 1) :=
    contDiff_snd.sub contDiff_const
  exact d.smul (Volterra.contDiff
    (a := fun q : Coord × ℝ => (q.1.2 - 1) • coeff (feedback g (ride q.1 q.2)))
    (g := fun q => drive g f (ride q.1 q.2))
    ((d.comp contDiff_fst).smul (h.matrix_cd.comp ride_cd))
    ((h.drive_cd hf).comp ride_cd))

lemma state_zero (hf : ContDiff ℝ ∞ f) (s : ℝ) : state g f (s, 1) = 0 := by
  rw [h.state_eq hf]
  dsimp only; rw [sub_self, zero_smul]

lemma state_deriv (hf : ContDiff ℝ ∞ f) (p : Coord) :
    HasDerivAt (fun z => state g f (p.1, z))
      (feedback g p (state g f p, f (base p))).2 p.2 := by
  have hd := Volterra.deriv (h.matrix_line p.1) (h.drive_line hf p.1) (p.2 - 1)
  rw [add_sub_cancel, Prod.mk.eta] at hd
  rw [split]
  simpa only [one_smul] using!
    hd.scomp p.2 ((hasDerivAt_id' p.2).sub_const 1)

lemma data_cd (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (data g f) :=
  (h.feedback_cd.clm_apply
    ((h.state_cd hf).prodMk (hf.comp base_cd))).fst.prodMk (h.state_cd hf)

/-- Testing an ansatz by ODE uniqueness. -/
lemma state_unique (hf : ContDiff ℝ ∞ f) {s : ℝ} {v : ℝ → V 3}
    {J : Set ℝ} (hc : IsPreconnected J)
    (hd : ∀ t ∈ J,
      HasDerivAt v (feedback g (s, t) (v t, f (base (s, t)))).2 t)
    {t₀} (ht₀ : t₀ ∈ J) (hz : state g f (s, t₀) = v t₀) :
    Set.EqOn (fun t => state g f (s, t)) v J := by
  refine unique_linear_ode (A := fun t => coeff (feedback g (s, t)))
    (b := fun t => drive g f (s, t)) hc
    (h.matrix_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn ?_ ?_ ht₀ hz
  · intro t _
    rw [← split]
    exact (h.state_deriv hf (s, t)).hasDerivWithinAt
  · intro t ht
    rw [← split]
    exact (hd t ht).hasDerivWithinAt

lemma stress_linear {f' f''} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') (a b : ℝ)
    (he : ∀ x, f'' x = a • f x + b • f' x) :
    stress g f'' = a • stress g f + b • stress g f' := by
  have hf'' : ContDiff ℝ ∞ f'' := by
    rw [funext he]
    exact ((contDiff_const (c := a)).smul hf).add ((contDiff_const (c := b)).smul hf')
  have eq (p) (v v' : V 3) :
      feedback g p (a • v + b • v', f'' (base p)) =
        a • feedback g p (v, f (base p)) + b • feedback g p (v', f' (base p)) := by
    rw [he, ← map_smul, ← map_smul, ← map_add]
    rfl
  have vs (p : Coord) : state g f'' p = a • state g f p + b • state g f' p := by
    refine h.state_unique hf'' (s := p.1)
      (v := fun t => a • state g f (p.1, t) + b • state g f' (p.1, t))
      isPreconnected_univ ?_ (Set.mem_univ 1) ?_ (Set.mem_univ p.2)
    · intro t _
      rw [eq]
      exact ((h.state_deriv hf (p.1, t)).const_smul a).add
        ((h.state_deriv hf' (p.1, t)).const_smul b)
    · simp [h.state_zero hf, h.state_zero hf', h.state_zero hf'']
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, stress, spread, data, vs (proj x)]
  rw [← map_smul, ← map_smul, ← map_add, eq]
  rfl

variable [EE.Theory]

lemma even (hf : SourceV f) (s z : ℝ) :
    data g f (s, -z) = data g f (s, z) := by
  have same : state g f (s, z) = state g f (s, -z) := by
    refine h.state_unique hf.cd (v := fun t => state g f (s, -t))
      isPreconnected_univ ?_ (Set.mem_univ 0) (by rw [neg_zero]) (Set.mem_univ z)
    intro t _
    have d := (h.state_deriv hf.cd (s, -t)).scomp t (hasDerivAt_id' t).neg
    dsimp only at d
    rw [base_rev, hf.rev, h.feedback_rev, neg_one_smul] at d
    simpa only [neg_neg] using! d
  rw [data, data, ← same, base_rev, hf.rev, h.feedback_rev]

lemma abs_eq (hf : SourceV f) (p : Coord) :
    data g f (p.1, |p.2|) = data g f p := by
  rcases le_total 0 p.2 with hp | hp
  · rw [abs_of_nonneg hp]
  · rw [abs_of_nonpos hp, h.even hf]

lemma ancestor (hf : SourceV f) (hs : Function.support f ⊆ box)
    {p : Coord} (hp : data g f p ≠ 0) :
    ∃ z, |p.2| ≤ z ∧ (p.1, z) ∈ core ∧ f (base (p.1, z)) ≠ 0 := by
  let J := Set.uIcc |p.2| 1
  have : ∃ z ∈ J, f (base (p.1, z)) ≠ 0 := by
    by_contra! hz
    have he : state g f (p.1, |p.2|) = 0 := by
      refine h.state_unique hf.cd (v := fun _ => 0)
        isPreconnected_uIcc ?_ Set.right_mem_uIcc (h.state_zero hf.cd _) Set.left_mem_uIcc
      intro t ht
      rw [hz t ht, Prod.mk_zero_zero, map_zero]
      exact hasDerivAt_const ..
    apply hp
    rw [← h.abs_eq hf, data, he, hz _ Set.left_mem_uIcc, Prod.mk_zero_zero, map_zero]
    rfl
  obtain ⟨z, hz, he⟩ := this
  have hc := base_box (hs he)
  refine ⟨z, ?_, hc, he⟩
  rcases min_le_iff.mp hz.1 with l | l
  · exact l
  · have : z < 1 := (le_abs_self z).trans_lt (hc.2.trans_lt (by norm_num))
    exact (this.not_ge l).elim

lemma data_support (hf : SourceV f) (hs : Function.support f ⊆ box) :
    Function.support (data g f) ⊆ core := by
  intro p hp
  obtain ⟨z, hz, hc, -⟩ := h.ancestor hf hs hp
  exact ⟨hc.1, hz.trans ((le_abs_self _).trans hc.2)⟩

omit h [EE.Theory] in
private lemma state_active {x} (hx : x ∈ Function.support (stress g f)) :
    data g f (proj x) ≠ 0 :=
  fun hz => hx (by rw [stress, spread, hz, map_zero])

lemma stress_box (hf : SourceV f) (hs : Function.support f ⊆ box) :
    Function.support (stress g f) ⊆ box :=
  fun _ hx => h.data_support hf hs (state_active hx)

lemma source (hf : SourceV f) (hs : Function.support f ⊆ box) :
    SourceM (stress g f) :=
  ⟨spread_sym _ (h.even hf), spread_cd (h.data_cd hf.cd),
    (h.stress_box hf hs).trans box_ann⟩

lemma support (hf : SourceV f) {D} (hd : Terminal D) (hs : Function.support f ⊆ D) :
    Function.support (stress g f) ⊆ D := by
  intro x hx
  obtain ⟨z, hz, hc, hy⟩ :=
    h.ancestor hf (hs.trans (terminal_box hd)) (state_active hx)
  let y := base ((proj x).1, z)
  have e : proj y = ((proj x).1, z) := proj_base (core_rect hc)
  exact hd.filled y (hs hy) x (same_radius (congrArg Prod.fst e).symm)
    (hz.trans ((congrArg Prod.snd e).ge.trans (le_abs_self _)))

omit [EE.Theory] in
private lemma base_eq (hf : ContDiff ℝ ∞ f) {p} (hp : p ∈ rect) :
    divDen g (stress g f) (base p) = f (base p) := by
  let w := feedback g p (state g f p, f (base p))
  rw [stress, div_spread g (h.data_cd hf) (v := w.2), proj_base hp]
  · exact h.eq_iff.mp rfl
  · rw [proj_base hp]
    exact h.state_deriv hf p

lemma solves (hf : SourceV f) (hs : Function.support f ⊆ box) :
    divDen g (stress g f) = f := by
  have hw := h.toBody.source_div (h.source hf hs)
  funext x
  by_cases hx : x ∈ box
  · obtain ⟨t, u, e⟩ := orbit (core_rect hx)
    rw [← e, hw.time, hf.time, hw.axial, hf.axial, h.base_eq hf.cd (core_rect hx)]
  · rw [divDen_of_vanish, Function.notMem_support.mp (fun hh => hx (hs hh))]
    exact (closed_box.isOpen_compl.eventually_mem hx).mono fun _ hy =>
      Function.notMem_support.mp (fun hh => hy (h.stress_box hf hs hh))

private lemma recoil (hf : SourceV f) (hs : Function.support f ⊆ box) (p : Coord) :
    stress g f (base p) = patch (base p) (data g f p) := by
  by_cases hp : p ∈ core
  · rw [stress, spread, proj_base (core_rect hp)]
  · have h₁ : data g f p = 0 :=
      Function.notMem_support.mp (fun e => hp (h.data_support hf hs e))
    rw [h₁, map_zero]
    exact Function.notMem_support.mp
      (fun e => hp (base_box (h.stress_box hf hs e)))

/-- Across two metrics with different lower-order divergence terms,
the same stress is selected if we update the forcing accordingly.
This uses that the ansatz is metric-independent. -/
lemma project (hf : SourceV f) (hs : Function.support f ⊆ box)
    {g' : FieldM} (h' : Ready g') :
    stress g' (divDen g' (stress g f)) = stress g f := by
  let f' := divDen g' (stress g f)
  have hS := h.source hf hs
  have hf' := h'.toBody.source_div hS
  have he (p : Coord) :
      feedback g' p (state g f p, f' (base p)) =
        feedback g p (state g f p, f (base p)) := by
    let w := feedback g p (state g f p, f (base p))
    apply h'.eq_iff (a := w.1) (w := w.2) |>.mpr
    let x := base p
    have eq : drift g x (data g f p) + band x w.2 = divDen g (stress g f) x := by
      rw [h.solves hf hs]
      exact h.eq_iff.mp rfl
    change drift g' x (data g f p) + band x w.2 = divDen g' (stress g f) x
    have n := (niceM_real (x := x)).mpr (.of_contDiff hS.cd)
    rw [div_eq _ n, h.recoil hf hs p] at eq ⊢
    simp only [drift, drag, add_apply, comp_apply] at eq ⊢
    rw [add_right_comm, add_left_inj] at eq ⊢
    exact eq
  have vs (p) : state g' f' p = state g f p := by
    refine h'.state_unique hf'.cd (s := p.1) (v := fun t => state g f (p.1, t))
      isPreconnected_univ ?_ (Set.mem_univ 1) ?_ (Set.mem_univ p.2)
    · intro t _
      rw [he]
      exact h.state_deriv hf.cd (p.1, t)
    · rw [h'.state_zero hf'.cd, h.state_zero hf.cd]
  change spread (data g' f') = spread (data g f)
  congr 1
  funext p
  rw [data, data, vs, he]

end Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Meridian
