module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.FrameAlg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel.Radial

/-!
# A curvature potential in the frozen frame

Here we prove local differential identities, with no asymptotic estimates.

* We introduce frozen coordinates.
* We use a potential `pot` (lowered connection), on the metric increment;
  see `view_curvature` for the main curvature identity. Derivatives here
  are `D`, i.e., in frozen coordinates too.
* We transport the potential under the spray (`transport` and `turn_pot`).
* We have transverse formulas used by the Riesz kernel.
* We give the shear corrector explicitly and verify its derivative.
  A prime corresponds to the derivative in the direction of the spray.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel

set_option autoImplicit false

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
open SmoothBranching.Coord _root_.Filter

/-!
## Frozen frame

At a frame we do two preparatory maneuvers.

* Replace it by a null-rotated one so the screen vectors are spatial;
  this preserves the tidal matrix.
* Work in the affine coordinates given by that new frame ("frozen"
  at the base point).

In the frozen chart our plane transform will only use transverse
displacements and therefore not cross temporal faces.
-/

abbrev M4 := Mat 4 4
abbrev Ix := Fin 4
abbrev IxS := Fin 2

@[elab_as_elim] lemma cases4 {p : Ix → Prop} (i : Ix)
    (zero : p 0) (one : p 1) (screen : ∀ a : IxS, p (idx a)) : p i :=
  Fin.cases zero (Fin.cases one screen) i

lemma gram_inv : gram⁻¹ = gram := Matrix.inv_eq_left_inv gram_gram

lemma gram_det : gram.det ≠ 0 := fun h => by
  have := congrArg Matrix.det gram_gram
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

set_option backward.isDefEq.respectTransparency.types false in
private lemma pull_gram (F : M4) (i j : Ix) :
    pull gram F i j =
      F 0 i * F 1 j + F 1 i * F 0 j + ∑ a : IxS, F (idx a) i * F (idx a) j := by
  rw [pull, Matrix.mul_assoc, Matrix.mul_apply, four_sum]
  simp only [Matrix.transpose_apply, Matrix.mul_apply, gram_apply, dual_zero, dual_one, dual_idx, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private def row (x y : ℝ) (s : IxS → ℝ) : X :=
  Fin.cases x (Fin.cases y s)

private lemma row0 (x y : ℝ) (s : IxS → ℝ) : row x y s 0 = x := rfl
private lemma row1 (x y : ℝ) (s : IxS → ℝ) : row x y s 1 = y := rfl
private lemma rowS (x y : ℝ) (s : IxS → ℝ) (a : IxS) : row x y s (idx a) = s a := rfl

private def rotate (s : IxS → ℝ) : M4 := Matrix.of fun i j =>
  row (row 1 (-(∑ a, s a * s a) / 2) (fun a => -s a) j)
    (row 0 1 (fun _ => 0) j)
    (fun a => row 0 (s a) (fun b => if a = b then 1 else 0) j)
    i

set_option backward.isDefEq.respectTransparency.types false in
private lemma rotate_gram (s : IxS → ℝ) : pull gram (rotate s) = gram := by
  ext i j
  rw [pull_gram]
  cases i using cases4 <;> cases j using cases4 <;>
    simp only [rotate, Matrix.of_apply, row0, row1, rowS, gram_apply, dual_zero, dual_one, dual_idx,
      zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, Finset.sum_const_zero,
      ite_mul, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rfl
  · rw [ite_eq_right (idx_one _).symm]
  · rw [ite_eq_right zero_ne_one, add_halves, neg_add_cancel]
  · rw [neg_add_cancel, ite_eq_right (idx_zero _).symm]
  · rw [ite_eq_right (idx_zero _)]
  · rw [neg_add_cancel, ite_eq_right (idx_one _)]
  · simp only [idx_inj, eq_comm]

private lemma rotate_cd : ContDiff ℝ ∞ rotate := by
  refine contDiff_matrix.mpr fun i j => ?_
  cases i using cases4 <;> cases j using cases4 <;>
    simp only [rotate, Matrix.of_apply, row0, row1, rowS]
  all_goals try exact contDiff_const
  · exact (ContDiff.sum fun _ _ =>
      (contDiff_apply ..).mul (contDiff_apply ..)).neg.div_const _
  · exact (contDiff_apply ..).neg
  · exact contDiff_apply ..

section

variable {g : G} {z : State}

private def shift (z : State) (a : IxS) : ℝ :=
  z.2 0 (idx a) / z.2 0 0

/-- Change parallel frame to one with spatial screen vectors. -/
def basis (z : State) : M4 :=
  z.2 * rotate (shift z)

lemma basis_cd (hne : z.2 0 0 ≠ 0) :
    ContDiffAt ℝ ∞ basis z :=
  contDiffAt_snd.matrix_mul (rotate_cd.contDiffAt.comp z (contDiffAt_pi.mpr fun _ =>
    (contDiffAt_snd.matrix_elem ..).div (contDiffAt_snd.matrix_elem ..) hne))

lemma basis_frame (h : Valid g z) : IsFrame (g z.1) (basis z) := by
  rw [basis, IsFrame, pull_mul, h, rotate_gram]

private lemma basis_tangent : (basis z).col 0 = tangent z := by
  funext i
  change (basis z) i 0 = z.2 i 0
  rw [basis, Matrix.mul_apply, four_sum]
  simp only [rotate, Matrix.of_apply, row0, row1, rowS, mul_one, mul_zero, add_zero,
    Finset.sum_const_zero]

private lemma basis_axis (a : IxS) :
    (basis z).col (idx a) = axis z.2 a + (-shift z a) • tangent z := by
  funext i
  change (basis z) i (idx a) = z.2 i (idx a) + -shift z a * z.2 i 0
  rw [basis, Matrix.mul_apply, four_sum]
  simp only [rotate, Matrix.of_apply, row0, row1, rowS, mul_ite, mul_one, mul_zero, add_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_comm, add_comm]

private lemma basis_spatial (hne : z.2 0 0 ≠ 0) (a : IxS) : (basis z) 0 (idx a) = 0 := by
  change (basis z).col (idx a) 0 = 0
  rw [basis_axis]
  change z.2 0 (idx a) + - (_ / _) * z.2 0 0 = 0
  rw [neg_mul, div_mul_cancel₀ _ hne, add_neg_cancel]

/-! ## Frozen coordinates -/

@[expose] def place (z : State) (u : X) : X := z.1 + basis z *ᵥ u

@[expose] def view (g : G) (z : State) : G :=
  fun u => pull (g (place z u)) (basis z)

lemma place0 : place z 0 = z.1 := by rw [place, Matrix.mulVec_zero, add_zero]

lemma view0 (h : Valid g z) : view g z 0 = gram := by
  rw [view, place0]
  exact basis_frame h

private lemma place_cd (z : State) {n : ℕ∞ω} : ContDiff ℝ n (place z) :=
  contDiff_const.add (contDiff_const.matrix_mulVec contDiff_id)

variable {u : X} {n : ℕ∞ω}

private lemma view_cd (hg : ContDiffAt ℝ n g (place z u)) : ContDiffAt ℝ n (view g z) u :=
  (contDiffAt_const.matrix_mul (hg.comp u (place_cd z).contDiffAt)).matrix_mul contDiffAt_const

lemma place_joint (hne : z.2 0 0 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry place) (z, u) :=
  have hb := (basis_cd hne).comp (z, u) contDiffAt_fst (f := Prod.fst)
  contDiffAt_fst.fst.add (hb.matrix_mulVec contDiffAt_snd)

lemma place_pd (i : Ix) : pd i (place z) u = (basis z).col i := by
  unfold place
  rw [pd_const_add, pd_matrix_mulVec (differentiableAt_const _) differentiableAt_fun_id,
    pd_const, Matrix.zero_mulVec, zero_add]
  change _ *ᵥ pd i id u = _
  rw [pd_id, Matrix.mulVec_single_one]

private lemma place_jac : jacmat (place z) u = basis z :=
  Matrix.ext fun i j => congrFun (place_pd j) i

private lemma view_eq : view g z = Coord.pullback (place z) g := by
  funext u
  rw [Coord.pullback, place_jac]
  rfl

lemma view_metric (hg : IsMetricAt n g (place z u)) (hb : (basis z).det ≠ 0) :
    IsMetricAt n (view g z) u := by
  rw [view_eq]
  exact hg.pullback (place_cd z).contDiffAt (by rwa [place_jac])

lemma basis_det (h : Valid g z) : (basis z).det ≠ 0 := IsFrame.det (basis_frame h)

section

variable [CurvatureAPI]

private lemma view_ricci (hg : IsMetricAt 2 g (place z u)) (hb : (basis z).det ≠ 0) :
    ricci (view g z) u = pull (ricci g (place z u)) (basis z) := by
  rw [view_eq, hg.ricci_pullback (place_cd z).contDiffAt (by rwa [place_jac]),
    Coord.pullback, place_jac]

lemma view_vacuum (hg : IsMetricAt 2 g (place z u)) (hv : ricci g (place z u) = 0)
    (hb : (basis z).det ≠ 0) :
    ricci (view g z) u = 0 := by
  rw [view_ricci hg hb, hv, pull, Matrix.mul_zero, Matrix.zero_mul]

lemma tidal_eq (hg : IsMetricAt 2 g z.1) (h : Valid g z) (a b : IxS) :
    tidal g z a b = riemann (view g z) 0 (idx a) 0 (idx b) 0 := by
  have hp : IsMetricAt 2 g (place z 0) := place0.symm ▸ hg
  rw [view_eq, hp.riemann_pullback (place_cd z).contDiffAt (by rw [place_jac]; exact basis_det h),
    place0, place_jac]
  change riemannApply g _ (axis z.2 a) (tangent z) (axis z.2 b) (tangent z) =
    riemannApply g z.1 ((basis z).col _) ((basis z).col _) ((basis z).col _) ((basis z).col _)
  rw [basis_tangent, basis_axis, riemannApply_linear1.map_add,
    riemannApply_linear1.map_smul, neg_eq_self.mp (hg.riemannApply_skew_left _ _ _ _).symm,
    smul_zero, add_zero]
  rw [basis_axis, riemannApply_linear3.map_add,
    riemannApply_linear3.map_smul, neg_eq_self.mp (hg.riemannApply_skew_right _ _ _ _).symm,
    smul_zero, add_zero]

end

end

lemma dnz : ∞ ≠ 0 := by simp
lemma infSucc : ∞ + 1 ≤ ∞ := by simp
lemma dc1 : 1 ≤ ∞ := by simp
lemma dc2 : 2 ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (α := ℕ∞))

/-- A field with two inputs: the state and the displacement
in frozen coordinates. -/
abbrev Field := State → X → ℝ

/-- Derivative in frozen coordinates. -/
@[expose] def D (i : Ix) (f : Field) : Field :=
  fun z => pd i (f z)

/-! ## First order potential -/

@[expose] section

/-- Derivative and two metric indices. -/
abbrev Mark := Ix × Ix × Ix

def readPD (g : G) (m : Mark) (x : X) : ℝ :=
  pd m.1 g x m.2.1 m.2.2

def weight (i j k : Ix) (m : Mark) (z : State) : ℝ :=
  basis z m.1 i * (basis z m.2.1 j * basis z m.2.2 k)

def sensor (i j k : Ix) (m : Mark) (z : State) : ℝ :=
  2⁻¹ * (weight j i k m z + weight k i j m z - weight i j k m z)

/-- Lowered connection in the frozen coordinates. -/
def pot (g : G) (i j k : Ix) (z : State) (u : X) : ℝ :=
  ∑ m, sensor i j k m z * readPD g m (place z u)

end

variable {z : State} {g a : G} {x u : X}

lemma weight_cd (hne : z.2 0 0 ≠ 0) (i j k : Ix) (m : Mark) :
    ContDiffAt ℝ ∞ (weight i j k m) z :=
  have h := (basis_cd hne).matrix_elem
  (h _ _).mul ((h _ _).mul (h _ _))

lemma sensor_cd (hne : z.2 0 0 ≠ 0) (i j k : Ix) (m : Mark) :
    ContDiffAt ℝ ∞ (sensor i j k m) z :=
  contDiffAt_const.mul (((weight_cd hne _ _ _ m).add (weight_cd hne _ _ _ m)).sub
    (weight_cd hne _ _ _ m))

lemma readPD_cd (hg : ContDiffAt ℝ ∞ g x) (m : Mark) :
    ContDiffAt ℝ ∞ (readPD g m) x :=
  (hg.pd _ infSucc).matrix_elem _ _

private lemma pot_joint (hne : z.2 0 0 ≠ 0) (hg : ContDiffAt ℝ ∞ g (place z u)) (i j k : Ix) :
    ContDiffAt ℝ ∞ (Function.uncurry (pot g i j k)) (z, u) := by
  unfold Function.uncurry pot
  refine ContDiffAt.sum fun m _ => ?_
  exact ((sensor_cd hne i j k m).comp (z, u) contDiffAt_fst).mul
    ((readPD_cd hg m).comp (z, u) (place_joint hne))

private lemma pot_cd (hg : ContDiffAt ℝ ∞ g (place z u)) (i j k : Ix) :
    ContDiffAt ℝ ∞ (pot g i j k z) u :=
  ContDiffAt.sum fun m _ =>
    contDiffAt_const.mul ((readPD_cd hg m).comp u (place_cd z).contDiffAt)

lemma view_pd (hg : DifferentiableAt ℝ g (place z u)) (i j k : Ix) :
    pd i (view g z) u j k =
      ∑ m, weight i j k m z * readPD g m (place z u) := by
  have hp := ((place_cd z (n := ∞)).differentiable dnz) u
  have hc := hg.comp u hp
  have hl := differentiableAt_const ((basis z)ᵀ) (𝕜 := ℝ) (x := u)
  change pd i (fun u => (basis z)ᵀ * (g ∘ place z) u * basis z) u j k = _
  rw [pd_matrix_mul (hl.matrix_mul hc) (differentiableAt_const _), pd_matrix_mul hl hc,
    pd_const, Matrix.zero_mul, zero_add, pd_const, Matrix.mul_zero, add_zero,
    pd_comp hg hp, place_pd, Matrix.mul_assoc, fderiv_apply_eq_sum_pd, Matrix.sum_mul,
    Matrix.mul_sum]
  simp only [Fintype.sum_prod_type, Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.col_apply,
    smul_eq_mul, Finset.mul_sum, weight, readPD]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ac_rfl

private lemma pot_view (hg : DifferentiableAt ℝ g (place z u)) (i j k : Ix) :
    pot g i j k z u =
      2⁻¹ * (pd j (view g z) u i k + pd k (view g z) u i j - pd i (view g z) u j k) := by
  rw [view_pd hg, view_pd hg, view_pd hg, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [sensor, mul_assoc, sub_mul, add_mul]

private lemma readPD_pd (hg : ContDiffAt ℝ ∞ g x) (m : Mark) (q : Ix) :
    pd q (readPD g m) x = pd q (pd m.1 g) x m.2.1 m.2.2 :=
  pd_matrix_elem ((hg.pd m.1 infSucc).differentiableAt dnz) _ _

lemma D_pot_formula (hg : ContDiffAt ℝ ∞ g (place z u)) (l i j k : Ix) :
    D l (pot g i j k) z u =
      ∑ m, sensor i j k m z *
        (∑ q, basis z q l * pd q (pd m.1 g) (place z u) m.2.1 m.2.2) := by
  have hp := ((place_cd z (n := ∞)).differentiable dnz) u
  have hc (m : Mark) := (readPD_cd hg m).differentiableAt dnz
  change pd l (fun u => ∑ m, sensor i j k m z * (readPD g m ∘ place z) u) u = _
  rw [pd_fun_sum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [pd_const_mul, pd_comp (hc m) hp, place_pd, fderiv_apply_eq_sum_pd]
    simp only [Matrix.col_apply, smul_eq_mul, readPD_pd hg]
  · exact fun m _ => ((hc m).comp u hp).const_mul _

private lemma D_pot_sub (ha : ContDiffAt ℝ ∞ a (place z u))
    (hg : ContDiffAt ℝ ∞ g (place z u)) (l i j k : Ix) :
    D l (pot (a - g) i j k) z u = D l (pot a i j k) z u - D l (pot g i j k) z u := by
  have he (q p : Ix) : pd q (pd p (a - g)) (place z u) =
      pd q (pd p a) (place z u) - pd q (pd p g) (place z u) :=
    pds_sub (l := [q, p]) (ha.of_le dc2) (hg.of_le dc2)
  rw [D_pot_formula (g := a - g) (ha.sub hg), D_pot_formula ha, D_pot_formula hg]
  simp only [he, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-! ## Transport in the spray direction -/

/-- Inertial term from the motion of the frame. -/
@[expose] def spin (a : G) (z : State) : M4 :=
  (basis z)⁻¹ * fderiv ℝ basis z (spray a z)

/-- Change the frame while freezing the actual physical evaluation point. -/
@[expose] def turnVector (a : G) (z : State) (u : X) : State × X :=
  (spray a z, -(Pi.single 0 1 + spin a z *ᵥ u))

open Function

/-- Forward derivative, holding physical position fixed. -/
@[expose] def turn (a : G) (f : Field) : Field :=
  fun z u => fderiv ℝ (uncurry f) (z, u) (turnVector a z u)

@[expose] def prime (a : G) (f : Field) : Field :=
  fun z u => fderiv ℝ (fun z => f z u) z (spray a z)

lemma turnVector_place (hne : z.2 0 0 ≠ 0) (hb : (basis z).det ≠ 0) :
    fderiv ℝ (uncurry place) (z, u) (turnVector a z u) = 0 := by
  have h := ((basis_cd hne).differentiableAt dnz).hasFDerivAt.comp
    (z, u) hasFDerivAt_fst (f := Prod.fst)
  have hd := (hasFDerivAt_fst.fst.add ((isBoundedBilinearMap_matrix_mulVec.hasFDerivAt _).comp
    (z, u) (h.prodMk hasFDerivAt_snd))).fderiv
  refine (congrArg (fun T : State × X →L[ℝ] X => T (turnVector a z u)) hd).trans ?_
  change tangent z + (basis z *ᵥ -(Pi.single 0 1 + spin a z *ᵥ u) +
    fderiv ℝ basis z (spray a z) *ᵥ u) = 0
  rw [add_comm (_ *ᵥ _)]
  rw [Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_single_one, basis_tangent,
    Matrix.mulVec_mulVec, spin, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb), Matrix.one_mul,
    ← add_assoc, add_neg_cancel]

variable {f : Field}

lemma slope_vertical {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : State → X → E} (hf : DifferentiableAt ℝ (uncurry f) (z, u)) (v : X) :
    fderiv ℝ (uncurry f) (z, u) (0, v) = fderiv ℝ (f z) u v :=
  have h := hf.hasFDerivAt.comp u ((hasFDerivAt_const z u).prodMk (hasFDerivAt_id u))
  congrArg (fun T : X →L[ℝ] E => T v) h.fderiv.symm

lemma D_eq (hf : DifferentiableAt ℝ (uncurry f) (z, u)) (i : Ix) :
    D i f z u = fderiv ℝ (uncurry f) (z, u) (0, Pi.single i 1) :=
  (slope_vertical hf _).symm

lemma transport (hf : DifferentiableAt ℝ (uncurry f) (z, u)) :
    prime a f z u = D 0 f z u + (∑ i, (spin a z *ᵥ u) i * D i f z u) + turn a f z u := by
  have h := hf.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (hasFDerivAt_const u z))
    (f := fun z => (z, u))
  suffices prime a f z u =
      fderiv ℝ (f z) u (Pi.single 0 1 + spin a z *ᵥ u) + turn a f z u by
    rw [this, map_add, fderiv_apply_eq_sum_pd _ _ (_ *ᵥ _)]
    rfl
  rw [← slope_vertical hf, turn, ← map_add, turnVector, Prod.mk_add_mk, add_neg_cancel, zero_add]
  exact congrArg (fun T : State →L[ℝ] ℝ => T (spray a z)) h.fderiv

lemma turn_pot (hne : z.2 0 0 ≠ 0) (hb : (basis z).det ≠ 0)
    (hg : ContDiffAt ℝ ∞ g (place z u)) (i j k : Ix) :
    turn a (pot g i j k) z u =
      ∑ m, readPD g m (place z u) * fderiv ℝ (sensor i j k m) z (spray a z) := by
  have hp := ((place_joint (u := u) hne).differentiableAt dnz).hasFDerivAt
  have hr (m : Mark) := ((readPD_cd hg m).differentiableAt dnz).hasFDerivAt.comp (z, u) hp
  have hs (m : Mark) := ((sensor_cd hne i j k m).differentiableAt dnz).hasFDerivAt.comp
    (z, u) hasFDerivAt_fst (f := Prod.fst)
  have hd := (HasFDerivAt.fun_sum (u := Finset.univ) (fun m _ => (hs m).fun_mul (hr m))).fderiv
  refine (congrArg (fun T => T (turnVector a z u)) hd).trans ?_
  rw [sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [add_apply, smul_apply, ContinuousLinearMap.comp_apply, turnVector_place hne hb, map_zero,
    smul_zero, zero_add]
  rfl

/-! ## Curvature identity -/

/-- Elementary lower-order remainder term for one derivative. -/
@[expose] def lowerTerm (g : G) (x : X) (k i l j : Ix) : ℝ :=
  ∑ b,
    (g x i b * (∑ c, christ g x b k c * christ g x c l j) -
      pd k g x i b * christ g x b l j)

private def lowConn (g : G) (i l j : Ix) (x : X) : ℝ :=
  ∑ b, g x i b * christ g x b l j

private lemma low_pd (hg : IsMetricAt ∞ g x) (k i l j : Ix) :
    pd k (lowConn g i l j) x + lowerTerm g x k i l j =
      ∑ b, g x i b *
        (pd k (christ g) x b l j + ∑ c, christ g x b k c * christ g x c l j) := by
  have hd := hg.contDiffAt.differentiableAt dnz
  have hc := (hg.christ_contDiffAt infSucc).differentiableAt dnz
  have hc₁ := differentiableAt_pi.mp hc
  have hc₂ b := differentiableAt_pi.mp (hc₁ b) l
  have hc₃ b := differentiableAt_pi.mp (hc₂ b) j
  unfold lowConn
  rw [pd_fun_sum, lowerTerm, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [pd_fun_mul (hd.matrix_elem i b) (hc₃ b),
      pd_matrix_elem hd, pd_apply (hc₂ b), pd_apply (hc₁ b), pd_apply hc]
    ring
  · exact fun b _ => (hd.matrix_elem i b).mul (hc₃ b)

private lemma curvature_low (hg : IsMetricAt ∞ g x) (i j k l : Ix) :
    riemann g x i j k l =
      (pd k (lowConn g i l j) x + lowerTerm g x k i l j) -
      (pd l (lowConn g i k j) x + lowerTerm g x l i k j) := by
  rw [low_pd hg, low_pd hg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [riemannUp, Finset.sum_sub_distrib, ← mul_sub]
  congr 1
  abel

section
variable [CurvatureAPI]

private lemma low_conn (hg : IsMetricAt 1 g x) (i j k : Ix) :
    lowConn g i j k x =
      2⁻¹ * (pd j g x i k + pd k g x i j - pd i g x j k) := by
  have h := hg.bil_christApply (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
  rw [bil_single, bil_single, bil_single, bil, single_one_dotProduct] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun b _ => congrArg _ (christApply_single g x b j k).symm

private lemma low_D_pot (hb : (basis z).det ≠ 0) (ha : IsMetricAt ∞ a (place z u))
    (k i l j : Ix) :
    pd k (lowConn (view a z) i l j) u = D k (pot a i l j) z u := by
  suffices lowConn (view a z) i l j =ᶠ[𝓝 u] pot a i l j z from this.pd_eq
  have he := (place_cd z (n := ∞)).continuous.continuousAt.eventually
    ((ha.of_le dc1).eventually (by simp))
  exact he.mono fun _ h => (low_conn (view_metric h hb) _ _ _).trans
    (pot_view (h.contDiffAt.differentiableAt one_ne_zero) _ _ _).symm

lemma view_curvature (hb : (basis z).det ≠ 0) (ha : IsMetricAt ∞ a (place z u))
    (hg : ContDiffAt ℝ ∞ g (place z u)) (i j k l : Ix) :
    riemann (view a z) u i j k l -
      (D k (pot (a - g) i l j) z u - D l (pot (a - g) i k j) z u) =
    (D k (pot g i l j) z u - D l (pot g i k j) z u) +
      (lowerTerm (view a z) u k i l j - lowerTerm (view a z) u l i k j) := by
  rw [curvature_low (view_metric ha hb), low_D_pot hb ha, low_D_pot hb ha,
    D_pot_sub ha.contDiffAt hg, D_pot_sub ha.contDiffAt hg]
  abel

end

/-! ## Transverse restriction -/

open Radial

/-- Embed transverse plane in frozen coordinates. -/
@[expose] def embed : Plane →L[ℝ] X := insertPlane idx

lemma mulVec_embed (A : M4) (w : Plane) (i : Ix) :
    (A *ᵥ embed w) i = ∑ a : IxS, w a * A i (idx a) := by
  rw [embed, insertPlane_apply, Matrix.mulVec_sum, Finset.sum_apply]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.smul_apply,
    Matrix.col_apply, smul_eq_mul]

lemma spatial (hne : z.2 0 0 ≠ 0) (w : Plane) :
    (basis z *ᵥ embed w) 0 = 0 := by
  simp only [mulVec_embed, basis_spatial hne, mul_zero, Finset.sum_const_zero]

variable {w : Plane}

private lemma pd_embed {f : X → ℝ} (hd : DifferentiableAt ℝ f (embed w)) (a : IxS) :
    pd a (f ∘ embed) w = pd (idx a) f (embed w) := by
  rw [pd_comp hd embed.differentiableAt, pd, embed.fderiv, embed, insertPlane_single]
  rfl

/-- Half the 00 metric component on the transverse plane. -/
@[expose] def phi (g : G) (z : State) (w : Plane) : ℝ :=
  2⁻¹ * view g z (embed w) 0 0

lemma phi_cd (hg : ContDiffAt ℝ ∞ g (place z (embed w))) : ContDiffAt ℝ ∞ (phi g z) w :=
  contDiffAt_const.mul (((view_cd hg).matrix_elem 0 0).comp w embed.contDiff.contDiffAt)

private lemma phi_pd (hg : ContDiffAt ℝ 1 g (place z (embed w))) (a : IxS) :
    pd a (phi g z) w = pot g 0 0 (idx a) z (embed w) := by
  have hd := (view_cd hg).differentiableAt one_ne_zero
  change pd a (fun w => 2⁻¹ * ((fun u => view g z u 0 0) ∘ embed) w) _ = _
  rw [pd_const_mul, pd_embed (hd.matrix_elem 0 0), pd_matrix_elem hd,
    pot_view (hg.differentiableAt one_ne_zero), add_sub_cancel_left]

lemma phi_hess (hg : ContDiffAt ℝ ∞ g (place z (embed w))) (a b : IxS) :
    hess b a (phi g z) w = D (idx b) (pot g 0 0 (idx a)) z (embed w) := by
  have he : pd a (phi g z) =ᶠ[𝓝 w] pot g 0 0 (idx a) z ∘ embed :=
    ((place_cd z (n := ∞)).continuous.comp embed.continuous |>.continuousAt.eventually
      ((hg.of_le dc1).eventually (by simp))).mono fun _ h => phi_pd h a
  exact he.pd_eq.trans (pd_embed ((pot_cd hg _ _ _).differentiableAt dnz) b)

lemma transverse_ibp {r : ℝ} {K : Plane → ℝ}
    (h : ∀ w ∈ disk.set, ContDiffAt ℝ ∞ (uncurry f) (z, embed (r • w)))
    (hK : Stamp K) (a : IxS) :
    disk.Q (fun w => K w * (r * D (idx a) f z (embed (r • w)))) =
      -disk.Q (fun w => pd a K w * f z (embed (r • w))) := by
  have hc (w : Plane) (hw : w ∈ disk.set) : ContDiffAt ℝ ∞ (f z) (embed (r • w)) :=
    (h w hw).comp _ (f := fun u => (z, u)) (contDiffAt_const.prodMk contDiffAt_id)
  have he : SmoothOnDisk r (f z ∘ embed) :=
    fun w hw => (hc w hw).comp _ embed.contDiff.contDiffAt
  refine Eq.trans ?_ (Radial.ibp hK he a)
  rw [smooth, ← Rule.mul]
  exact disk.congr fun w hw => by
    rw [pd_embed ((hc w hw).differentiableAt dnz)]
    exact mul_left_comm ..

/-! ## The shear correction

The principal tidal part at the center, in the frozen chart,
is ∂₀χ minus the transverse Hessian (entry c b) of φ. The Hessian
can be written, up to low frequencies, by filtering the transverse
Laplacian at multiple scales. Vacuum lets us replace the Laplacian
by an appropriate transport derivative up to good terms.
-/

@[expose] section

/-- Inverse metric in the frozen chart. -/
def inverse (x : State × M4) := (pull x.2 (basis x.1))⁻¹

/-- Factor as a smooth function of the base frame and the metric
value at the evaluation point. -/
def form (i j p q : Ix) (x : State × M4) :=
  inverse x i p * inverse x j q

/-- Coefficient for raising a pair. -/
def factor (a : G) (i j p q : Ix) : Field :=
  fun z u => form i j p q (z, a (place z u))

/-- Potential with a raised pair. -/
def flux (g a : G) (i j l : Ix) : Field :=
  fun z u => ∑ p, ∑ q, factor a i j p q z u * pot (a - g) p l q z u

def Y (g a : G) : Field := fun z u => ∑ b : IxS, flux g a 1 (idx b) (idx b) z u

def chi (g a : G) (b c : IxS) : Field := pot (a - g) 0 (idx c) (idx b)

def bandpass (L : ℝ) (r : ℝ → ℝ) (b c : IxS) (f : X → ℝ) :=
  L * scales.Q (fun t => disk.Q (fun w => wave c b w * f (embed (r t • w))))

def raw (L : ℝ) (r : ℝ → ℝ) (g a : G) (z : State) : Screen :=
  Matrix.of fun b c => chi g a b c z 0 + bandpass L r b c (Y g a z)

def raw' (L : ℝ) (r : ℝ → ℝ) (g a : G) (z : State) : Screen :=
  Matrix.of fun b c => prime a (chi g a b c) z 0 + bandpass L r b c (prime a (Y g a) z)

end

/-- Projection onto trace-free symmetric. -/
def tf : Screen →L[ℝ] Screen :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => (2⁻¹ : ℝ) • (A + Aᵀ - A.trace • 1)
    map_add' := by
      intro A B
      rw [Matrix.transpose_add, Matrix.trace_add, add_smul, ← smul_add]
      congr 1
      abel
    map_smul' := by
      intro c A
      rw [Matrix.transpose_smul, Matrix.trace_smul, smul_eq_mul, mul_smul, ← smul_add,
        ← smul_sub, smul_comm, RingHom.id_apply] }

private lemma tf_apply (A : Screen) : tf A = (2⁻¹ : ℝ) • (A + Aᵀ - A.trace • 1) := rfl

lemma tf_symm (A : Screen) : (tf A).IsSymm := by
  rw [tf_apply, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one, add_comm]

lemma tf_trace (A : Screen) : (tf A).trace = 0 := by
  rw [tf_apply, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_transpose,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  ring

lemma tf_fixed {A : Screen} (hs : A.IsSymm) (ht : A.trace = 0) : tf A = A := by
  rw [tf_apply, ht, zero_smul, sub_zero, hs, ← two_smul ℝ, ← mul_smul,
    inv_mul_cancel₀ (by norm_num), one_smul]

@[expose] def shear (L : ℝ) (r : ℝ → ℝ) (g a : G) (z : State) : Screen :=
  tf (raw L r g a z)

/-! ## Regularity and differentiation -/

structure Ready (g a : G) (z : State) (u : X) : Prop where
  nonzero : z.2 0 0 ≠ 0
  det : (basis z).det ≠ 0
  metric : IsMetricAt ∞ a (place z u)
  vacuum : ricci a (place z u) = 0
  base : IsMetricAt ∞ g (place z u)

namespace Ready
variable (h : Ready g a z u)
include h

lemma cd : ContDiffAt ℝ ∞ (a - g) (place z u) :=
  h.metric.contDiffAt.sub h.base.contDiffAt

lemma pot_cd (i j k : Ix) :
    ContDiffAt ℝ ∞ (uncurry (pot (a - g) i j k)) (z, u) :=
  pot_joint h.nonzero h.cd i j k

end Ready

private lemma inverse_pull_cd (E : State → M4) (he : ContDiffAt ℝ ∞ E z)
    {A : M4} (hd : (pull A (E z)).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => (pull x.2 (E x.1))⁻¹) (z, A) :=
  have hb := he.comp (z, A) contDiffAt_fst
  ((hb.matrix_transpose.matrix_mul contDiffAt_snd).matrix_mul hb).matrix_inv hd

lemma form_cd (hne : z.2 0 0 ≠ 0) {A : M4} (hd : (pull A (basis z)).det ≠ 0) (i j p q : Ix) :
    ContDiffAt ℝ ∞ (form i j p q) (z, A) :=
  have h : ContDiffAt ℝ ∞ inverse (z, A) := inverse_pull_cd basis (basis_cd hne) hd
  (h.matrix_elem i p).mul (h.matrix_elem j q)

namespace Ready
variable (h : Ready g a z u)
include h

private lemma input : ContDiffAt ℝ ∞ (fun p => (p.1, a (place p.1 p.2))) (z, u) :=
  contDiffAt_fst.prodMk (h.metric.contDiffAt.comp (z, u) (place_joint h.nonzero))

private lemma form_ok (i j p q : Ix) :
    ContDiffAt ℝ ∞ (form i j p q) (z, a (place z u)) :=
  form_cd h.nonzero (view_metric h.metric h.det).det_ne i j p q

lemma factor_cd (i j p q : Ix) :
    ContDiffAt ℝ ∞ (uncurry (factor a i j p q)) (z, u) :=
  (h.form_ok i j p q).comp (z, u) h.input (g := form i j p q)

lemma factor_deriv (i j p q : Ix) (v : State × X) :
    fderiv ℝ (uncurry (factor a i j p q)) (z, u) v =
      fderiv ℝ (form i j p q) (z, a (place z u))
        (v.1, fderiv ℝ a (place z u) (fderiv ℝ (uncurry place) (z, u) v)) := by
  have h₁ := (h.form_ok i j p q).differentiableAt dnz
  have h₂ := h.metric.contDiffAt.differentiableAt dnz
  have h₃ := (place_joint (u := u) h.nonzero).differentiableAt dnz
  have he := h₁.hasFDerivAt.comp (z, u)
    (hasFDerivAt_fst.prodMk (h₂.hasFDerivAt.comp (z, u) h₃.hasFDerivAt)) (g := form i j p q)
  exact congrArg (fun T => T v) he.fderiv

lemma flux_cd (i j l : Ix) :
    ContDiffAt ℝ ∞ (uncurry (flux g a i j l)) (z, u) := by
  unfold uncurry flux
  exact ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
    (h.factor_cd i j p q).mul (h.pot_cd p l q)

lemma Y_cd :
    ContDiffAt ℝ ∞ (uncurry (Y g a)) (z, u) := by
  unfold uncurry Y
  exact ContDiffAt.sum fun b _ => h.flux_cd 1 (idx b) (idx b)

end Ready

lemma factor_eq (a : G) (i j p q : Ix) (z : State) (u : X) :
    factor a i j p q z u = (view a z u)⁻¹ i p * (view a z u)⁻¹ j q := by
  rw [factor, form, view, inverse]

/-- Shorthand for joint derivative in direction v.
We specialize the following formulas to `turn` and `D`. -/
@[expose] def slope (v : State × X) (f : Field) : Field :=
  fun z u => fderiv ℝ (uncurry f) (z, u) v

namespace Ready
variable (h : Ready g a z u)
include h

lemma slope_flux (i j l : Ix) (v : State × X) :
    slope v (flux g a i j l) z u =
      ∑ p, ∑ q, (factor a i j p q z u * slope v (pot (a - g) p l q) z u +
                  pot (a - g) p l q z u * slope v (factor a i j p q) z u) := by
  have hf := fun p q => (h.factor_cd i j p q).differentiableAt dnz
  have hp := fun p q => (h.pot_cd p l q).differentiableAt dnz
  change fderiv ℝ (fun x => ∑ p, ∑ q,
    uncurry (factor a i j p q) x * uncurry (pot (a - g) p l q) x) (z, u) v = _
  rw [fderiv_fun_sum (fun p _ => .fun_sum fun q _ => (hf p q).fun_mul (hp p q)), sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fderiv_fun_sum (fun q _ => (hf p q).fun_mul (hp p q)), sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [fderiv_fun_mul (hf p q) (hp p q)]
  rfl

lemma slope_Y (v : State × X) :
    slope v (Y g a) z u =
      ∑ b : IxS, slope v (flux g a 1 (idx b) (idx b)) z u := by
  change fderiv ℝ (fun x => ∑ b : IxS, uncurry (flux g a 1 (idx b) (idx b)) x) (z, u) v = _
  rw [fderiv_fun_sum (fun _ _ => (h.flux_cd 1 _ _).differentiableAt dnz), sum_apply]
  rfl

lemma D_Y (i : Ix) :
    D i (Y g a) z u = ∑ b : IxS, D i (flux g a 1 (idx b) (idx b)) z u := by
  simp only [D_eq (h.Y_cd.differentiableAt dnz),
    D_eq ((h.flux_cd 1 _ _).differentiableAt dnz)]
  exact h.slope_Y _

end Ready

/-! ## Differentiating the shear -/

section

variable {v : State}

private structure Jet (z v : State) (f : State → ℝ) (d : ℝ) : Prop where
  cd : ContDiffAt ℝ 1 f z
  eqn : fderiv ℝ f z v = d

namespace Jet

variable {f g : State → ℝ} {d e : ℝ}

private lemma dif (h : Jet z v f d) : DifferentiableAt ℝ f z :=
  h.cd.differentiableAt one_ne_zero

private lemma add (hf : Jet z v f d) (hg : Jet z v g e) :
    Jet z v (fun x => f x + g x) (d + e) :=
  ⟨hf.cd.add hg.cd, by rw [fderiv_fun_add hf.dif hg.dif, add_apply, hf.eqn, hg.eqn]⟩

private lemma scale (c : ℝ) (hf : Jet z v f d) :
    Jet z v (fun x => c * f x) (c * d) :=
  ⟨contDiffAt_const.mul hf.cd, by rw [fderiv_const_mul hf.dif, smul_apply, hf.eqn]; rfl⟩

open MeasureTheory

private lemma integrate {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
    [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts (volume (α := X))]
    (R : Rule X) {f : State → X → ℝ} {d : X → ℝ}
    (hc : ∀ x ∈ R.set, ContDiffAt ℝ 1 (Function.uncurry f) (z, x))
    (h : ∀ x ∈ R.set, Jet z v (fun y => f y x) (d x)) :
    Jet z v (fun y => R.Q (f y)) (R.Q d) :=
  ⟨R.cd hc, (R.diff hc v).trans (R.congr fun x hx => (h x hx).eqn)⟩

end Jet

private lemma Jet.screen {f : State → Screen} {d : Screen}
    (h : ∀ b c, Jet z v (fun y => f y b c) (d b c)) :
    ContDiffAt ℝ 1 f z ∧ fderiv ℝ f z v = d := by
  have hc := contDiffAt_matrix.mpr (fun b c => (h b c).cd)
  refine ⟨hc, Matrix.ext fun b c => ?_⟩
  have he := ((entryL b c).hasFDerivAt.comp z
      (hc.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  exact (congrArg (fun T : State →L[ℝ] ℝ => T v) he.symm).trans (h b c).eqn

private lemma jet_field (hf : ContDiffAt ℝ ∞ (uncurry f) (z, u)) :
    Jet z (spray a z) (fun z => f z u) (prime a f z u) :=
  ⟨(hf.of_le dc1).comp z (f := fun z => (z, u)) (contDiffAt_id.prodMk contDiffAt_const), rfl⟩

lemma shear_jet {L : ℝ} {r : ℝ → ℝ} (hr : ContDiff ℝ 1 r)
    (h0 : Ready g a z 0)
    (h : ∀ t ∈ scales.set, ∀ w ∈ disk.set, Ready g a z (embed (r t • w))) :
    ContDiffAt ℝ 1 (shear L r g a) z ∧
    fderiv ℝ (shear L r g a) z (spray a z) = tf (raw' L r g a z) := by
  suffices ContDiffAt ℝ 1 (raw L r g a) z ∧
      fderiv ℝ (raw L r g a) z (spray a z) = raw' L r g a z from by
    refine ⟨tf.contDiff.contDiffAt.comp z this.1, ?_⟩
    change fderiv ℝ (tf ∘ raw L r g a) z _ = _
    rw [fderiv_comp z tf.differentiableAt (this.1.differentiableAt one_ne_zero), tf.fderiv,
      ← this.2]
    rfl
  refine Jet.screen fun b c => ?_
  let F (p : State × ℝ) (w : Plane) := wave c b w * Y g a p.1 (embed (r p.2 • w))
  have hc t ht w hw : ContDiffAt ℝ 1 (uncurry F) ((z, t), w) :=
    (((wave_stamp c b).cd.of_le dc1).contDiffAt.comp _ contDiffAt_snd).mul
      (((h t ht w hw).Y_cd.of_le dc1).comp ((z, t), w)
        (f := fun p => (p.1.1, embed (r p.1.2 • p.2)))
        (contDiffAt_fst.fst.prodMk (embed.contDiff.contDiffAt.comp _
          ((hr.contDiffAt.comp _ contDiffAt_fst.snd).smul contDiffAt_snd))))
  simp only [raw, raw', Matrix.of_apply]
  refine Jet.add (jet_field (h0.pot_cd 0 (idx c) (idx b))) (Jet.scale L ?_)
  refine Jet.integrate scales (fun t ht => disk.cd (hc t ht)) fun t ht =>
    Jet.integrate disk ?_ fun w hw => Jet.scale _ (jet_field (h t ht w hw).Y_cd)
  exact fun w hw => (hc t ht w hw).comp (z, w)
    ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel
