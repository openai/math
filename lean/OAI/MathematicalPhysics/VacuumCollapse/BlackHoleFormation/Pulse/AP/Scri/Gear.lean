module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace.Triangular
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemSmooth

/-! # First metric jet from AP gauge, and completion of geometric reading -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Filter
open Kerr (x polar ang)
open SmoothBranching.NP (cyl)
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Topology

open Geometry

/-! ## Real angular strain from the AP row t -/

def strain (u : Q) (t : Row) : Mat 3 3 :=
  unpack u (t 2) + (t 1).re • screen (n u)

lemma symm_strain (u t) : (strain u t).IsSymm :=
  (symm_unpack ..).add ((show (screen _).IsSymm from screen_transpose _).smul _)

variable {u : Q}

lemma tangent_strain (hu : u ≠ 0) (t) : strain u t *ᵥ n u = 0 := by
  rw [strain, Matrix.add_mulVec, Matrix.smul_mulVec, screen_null (n_sky hu),
    tangent_unpack hu, smul_zero, add_zero]

lemma trace_strain (hu : u ≠ 0) (t) : (strain u t).trace = (t 1).re * 2 := by
  rw [strain, Matrix.trace_add, trace_unpack hu, zero_add, Matrix.trace_smul,
    trace_screen (n_sky hu), smul_eq_mul]

lemma pack_strain (hu : u ≠ 0) (t) : pack u (strain u t) = t 2 := by
  rw [strain, pack_add, pack_unpack hu, pack_smul, pack_screen hu, smul_zero, add_zero]

lemma real_dyad (hu : u ≠ 0) (A B) :
    2 * (dyad u A * conj (dyad u B)).re =
      (A ⬝ᵥ B) - (n u ⬝ᵥ A) * (n u ⬝ᵥ B) := by
  rw [← Complex.ofReal_inj, ← Complex.add_conj, map_mul, starRingEnd_self_apply,
    dyad_metric hu, Complex.ofReal_sub, Complex.ofReal_mul]

lemma bil_unpack (u z A B) :
    bil (unpack u z) A B = 2 * (z * conj (dyad u A * dyad u B)).re := by
  rw [dyad_sum u A, dyad_sum u B, Finset.sum_mul_sum]
  simp only [bil, Matrix.mulVec, dotProduct, unpack, Matrix.of_apply, map_sum,
    Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  symm
  rw [mul_mul_mul_comm ((A i:ℝ) : ℂ), map_mul, ← Complex.ofReal_mul, Complex.conj_ofReal,
    mul_left_comm z (_ : ℂ), Complex.re_ofReal_mul]
  ring

namespace Geometry

/-- Polar tangent in AP row components. -/
def rayVec (u : Q) (a : ℝ) (A : V 3) : Row :=
  quad a (dyad u A) (conj (dyad u A)) 0

lemma ray_rate (hu : u ≠ 0) {t : Row} {C B} (ht : t 0 = dyad u C)
    (hr : ((t 1).re : ℂ) = t 1) (hB : n u ⬝ᵥ B = 0) (a A) :
    2 * (pair t (rayVec u a A) * conj (dyad u B)).re =
      a * (C ⬝ᵥ B) + bil (strain u t) A B := by
  rw [strain, bil, Matrix.add_mulVec, Matrix.smul_mulVec, screen_mulVec, hB, zero_smul,
    sub_zero, dotProduct_add, dotProduct_smul, smul_eq_mul, ← bil, bil_unpack, map_mul]
  rw [pair, rayVec, quad_0, quad_1, quad_2, quad_3, mul_zero, add_zero, ht,
    mul_comm _ (a : ℂ)]
  conv_lhs => rw [← hr]
  rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, Complex.add_re, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have d (Z) : 2 * (dyad u Z * conj (dyad u B)).re = Z ⬝ᵥ B := by
    rw [real_dyad hu, hB, mul_zero, sub_zero]
  rw [← d, ← d]
  ring

end Geometry

/-! ## Metric value -/

lemma x_zero (s : State) : s.x 0 = X := by
  rw [State.x_row, Complex.ofReal_zero, zero_smul, add_zero]

lemma gval_face {p : Sky} (hu : p.2 ≠ 0) {s : State} (hz : s.z 0 = basis 1)
    (l v w) : gval l s (here p) v w = face l (n p.2) v w := by
  simp only [gval, yval, xval, zval, Trace.here_w, x_zero, hz, pair_X_left,
    pair_basis_left, vrow, sub_zero, quad_3, quad_1, map_div₀, Complex.conj_ofReal,
    Complex.neg_re, Complex.ofReal_re, face, show (here p).u = p.2 from rfl]
  rw [div_mul_div_comm, ← Complex.ofReal_mul, Complex.div_ofReal_re, ← real_dyad hu]
  ring

namespace Gear
open AP.Extensions
variable {T L : Tilt} {g : V 4 → Mat 4 4} {s : Pt → State} {p : Sky}
variable (h : Gear L g s p)
include h

lemma metric_val [PhysicalAPI] :
    ∀ᶠ q in 𝓝 (here p), 0 ≤ q.w → ∀ v w,
      bil (g (event q)) v w = gval (lapse L q) (s q) q v w := by
  have cu : ContinuousAt Pt.u (here p) := continuousAt_snd
  have cw : ContinuousAt Pt.w (here p) := continuousAt_fst.snd
  have hw : (here p).w < 2 := zero_lt_two
  have hu : (here p).u ≠ 0 := h.frame
  filter_upwards [h.match_g, cu.eventually_ne hu, cw.eventually (gt_mem_nhds hw)]
    with q hm hu hw
  intro hq v w
  rw [← hm hq, cg_event hu hw (isInv_lapse L q hu) (h.equiv q hu), bil_gmat]

lemma face_spin [PhysicalAPI] :
    ∀ᶠ q in 𝓝 p, ∀ v w, bil (g (rim q.1 (n q.2))) v w =
      face (aim (L q.1) (n q.2)) (n q.2) v w := by
  have hc : ContinuousAt here p :=
    (continuousAt_fst.prodMk continuousAt_const).prodMk continuousAt_snd
  filter_upwards [hc.eventually h.metric_val, continuousAt_snd.eventually_ne h.frame, h.aligned]
    with q hg hu hz
  exact fun v w => (hg le_rfl v w).trans (gval_face hu hz.1 _ _ _)

lemma base [PhysicalAPI] :
    ∀ᶠ y in 𝓝 (p.1,n p.2), y.2 ∈ News.sky → ∀ v w, bil (g (rim y.1 y.2)) v w =
      face (aim (L y.1) y.2) y.2 v w := by
  have hn := n_sky h.frame
  obtain ⟨f,cd,hf,ev⟩ :=
    exists_local_spinor_through (sky_ne hn) h.frame (dir_eq hn).symm
  have tf : Tendsto (fun y => (y.1, f y.2)) (𝓝 (p.1, n p.2)) (𝓝 p) := by
    change Tendsto _ _ (𝓝 (p.1,p.2))
    have tc := cd.continuousAt.tendsto
    rw [hf] at tc
    exact continuousAt_fst.prodMk_nhds (tc.comp continuousAt_snd)
  filter_upwards [tf.eventually h.face_spin, continuousAt_snd.eventually ev] with y hy ey
  intro hn v w
  rw [← ey.2.trans (dir_eq hn)]
  exact hy v w

/-! ## Radial change of frame -/

lemma normal (hs : Sweep T L) :
    (s (here p)).t 0 = dyad p.2 (L p.1).2 ∧
      (((s (here p)).t 1).re : ℂ) = (s (here p)).t 1 := by
  obtain ⟨hz,hk⟩ := h.aligned.self_of_nhds
  have slot : Trace.slot 1 L s p 5 = 0 := by
    rw [Trace.slot, h.full.F_eq_zero]
    rfl
  have dl : DifferentiableAt ℝ (lapse L) (here p) :=
    (contDiffAt_lapse hs.cdL.contDiffAt h.frame).differentiableAt (by decide)
  rwa [Trace.fy_iff h.frame dl ⟨hz,hk⟩, Trace.liftDip, Complex.ofReal_one,
    one_mul, Complex.conj_eq_iff_re] at slot

lemma b_rest (i) : fderiv ℝ (fun q => (s q).b i) (here p) dw = 0 := by
  have e := h.full.fb 3 i
  rwa [Fb, State.fb, Trace.here_w, Complex.ofReal_zero, sq, zero_mul, zero_mul,
    add_zero, wed, State.a_3, State.b_3, zero_mul, mul_zero, sub_zero, mul_zero,
    add_zero, curl, D_3, show (fun q => (s q).b 3) = fun _ => 0 from rfl,
    D_const, Pi.zero_apply, sub_zero] at e

def ray (p : Sky) (w : ℝ) : Pt := ((p.1,w),p.2)

omit h in
lemma d_ray (p) : HasDerivAt (ray p) dw 0 :=
  (((hasDerivAt_const 0 p.1).prodMk (hasDerivAt_id' (0:ℝ))).prodMk
    (hasDerivAt_const 0 p.2) : _)

omit h in
private lemma d_mul {f : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0) :
    HasDerivAt (fun w => w * f w) (f 0) (0 : ℝ) := by
  have d : HasDerivAt (fun w : ℝ => (w : ℂ)) (1 : ℂ) 0 := by
    rw [← Complex.ofReal_one]
    exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have e := d.mul hf.hasDerivAt
  rw [one_mul, Complex.ofReal_zero, zero_mul, add_zero] at e
  exact e

lemma along : DifferentiableAt ℝ (fun w => s (ray p w)) 0 :=
  h.diff.comp 0 (d_ray p).differentiableAt

lemma along_x (i) : HasDerivAt (fun w => (s (ray p w)).x w i) 0 0 := by
  have da := h.along
  have dk : DifferentiableAt ℝ (fun w => (s (ray p w)).k w i) 0 :=
    differentiableAt_pi.mp (da.state_k differentiableAt_id) i
  have d := (d_mul dk).const_add (X i)
  rw [show ray p 0 = here p from rfl, h.aligned.self_of_nhds.2, Pi.zero_apply] at d
  exact d

lemma along_z (i) : HasDerivAt (fun w => (s (ray p w)).z w i) ((s (here p)).t i) 0 := by
  have ds := h.diff
  have db : DifferentiableAt ℝ (fun q => (s q).b i) (here p) :=
    differentiableAt_pi.mp ds.state_b i
  have db' := db.hasFDerivAt.comp_hasDerivAt _ (d_ray p)
  rw [h.b_rest] at db'
  have da := h.along
  have dt : DifferentiableAt ℝ (fun w => (s (ray p w)).t i) 0 :=
    differentiableAt_pi.mp da.state_t i
  have d := db'.neg.add (d_mul dt)
  rw [neg_zero, zero_add] at d
  exact d

omit h in
private lemma ray_vrow {A} (hA : n p.2 ⬝ᵥ A = 0) (a) {w} (hw : w < 2) :
    vrow (ray p w) (polar a w A) = rayVec p.2 a A := by
  have hne : ((2 - w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hw).ne'
  simp only [vrow, show (ray p w).w = w from rfl, show (ray p w).u = p.2 from rfl,
    polar, sp_tx, dyad_smul, Complex.real_smul, mul_div_cancel_left₀ _ hne,
    dotProduct_smul, hA, smul_zero, Complex.ofReal_zero, neg_zero]
  rfl

omit h in
private lemma d_pair {f : ℝ → Row} {d : Row}
    (hf : ∀ i, HasDerivAt (fun w => f w i) (d i) 0) (v : Row) :
    HasDerivAt (fun w => pair (f w) v) (pair d v) 0 :=
  ((((hf 0).mul_const _).add ((hf 1).mul_const _)).add ((hf 2).mul_const _)).add
    ((hf 3).mul_const _)

lemma d_xval {A} (hA : n p.2 ⬝ᵥ A = 0) (a) :
    HasDerivAt (fun w => xval (s (ray p w)) (ray p w) (polar a w A)) 0 0 := by
  have d := d_pair (f := fun w => (s (ray p w)).x w) (d := 0) h.along_x (rayVec p.2 a A)
  rw [pair_zero_left] at d
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ d).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds zero_lt_two] with w hw
  rw [xval, ray_vrow hA a hw]
  rfl

def rayZ (s : Pt → State) (p : Sky) (a : ℝ) (A : V 3) (w : ℝ) : ℂ :=
  zval (s (ray p w)) (ray p w) (polar a w A)

lemma d_zval {A} (hA : n p.2 ⬝ᵥ A = 0) (a) :
    HasDerivAt (rayZ s p a A) (pair (s (here p)).t (rayVec p.2 a A)) 0 := by
  have d := d_pair (f := fun w => (s (ray p w)).z w) h.along_z (rayVec p.2 a A)
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds zero_lt_two] with w hw
  rw [rayZ, zval, ray_vrow hA a hw]
  rfl

lemma zval_zero {A} (hA : n p.2 ⬝ᵥ A = 0) (a) :
    rayZ s p a A 0 = dyad p.2 A := by
  rw [rayZ, zval, ray_vrow hA a zero_lt_two, show ray p 0 = here p from rfl,
    Trace.here_w, h.aligned.self_of_nhds.1, pair_basis_left]
  rfl

omit h in
private lemma d_re {f g : ℝ → ℂ} {a b}
    (df : HasDerivAt f a 0) (dg : HasDerivAt g b 0) :
    HasDerivAt (fun w => 2 * (f w * conj (g w)).re)
      (2 * (a * conj (g 0)).re + 2 * (b * conj (f 0)).re) 0 := by
  have dc : HasDerivAt (fun w => conj (g w)) (conj b) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt _ dg
  rw [← mul_add, ← Complex.conj_re (b * _), map_mul, starRingEnd_self_apply]
  rw [mul_comm (conj b), ← Complex.add_re]
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (df.mul dc)).const_mul (2:ℝ) : _)

lemma d_gval (hs : Sweep T L) {A B}
    (hA : n p.2 ⬝ᵥ A = 0) (hB : n p.2 ⬝ᵥ B = 0) (a b) :
    HasDerivAt (fun w => gval (tilt L p) (s (ray p w)) (ray p w)
        (polar a w A) (polar b w B))
      (rate (L p.1) (strain p.2 (s (here p)).t) a A b B) 0 := by
  obtain ⟨ht,hr⟩ := h.normal hs
  have xy := (((h.d_xval hB b).const_mul (tilt L p * a)).add
    ((h.d_xval hA a).mul_const (tilt L p * b))).neg
  have d := xy.add (d_re (h.d_zval hA a) (h.d_zval hB b))
  rw [mul_zero, zero_mul, add_zero, neg_zero, zero_add, h.zval_zero hA, h.zval_zero hB,
    ray_rate h.frame ht hr hB, ray_rate h.frame ht hr hA,
    bil_comm (symm_strain ..) B A] at d
  refine d.congr_deriv ?_
  unfold rate
  ring

theorem jet [PhysicalAPI] (hs : Sweep T L) :
    FirstJet L g p.1 (n p.2) (strain p.2 (s (here p)).t) where
  sky := n_sky h.frame
  metric := h.metric
  diffL := hs.cdL.contDiffAt.differentiableAt (by decide)
  base := h.base
  radial hA hB a b := by
    refine (h.d_gval hs hA hB a b).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
    have hc : Tendsto (ray p) (𝓝 0) (𝓝 (here p)) := (d_ray p).continuousAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.eventually h.metric_val),
      self_mem_nhdsWithin] with w hg hw
    exact hg hw _ _

end Gear

theorem readProvider [PhysicalAPI] [News.Insignia.API] [CurvatureAPI] : ReadAPI where
  insignia_iff hs hB h ha := by
    rw [reading_cast hB hs h.frame (h.jet hs) (symm_strain ..) ha, pack_strain h.frame]
  gauge hs h he := by
    obtain ⟨hz,hk⟩ := h.aligned.self_of_nhds
    refine ⟨hz,hk,?_⟩
    have e := ((h.jet hs).expansion (symm_strain ..) (tangent_strain h.frame _)).symm.trans he
    rwa [trace_strain h.frame, mul_eq_zero, or_iff_right two_ne_zero,
      mul_eq_zero, or_iff_left two_ne_zero] at e
  schwarz m := stationary_read m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri
