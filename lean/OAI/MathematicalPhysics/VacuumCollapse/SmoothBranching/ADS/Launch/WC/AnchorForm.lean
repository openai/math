module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Commit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Radial.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import Mathlib.Analysis.Matrix.PosDef
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Anchoring a slice: constraints and primitive change

Part of the wall launch correction (ADS `aexit`, launch theorem,
constraint correction, also SB ADg2). Here we work in compact
coordinates, with spacetime metric g and its raw slice data (h, k).

* Reconstruct spacetime jet from gauge jet + (h, k, ∂h).
  `primitive`: realize a change of data by changing g, simply
  affine-in-time.
* Relate Res and projected Q (including physical metric version);
  differential at empty space.
* Express projected residual in weighted wire data. Prepare the
  two radial problems and verify the cancellation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Moor
open SmoothBranching.Extensions

open _root_.Filter _root_.Set Canvas Constraint
open scoped _root_.ContDiff Real Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

abbrev M₃ := Mat 3 3
abbrev M₄ := Mat 4 4
abbrev HK := M₃ × M₃
abbrev DH := Fin 3 → M₃
abbrev G1 := M₄ × (Fin 4 → M₄)
abbrev Gauge := V 4 × (Fin 4 → V 4)
abbrev Src := ℝ × V 3

def frame (g : Tensor) (p : V 4) : G1 := (g p, fun i => pd i g p)

def gauge (j : G1) : Gauge := (j.1.col 0, fun i => (j.2 i).col 0)

/-- Assemble symmetric matrix from first column and spatial block. -/
def loom (v : V 4) (h : M₃) : M₄ :=
  Matrix.of fun i j => Fin.cases (v j) (fun a => Fin.cases (v a.succ) (h a) j) i

lemma loom_col (v : V 4) (h : M₃) : (loom v h).col 0 = v := by
  ext i
  cases i using Fin.cases <;> simp [loom]

lemma loom_slice (v : V 4) (h : M₃) : sliceMetric (loom v h) = h := by
  ext i j; simp [sliceMetric_apply, loom]

lemma loom_symm (v : V 4) {h : M₃} (hh : h.IsSymm) : (loom v h).IsSymm := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [loom]
  exact hh.apply ..

lemma loom_eq {G : M₄} (hg : G.IsSymm) : loom (G.col 0) (sliceMetric G) = G := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [loom, sliceMetric_apply]
  exact hg.apply ..

def dc (j : G1) : DH := fun i => sliceMetric (j.2 i.succ)

/-- Terms using only spatial derivatives, in the second form formula. -/
def shift (n : V 4) (dg : Fin 4 → V 4) (dh : DH) : M₃ :=
  Matrix.of fun i j =>
    n 0 * (dg i.succ j.succ + dg j.succ i.succ) +
    ∑ k, n k.succ * (dh i j k + dh j i k - dh k i j)

def forms (j : G1) : HK :=
  let n := sliceNormal j.1
  (sliceMetric j.1, (2⁻¹ : ℝ) •
    (n 0 • sliceMetric (j.2 0) - shift n (gauge j).2 (dc j)))

def data (g : Tensor) : Pair := fun x => forms (frame g (tx 0 x))

variable {G : M₄} {g : Tensor} {p : V 4} {x : V 3}

lemma data_second [SecondAPI] (hg : Sliced (g (tx 0 x))) :
    (data g x).2 = Coord.second g (tx 0) x (sliceNormal (g (tx 0 x))) := by
  have hi : (g (tx 0 x))⁻¹.IsSymm := hg.isSymm.inv
  have hn (k) : sliceNormal (g (tx 0 x)) k =
      -sliceLapse (g (tx 0 x)) * (g (tx 0 x))⁻¹ 0 k := by
    rw [hi.apply, sliceNormal_eq]
    rfl
  ext i j
  rw [Coord.second, Matrix.of_apply, hg.bil_sliceNormal, Coord.acc_tx]
  simp only [Coord.christ]
  rw [Fin.sum_univ_succ]
  simp only [data, forms, Matrix.smul_apply, Matrix.sub_apply, shift, dc, gauge, frame,
    Matrix.of_apply, sliceMetric_apply, Matrix.col_apply, hn, smul_eq_mul]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

def velocity (a : Gauge) (d : HK) (dh : DH) : M₃ :=
  let n := sliceNormal (loom a.1 d.1)
  (n 0)⁻¹ • ((2 : ℝ) • d.2 + shift n a.2 dh)

def rebuild (a : Gauge) (d : HK) (dh : DH) : G1 :=
  (loom a.1 d.1, fun i => loom (a.2 i) (Fin.cases (velocity a d dh) dh i))

lemma n_ne (hg : Sliced G) : sliceNormal G 0 ≠ 0 := by
  rw [hg.sliceNormal_zero]; exact inv_ne_zero hg.lapse_pos.ne'

lemma velocity_forms {j : G1} (hs : Sliced j.1) :
    velocity (gauge j) (forms j) (dc j) = sliceMetric (j.2 0) := by
  simp only [velocity, forms, gauge, loom_eq hs.isSymm]
  rw [smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0), sub_add_cancel, inv_smul_smul₀ (n_ne hs)]

lemma rebuild_forms {j : G1} (hs : Sliced j.1) (hj : ∀ i, (j.2 i).IsSymm) :
    rebuild (gauge j) (forms j) (dc j) = j := by
  unfold rebuild
  rw [velocity_forms hs]
  refine Prod.ext (loom_eq hs.isSymm) ?_
  funext i
  cases i using Fin.cases <;> simp [gauge, dc, loom_eq (hj _)]

lemma velocity_symm (a : Gauge) {d : HK} (hs : d.2.IsSymm) {dh : DH} (hd : ∀ i, (dh i).IsSymm) :
    (velocity a d dh).IsSymm := by
  refine ((hs.smul _).add ?_).smul _
  ext i j
  simp only [shift, Matrix.transpose_apply, Matrix.of_apply]
  simp [add_comm, (hd _).apply i j]

def scale1 (w : ℝ) (j : G1) : G1 := (j.1, w • j.2)
def scaleHK (w : ℝ) (d : HK) : HK := (d.1, w • d.2)

lemma dc_scale (w : ℝ) (j : G1) : dc (scale1 w j) = w • dc j := rfl

private lemma shift_scale (n : V 4) (dg : Fin 4 → V 4) (dh : DH) (w : ℝ) :
    shift n (w • dg) (w • dh) = w • shift n dg dh := by
  ext i j
  simp only [shift, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_add w, Finset.mul_sum]
  congr 1
  · ring
  exact Finset.sum_congr rfl (by intros; ring)

lemma forms_scale (w : ℝ) (j : G1) :
    forms (scale1 w j) = scaleHK w (forms j) := by
  refine Prod.ext rfl ?_
  simp only [forms, dc_scale, scaleHK]
  rw [show (gauge (scale1 w j)).2 = w • (gauge j).2 from rfl, shift_scale,
    show sliceMetric ((scale1 w j).2 0) = w • sliceMetric (j.2 0) from rfl,
    smul_comm _ w, ← smul_sub, smul_comm _ w]
  rfl

/-! ## Primitive for changes of raw data -/

def dv (d : Pair) (x : V 3) : DH := fun i => pd i (fst d) x

lemma cd_zero : ContDiff ℝ ∞ (tx (n := 3) 0) := contDiff_const.tx contDiff_id

lemma dv_data (hg : Smooth g (tx 0 x)) : dv (data g) x = dc (frame g (tx 0 x)) := by
  have hd : DifferentiableAt ℝ (fst (data g)) x :=
    (hg.cd.comp x cd_zero.contDiffAt).sliceMetric.differentiableAt (by simp)
  ext i j k
  simp only [dv, dc, frame, sliceMetric_apply]
  rw [← pd_matrix_elem hd, ← pd_matrix_elem hg.diff]
  exact pd_tx_right (hg.diff.matrix_elem j.succ k.succ) i

def reset (g : Tensor) (d : Pair) (x : V 3) : G1 :=
  rebuild (gauge (frame g (tx 0 x))) (d x) (dv d x)

def delta (g : Tensor) (d : Pair) (x : V 3) : G1 := reset g d x - frame g (tx 0 x)

def primitive (g : Tensor) (d : Pair) : Tensor := fun p =>
  g p + ((delta g d (sp p)).1 + p 0 • (delta g d (sp p)).2 0)

lemma reset_value (d : Pair) :
    primitive g d (tx 0 x) = (reset g d x).1 := by
  simp [primitive, delta, frame]

lemma reset_time (hg : Smooth g (tx 0 x)) {d : Pair} (hu : Smooth (primitive g d) (tx 0 x)) :
    pd 0 (primitive g d) (tx 0 x) = (reset g d x).2 0 := by
  refine (hasDerivAt_tx_left hu.diff).unique ?_
  have h := (hasDerivAt_tx_left hg.diff).fun_add
    ((hasDerivAt_const 0 (delta g d x).1).fun_add
      ((hasDerivAt_id' (0:ℝ)).smul_const ((delta g d x).2 0)))
  erw [one_smul, zero_add, show pd 0 g (tx 0 x) + (delta g d x).2 0 = (reset g d x).2 0 from
    add_sub_cancel ..] at h
  simpa [primitive] using h

lemma primitive_col (d : Pair) (i) :
    primitive g d p i 0 = g p i 0 := by
  simp only [primitive, delta, reset, rebuild, gauge, frame, Prod.fst_sub, Prod.snd_sub,
    Pi.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply]
  have h (v : V 4) (m) : loom v m i 0 = v i := congrFun (loom_col v m) i
  simp [h]

lemma primitive_gauge (hg : Smooth g p) {d : Pair} (hu : Smooth (primitive g d) p) :
    gauge (frame (primitive g d) p) = gauge (frame g p) := by
  ext
  · exact primitive_col d _
  · simp only [gauge, frame, Matrix.col_apply]
    rw [← pd_matrix_elem hu.diff, ← pd_matrix_elem hg.diff]
    simp only [primitive_col]

lemma primitive_slice (d : Pair) :
    fst (data (primitive g d)) = fst d := by
  funext x
  rw [show fst (data (primitive g d)) x = sliceMetric (primitive g d (tx 0 x)) from rfl,
    reset_value]
  exact loom_slice ..

theorem data_primitive (hg : Smooth g (tx 0 x)) {d : Pair}
    (hu : Smooth (primitive g d) (tx 0 x)) (hs : Sliced (primitive g d (tx 0 x))) :
    data (primitive g d) x = d x := by
  refine Prod.ext (congrFun (primitive_slice d) x) ?_
  simp only [data, forms]
  rw [primitive_gauge hg hu, ← dv_data hu, show dv (data (primitive g d)) = dv d by
    funext y i; simp only [dv, primitive_slice]]
  have hot :
      sliceMetric ((frame (primitive g d) (tx 0 x)).2 0) =
      velocity (gauge (frame g (tx 0 x))) (d x) (dv d x) := by
    simp only [frame, reset_time hg hu]
    exact loom_slice ..
  rw [hot, velocity]
  rw [show loom (gauge (frame g (tx 0 x))).1 (d x).1 =
    (frame (primitive g d) (tx 0 x)).1 from (reset_value d).symm]
  have hn : sliceNormal (frame (primitive g d) (tx 0 x)).1 0 ≠ 0 := n_ne hs
  rw [smul_inv_smul₀ hn, add_sub_cancel_right, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem primitive_symm (hp : (g p).IsSymm) (hg : IsTensor g (tx 0 (sp p))) {d : Pair}
    (hd : ∀ᶠ y in 𝓝 (sp p), (d y).1.IsSymm ∧ (d y).2.IsSymm) :
    (primitive g d p).IsSymm := by
  have hv : ∀ i, (dv d (sp p) i).IsSymm := pd_symm (hd.mono (fun _ hy => hy.1))
  obtain ⟨hh, hk⟩ := hd.self_of_nhds
  simp only [primitive, delta, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  refine hp.add ((Matrix.IsSymm.sub ?_ hg.isSymm).add
    ((Matrix.IsSymm.sub ?_ (pd_symm hg.symm 0)).smul _))
  · exact loom_symm _ hh
  · exact loom_symm _ (velocity_symm _ hk hv)

structure Sheet (g : Tensor) (p : V 4) : Prop where
  sm : Smooth g p
  ns : ∀ᶠ q in 𝓝 p, Sliced (g q)

lemma sheet_basic (h : Basic 1 ∞ g p) : Sheet g p := ⟨h.near_cd, h.near_sliced⟩

lemma Sheet.eventually (h : Sheet g p) : ∀ᶠ q in 𝓝 p, Sheet g q :=
  (h.sm.eventually.and (eventually_eventually_nhds.mpr h.ns)).mono fun _ hq => ⟨hq.1, hq.2⟩
lemma Sheet.s (h : Sheet g p) : Sliced (g p) := h.ns.self_of_nhds
lemma Sheet.t (h : Sheet g p) : IsTensor g p := ⟨h.sm, h.ns.mono fun _ hs => hs.isSymm⟩
lemma Sheet.m (h : Sheet g p) : MetricHere g p := ⟨h.t, h.s.det_ne⟩

theorem reset_self (h : Sheet g (tx 0 x)) {d : Pair} (hd : d =ᶠ[𝓝 x] data g) :
    reset g d x = frame g (tx 0 x) := by
  have hv : dv d x = dv (data g) x := by
    funext i
    exact (show fst d =ᶠ[𝓝 x] fst (data g) from hd.fun_comp Prod.fst).pd_eq
  rw [reset, hd.eq_of_nhds, hv, dv_data h.sm]
  exact rebuild_forms h.s (pd_symm h.t.symm)

lemma primitive_self (h : Sheet g (tx 0 (sp p))) {d : Pair} (hd : d =ᶠ[𝓝 (sp p)] data g) :
    primitive g d p = g p := by
  rw [primitive, delta, reset_self h hd]; simp

section Regularity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E} {r : ℕ∞ω}

lemma of_ana {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : ContDiffAt ℝ ω f y) : Smooth f y :=
  (h.eventually (by simp)).mono fun _ hz => hz.of_le le_top

lemma cd_loom {v : E → V 4} {h : E → M₃} (hv : ContDiffAt ℝ r v y)
    (hh : ContDiffAt ℝ r h y) :
    ContDiffAt ℝ r (fun y => loom (v y) (h y)) y := by
  refine contDiffAt_matrix.mpr fun i j => ?_
  cases i using Fin.cases
  · exact contDiffAt_pi.mp hv j
  · cases j using Fin.cases
    · exact contDiffAt_pi.mp hv _
    · simp only [loom, Matrix.of_apply, Fin.cases_succ]
      exact hh.matrix_elem ..

lemma cd_gauge {j : E → G1} (hj : ContDiffAt ℝ r j y) :
    ContDiffAt ℝ r (fun y => gauge (j y)) y :=
  (hj.fst.matrix_col 0).prodMk (contDiffAt_pi.mpr fun i =>
    (contDiffAt_pi.mp hj.snd i).matrix_col 0)

lemma cd_shift {n : E → V 4} {dg : E → Fin 4 → V 4} {dh : E → DH}
    (hn : ContDiffAt ℝ r n y) (hg : ContDiffAt ℝ r dg y)
    (hh : ContDiffAt ℝ r dh y) :
    ContDiffAt ℝ r (fun y => shift (n y) (dg y) (dh y)) y := by
  rw [contDiffAt_pi] at hn hh
  simp only [contDiffAt_pi] at hg
  refine contDiffAt_matrix.mpr fun i j => ?_
  simp only [shift, Matrix.of_apply]
  exact ((hn 0).mul ((hg _ _).add (hg _ _))).add (.sum fun k _ =>
    (hn k.succ).mul ((((hh i).matrix_elem j k).add ((hh j).matrix_elem i k)).sub
      ((hh k).matrix_elem i j)))

lemma smooth_forms {j : G1} (hs : Sliced j.1) : Smooth forms j := by
  have hc : ContDiffAt ℝ ω (fun j => j) j := contDiffAt_id
  have hn := hc.fst.sliceNormal hs
  refine of_ana (hc.fst.sliceMetric.prodMk (contDiffAt_const.smul (𝕜' := ℝ)
    (((contDiffAt_pi.mp hn 0).smul (contDiffAt_pi.mp hc.snd 0).sliceMetric).sub
     (cd_shift hn (cd_gauge hc).snd ?_))))
  exact contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp hc.snd i.succ).sliceMetric

lemma smooth_frame (hg : Smooth g p) : Smooth (frame g) p :=
  hg.prodMk (Smooth.pi hg.pd)

lemma Sheet.smooth_data (hg : Sheet g (tx 0 x)) : Smooth (data g) x :=
  (smooth_forms hg.s).comp ((smooth_frame hg.sm).comp
    (Eventually.of_forall fun _ => cd_zero.contDiffAt))

lemma cd_rebuild {a : E → Gauge} {d : E → HK} {dh : E → DH}
    (ha : ContDiffAt ℝ r a y) (hd : ContDiffAt ℝ r d y)
    (hh : ContDiffAt ℝ r dh y) (hs : Sliced (loom (a y).1 (d y).1)) :
    ContDiffAt ℝ r (fun y => rebuild (a y) (d y) (dh y)) y := by
  have he := cd_loom ha.fst hd.fst
  have hn := he.sliceNormal hs
  refine he.prodMk (contDiffAt_pi.mpr fun i => cd_loom (contDiffAt_pi.mp ha.snd i) ?_)
  cases i using Fin.cases <;> simp only [Fin.cases_zero, Fin.cases_succ]
  · exact ((contDiffAt_pi.mp hn 0).inv (n_ne hs)).smul
      ((contDiffAt_const.smul (𝕜' := ℝ) hd.snd).add (cd_shift hn ha.snd hh))
  · exact contDiffAt_pi.mp hh _

lemma cd_scale1 {j : E → G1} {w : E → ℝ} (hw : ContDiffAt ℝ r w y)
    (hj : ContDiffAt ℝ r j y) :
    ContDiffAt ℝ r (fun y => scale1 (w y) (j y)) y :=
  hj.fst.prodMk (hw.smul hj.snd)

end Regularity

/-! ## Projecting the residual -/

def project (G : M₄) : M₄ →ₗ[ℝ] Src where
  toFun T :=
    let n := sliceNormal G
    let v := Tᵀ *ᵥ n
    let h := sliceMetric G
    (-2 * h.det * (v ⬝ᵥ n), h⁻¹ *ᵥ sp v)
  map_add' A B := by
    simp only [Matrix.transpose_add, Matrix.add_mulVec, add_dotProduct, mul_add,
      sp_add, Matrix.mulVec_add]; rfl
  map_smul' r A := by
    simp only [Matrix.transpose_smul, Matrix.smul_mulVec, smul_dotProduct,
      sp_smul, Matrix.mulVec_smul, RingHom.id_apply]
    exact Prod.ext (mul_left_comm _ r _) rfl

def probe (g : Tensor) (p : V 4) : Src := project (g p) (Q g p)

lemma det_h (hg : Sliced G) : (sliceMetric G).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp hg.sliceMetric_posDef.isUnit).ne_zero

lemma cd_project {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {g T : E → M₄} {y : E}
    (hg : ContDiffAt ℝ r g y) (ht : ContDiffAt ℝ r T y) (hs : Sliced (g y)) :
    ContDiffAt ℝ r (fun y => project (g y) (T y)) y := by
  have hn := hg.sliceNormal hs
  have hv := ht.matrix_transpose.matrix_mulVec hn
  exact ((contDiffAt_const.mul hg.sliceMetric.matrix_det).mul (hv.dotProduct hn)).prodMk
    ((hg.sliceMetric.matrix_inv (det_h hs)).matrix_mulVec hv.sp)

lemma smooth_project {a : M₄ × M₄} (hs : Sliced a.1) :
    Smooth (fun a => project a.1 a.2) a :=
  of_ana (cd_project contDiffAt_fst contDiffAt_snd hs)

private lemma van_project {T : M₄} (hs : Sliced G) (hp : project G T = 0) :
    Tᵀ *ᵥ sliceNormal G = 0 := by
  let v := Tᵀ *ᵥ sliceNormal G
  change v = 0
  have hv : v ⬝ᵥ sliceNormal G = 0 :=
    (mul_eq_zero.mp (show -2 * (sliceMetric G).det * (v ⬝ᵥ sliceNormal G) = 0
      from congrArg Prod.fst hp)).resolve_left (mul_ne_zero (by norm_num) (det_h hs))
  have hsp : sp v = 0 := by
    rw [← mulVec_inv_mulVec₀ (det_h hs) (sp v),
      show (sliceMetric G)⁻¹ *ᵥ sp v = 0 from congrArg Prod.snd hp, Matrix.mulVec_zero]
  have he : v = Pi.single 0 (v 0) := calc
    v = tx (v 0) (sp v) := (tx_sp v).symm
    _ = _ := by rw [hsp, tx_single_zero]
  rw [he, single_dotProduct] at hv
  rw [he, (mul_eq_zero.mp hv).resolve_right (n_ne hs), Pi.single_zero]

lemma shell_of_probe [CoreAPI] (hg : Sheet g p) (hp : probe g p = 0) : OnShell g p := by
  have h := van_project hg.s (T := Q g p) hp
  rw [(CoreAPI.tensor_Q hg.m).isSymm.eq, sliceNormal_eq, Matrix.mulVec_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hg.s.lapse_pos.ne')

lemma bil_proj (T : M₄) (v w : V 4) :
    Tᵀ *ᵥ v ⬝ᵥ w = bil T v w := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]; rfl

theorem Sheet.res [SecondAPI] (hg : Sheet g (tx 0 x)) (Λ : ℝ) :
    Res Λ (data g) x =
      project (g (tx 0 x)) (Coord.einstein g (tx 0 x) + Λ • g (tx 0 x)) := by
  obtain ⟨hh, hk⟩ := Coord.slice_gc (h := fst (data g)) (k := snd (data g))
    (hg.m.metric.of_le (by decide)) hg.s (Eventually.of_forall fun _ => rfl)
    ((cd_zero.continuous.continuousAt.eventually hg.ns).mono (fun _ hs => data_second hs))
  let v := (Coord.einstein g (tx 0 x) + Λ • g (tx 0 x))ᵀ *ᵥ sliceNormal (g (tx 0 x))
  rw [Res]
  change _ = (-2 * (fst (data g) x).det * (v ⬝ᵥ _), (fst (data g) x)⁻¹ *ᵥ sp v)
  have he (w) : v ⬝ᵥ w = _ := (bil_proj _ _ w)
  congr 1
  · rw [hh, he, add_bil, smul_bil, hg.s.sliceNormal_unit]
    ring
  · congr 1
    ext i
    rw [hk, show sp v i = v i.succ from rfl, ← dotProduct_single_one v, he, add_bil,
      smul_bil, hg.s.bil_sliceNormal]
    simp

lemma Sheet.data_good [SecondAPI] (hg : Sheet g (tx 0 x)) :
    (data g x).1.PosDef ∧ (data g x).2.IsSymm := by
  rw [data_second hg.s]
  exact ⟨hg.s.sliceMetric_posDef, Coord.second_symm (hg.m.metric.of_le (by decide))
    ((cd_zero.of_le (by decide)).contDiffAt) _⟩

def scale (r : ℝ) : Src →ₗ[ℝ] Src where
  toFun v := ((r^6)⁻¹ * v.1, r • v.2)
  map_add' v w := by simp [mul_add, smul_add]
  map_smul' s v := Prod.ext (mul_left_comm _ s _) (smul_comm _ s _)

lemma scale_inv_scale {r : ℝ} (hr : r ≠ 0) (v) : scale r⁻¹ (scale r v) = v := by
  change (((r⁻¹)^6)⁻¹ * ((r^6)⁻¹ * v.1), r⁻¹ • r • v.2) = v
  rw [inv_pow, inv_inv, mul_inv_cancel_left₀ (pow_ne_zero _ hr), inv_smul_smul₀ hr]

lemma cd_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {y : E} {r : E → ℝ} {v : E → Src}
    (hr : ContDiffAt ℝ k r y) (hv : ContDiffAt ℝ k v y) (hn : r y ≠ 0) :
    ContDiffAt ℝ k (fun y => scale (r y) (v y)) y :=
  (((hr.pow 6).inv (pow_ne_zero _ hn)).mul hv.fst).prodMk (hr.smul hv.snd)

lemma normal_scale (G : M₄) {r : ℝ} (hr : 0 < r) :
    sliceNormal ((r^2)⁻¹ • G) = r • sliceNormal G := by
  simp only [sliceNormal_eq, sliceLapse, mat_inv_real_smul, inv_inv, Matrix.smul_apply,
    smul_eq_mul, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
  rw [show (r^2 • G⁻¹).col 0 = r^2 • G⁻¹.col 0 from rfl, smul_smul, smul_smul]
  congr 1
  field_simp

lemma project_scale (G T : M₄) {r : ℝ} (hr : 0 < r) :
    project ((r^2)⁻¹ • G) T = scale r (project G (r^2 • T)) := by
  simp only [scale, project, LinearMap.coe_mk, AddHom.coe_mk, normal_scale G hr,
    show sliceMetric ((r^2)⁻¹ • G) = (r^2)⁻¹ • sliceMetric G from rfl,
    Matrix.det_smul, Fintype.card_fin, mat_inv_real_smul, inv_inv, Matrix.smul_mulVec,
    Matrix.transpose_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, sp_smul, smul_smul]
  congr 1
  ring

theorem phys_res [SecondAPI] [CoreAPI] (hg : Sheet g (tx 0 x)) (hz : 0 < z (tx 0 x))
    {γ : Tensor} (hs : Sheet γ (tx 0 x)) (he : γ =ᶠ[𝓝 (tx 0 x)] phys 1 g) :
    Res (-3) (data γ) x = scale (z (tx 0 x)) (probe g (tx 0 x)) := by
  rw [hs.res, Coord.einstein_congr he, he.eq_of_nhds, probe, CoreAPI.phys_Q hg.m hz.ne',
    sub_eq_add_neg, neg_smul]
  exact project_scale _ _ hz

/-! ## Differential at empty -/

lemma post_deriv {E F D : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : E → F} {L : E → F →ₗ[ℝ] D} {x : E}
    (hz : f x = 0) (hf : DifferentiableAt ℝ f x)
    (hl : ∀ v, DifferentiableAt ℝ (fun y : E × F => L y.1 y.2) (x, v)) (u : E) :
    fderiv ℝ (fun y => L y (f y)) x u = L x (fderiv ℝ f x u) := by
  let r := fun t : ℝ => x + t • u
  have hr : HasDerivAt r u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have he : r 0 = x := by simp [r]
  have hd : DifferentiableAt ℝ (fun y => L y (f y)) x :=
    (hl (f x)).comp (f := fun y => (y, f y)) x (differentiableAt_id.prodMk hf)
  rw [← he] at hd hf ⊢
  refine (hd.hasFDerivAt.comp_hasDerivAt _ hr).unique ?_
  rw [hasDerivAt_iff_tendsto_slope]
  have hk := (tendsto_nhdsWithin_of_tendsto_nhds hr.continuousAt).prodMk_nhds
    (hasDerivAt_iff_tendsto_slope.mp (hf.hasFDerivAt.comp_hasDerivAt _ hr))
  rw [he] at hk ⊢
  refine ((hl _).continuousAt.tendsto.comp hk).congr (fun t => ?_)
  simp [Function.comp, slope, he, hz]

def scan (p : V 4) : Src →ₗ[ℝ] V 4 where
  toFun v :=
    let h := sliceMetric (emptyMetric p)
    tx ((-2 * h.det)⁻¹ * v.1) (h *ᵥ v.2)
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add, mul_add, Matrix.mulVec_add, tx_add]
  map_smul' r v := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
    rw [mul_left_comm _ r, Matrix.mulVec_smul, tx_smul]

abbrev Bundle := V 4 × J

def meter (b : Bundle) : M₄ →ₗ[ℝ] V 4 := (scan b.1).comp (project b.2.1)

def sense (b : Bundle) : V 4 := meter b (op b.1 b.2)

section

variable [EmptyAPI]

lemma sheet_empty (hp : rad (sp p) ≤ π / 2) : Sheet emptyMetric p :=
  sheet_basic (EmptyAPI.valid hp).toBasic

lemma smooth_scan {a : V 4 × Src} (hp : Sliced (emptyMetric a.1)) :
    Smooth (fun a => scan a.1 a.2) a := by
  have hc : ContDiff ℝ ∞ (fun a : V 4 × Src => sliceMetric (emptyMetric a.1)) :=
    (EmptyAPI.smooth.comp contDiff_fst).sliceMetric
  refine (hc.matrix_det.continuous.continuousAt.eventually_ne (det_h hp)).mono fun y hy => ?_
  exact (((contDiffAt_const.mul hc.matrix_det.contDiffAt).inv
      (mul_ne_zero (by norm_num : (-2:ℝ) ≠ 0) hy)).mul contDiffAt_snd.fst).tx
    (hc.contDiffAt.matrix_mulVec contDiffAt_snd.snd)

lemma smooth_meter {y : Bundle × M₄} (hp : Sliced (emptyMetric y.1.1)) (hs : Sliced y.1.2.1) :
    Smooth (fun y => meter y.1 y.2) y := by
  have hc : ContDiffAt ℝ ω (fun y => y) y := contDiffAt_id
  have hf := of_ana (hc.fst.fst.prodMk (cd_project hc.fst.snd.fst hc.snd hs))
  exact Smooth.comp (f := fun y : Bundle × M₄ => (y.1.1, project y.1.2.1 y.2))
    (smooth_scan hp) hf

lemma smooth_sense [CoreAPI] {y : Bundle} (hp : Sliced (emptyMetric y.1)) (hs : Sliced y.2.1) :
    Smooth sense y :=
  Smooth.comp (f := fun y : Bundle => (y, op y.1 y.2)) (smooth_meter hp hs)
    ((of_ana contDiffAt_id).prodMk (CoreAPI.smooth_op _ _ hs.det_ne))

lemma empty_normal (hs : Sliced (emptyMetric p)) :
    sliceNormal (emptyMetric p) = Pi.single 0 1 := by
  have h := EmptyAPI.time p
  rw [tx_single_zero] at h
  have he : (emptyMetric p)⁻¹.col 0 = -(Pi.single 0 1) := by
    rw [← Matrix.mulVec_single_one]
    nth_rw 1 [show (Pi.single 0 1 : V 4) = -(emptyMetric p *ᵥ Pi.single 0 1) by
      rw [h, neg_neg]]
    rw [Matrix.mulVec_neg, inv_mulVec_mulVec₀ hs.det_ne]
  have h0 : (emptyMetric p)⁻¹ 0 0 = -1 := by
    simpa using congrFun he 0
  simp [sliceNormal_eq, sliceLapse, h0, he]

lemma scan_project (hs : Sliced (emptyMetric p)) {T : M₄} (ht : T.IsSymm) :
    scan p (project (emptyMetric p) T) = T.col 0 := by
  simp only [scan, project, LinearMap.coe_mk, AddHom.coe_mk, ht.eq, empty_normal hs,
    Matrix.mulVec_single_one, dotProduct_single_one, mulVec_inv_mulVec₀ (det_h hs)]
  rw [inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) (det_h hs)), tx_sp]

theorem sense_lin [CoreAPI] (hp : rad (sp p) ≤ π / 2) {h : Tensor} (hh : IsTensor h p) :
    fderiv ℝ sense (pack emptyMetric p) (increment h p) =
      (lin emptyMetric h p).col 0 := by
  have he := sheet_empty hp
  have hs : Smooth (Function.uncurry op) (pack emptyMetric p) :=
    CoreAPI.smooth_op _ _ he.s.det_ne
  refine (post_deriv (x := pack emptyMetric p) (f := Function.uncurry op) (L := meter) (CoreAPI.Q_empty hp)
    hs.diff (fun v => (smooth_meter (y := (pack emptyMetric p, v)) he.s he.s).diff) (increment h p)).trans ?_
  refine (congrArg (meter _) (lin_eq (h := h) hs).symm).trans ?_
  exact scan_project he.s (CoreAPI.tensor_lin he.m hh).isSymm

end

/-! ## Weighted residual identity

Set `v = encode (data g)`. For weights w (distance from center) or
w=z, we express, on the slice,

  `(w/z)^2 probe = w^2 L v + lower(w, base, U)`

where base needs only gauge data, and U is the weighted jet used by
the radial solver. Lower order terms are smooth in those slots through
the endpoints. This is by the explicit compact Einstein operator
differing from z² times compact-metric Einstein by terms of order at
most one; the Einstein part projects to ordinary constraints by
Gauss-Codazzi. Then use the constraint change of variables identity,
homogeneous. We reconstruct lower order spacetime jet slots from U.

First the extras from conformal compactification.
-/

section Extra
open Ext

def wHess (s : ℝ) (p : V 4) (j : G1) : M₄ :=
  Matrix.of fun a b =>
    s * (z p * pd a (pd b z) p) - ∑ i, EE.christ j.1⁻¹ j.2 i a b * dz p i

def extra (s : ℝ) (p : V 4) (j : G1) : M₄ :=
  let u := j.1⁻¹
  let μ := dz p ⬝ᵥ (u *ᵥ dz p)
  let T := wHess s p j
  s • ((2 : ℝ) • T + (s * (3 * (μ - 1)) - 2 * EE.pair u T) • j.1)

lemma wHess_eq (s : ℝ) (g : Tensor) (p : V 4) :
    wHess s p (scale1 (s * z p) (frame g p)) = s • hess p (jet g p) := by
  ext i j
  rw [Matrix.smul_apply, wHess, hess, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, mul_sub]
  rw [show (scale1 (s * z p) (frame g p)).2 = s • (jet g p).2.1 by
    simp only [scale1, mul_smul]; rfl]
  simp only [(EE.christ_linear _).map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rfl

lemma jet_E (hg : Sheet g p) :
    EE.einstein 0 (g p) (g p)⁻¹ (jet g p).2.1 (jet g p).2.2 =
      z p ^ 2 • Coord.einstein g p := by
  have h : Cal.niceM g p := Cal.niceM_real.mpr hg.sm
  have he := EE.Spot.einstein_real h hg.s.det_ne 0
  rw [zero_smul, add_zero, EE.Spot.einstein, funext (EE.Spot.dm_real h),
    funext (fun i => funext (EE.Spot.ddm_real h i))] at he
  rw [← he, ← EE.einstein_rescale (one_mul 1), mul_zero, one_smul, one_smul,
    one_mul, one_mul]
  rfl

lemma Sheet.shiftQ (hg : Sheet g p) (s : ℝ) :
    s^2 • Q g p =
      (s * z p)^2 • Coord.einstein g p + extra s p (scale1 (s * z p) (frame g p)) := by
  simp only [Q, op, extra, wHess_eq, EE.pair_smul, show (jet g p).1 = g p from rfl,
    jet_E hg]
  simp only [scale1, frame]
  module

lemma cd_extra [CoreAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E} {s : E → ℝ} {p : E → V 4} {j : E → G1}
    (hs : ContDiffAt ℝ ∞ s y) (hp : ContDiffAt ℝ ∞ p y) (hj : ContDiffAt ℝ ∞ j y)
    (hd : (j y).1.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => extra (s y) (p y) (j y)) y := by
  have hu := hj.fst.matrix_inv hd
  have hz := CoreAPI.smooth_z
  have h1 (i) : ContDiff ℝ ∞ (pd i z) := hz.pd i (by simp)
  have hd : ContDiffAt ℝ ∞ (fun y => dz (p y)) y :=
    contDiffAt_pi.mpr fun i => (h1 i).contDiffAt.comp y hp
  have hm := hd.dotProduct (hu.matrix_mulVec hd)
  have ht : ContDiffAt ℝ ∞ (fun y => wHess (s y) (p y) (j y)) y := by
    refine contDiffAt_matrix.mpr fun a b => ?_
    have hh (a b c) := (contDiffAt_pi.mp hj.snd a).matrix_elem b c
    simp only [wHess, Matrix.of_apply, EE.christ]
    exact (hs.mul ((hz.contDiffAt.comp y hp).mul
      (((h1 b).pd a (by simp)).contDiffAt.comp y hp))).sub (.sum fun i _ =>
        (contDiffAt_const.mul (.sum fun k _ =>
          (hu.matrix_elem i k).mul (((hh a b k).add (hh b a k)).sub (hh k a b)))).mul
          (contDiffAt_pi.mp hd i))
  unfold extra
  refine hs.smul ((contDiffAt_const.smul (𝕜' := ℝ) ht).add
    (((hs.mul (contDiffAt_const.mul (hm.sub contDiffAt_const))).sub
      (contDiffAt_const.mul ?_)).smul hj.fst))
  exact ContDiffAt.sum fun i _ => .sum fun k _ =>
    (hu.matrix_elem i k).mul (ht.matrix_elem i k)

end Extra

section Encoding
open Constraint.Change

def wire (g : Tensor) : Pair := encode (data g)
abbrev Slot := Change.Jet
def weight (w : ℝ) (u : Slot) : Slot := (scaleHK w u.1, w • u.2)
def feed (u : Slot) : DH := fun i => fderiv ℝ fromH u.1.1 (u.2 i)

lemma feed_weight (w : ℝ) (u : Slot) :
    feed (weight w u) = w • feed u := by
  funext i; simp [feed, weight, scaleHK]

lemma decode_scale (w : ℝ) (d : HK) : dec (scaleHK w d) = scaleHK w (dec d) := by
  simp only [dec, scaleHK, fromK, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul,
    smul_eq_mul, mul_div_assoc, mul_smul, smul_sub]

lemma gamma_scale (w : ℝ) (h : M₃) (dh : DH) :
    gamma h (w • dh) = w • gamma h dh := by
  ext i a b
  simp only [gamma, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, ← mul_add,
    ← mul_sub]
  simp only [mul_left_comm _ w, ← Finset.mul_sum]

lemma lowScalar_scale (w : ℝ) (h : M₃) (dh : DH) (Γ) :
    lowScalar h (w • dh) (w • Γ) = w ^ 2 * lowScalar h dh Γ := by
  simp only [lowScalar, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (a b) : w * a * (w * b) = w^2 * (a * b) := by ring
  simp only [he, ← mul_sub, ← Finset.mul_sum]
  ring

lemma extrinsic_scale (w : ℝ) (h k : M₃) :
    extrinsic 0 h (w • k) = w^2 * extrinsic 0 h k := by
  simp only [extrinsic, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  ring

lemma lowMom_scale (w : ℝ) (k : M₃) (Γ) :
    lowMom (w • k) (w • Γ) = w^2 • lowMom k Γ := by
  ext i
  have he (a b) : w * a * (w * b) = w^2 * (a * b) := by ring
  simp only [lowMom, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, he, ← mul_add,
    ← Finset.mul_sum]

lemma lower_scale (w : ℝ) (u : Slot) :
    lower 0 (weight w u) = w^2 • lower 0 u := by
  unfold lower
  have he := feed_weight w u
  unfold feed at he
  rw [he]
  simp only [weight, decode_scale, gamma_scale]
  simp only [scaleHK, lowScalar_scale, lowMom_scale, extrinsic_scale, ← mul_add]
  rfl

lemma Sheet.det_data (hg : Sheet g (tx 0 x)) : 0 < (data g x).1.det :=
  hg.s.sliceMetric_posDef.det_pos

lemma Sheet.det_wire (hg : Sheet g (tx 0 x)) : 0 < (wire g x).1.det :=
  (toH_posDef hg.s.sliceMetric_posDef).det_pos

lemma Sheet.dec_wire (hg : Sheet g (tx 0 x)) : dec (wire g x) = data g x :=
  dec_enc hg.det_data

lemma Sheet.decode_germ (hg : Sheet g (tx 0 x)) : decode (wire g) =ᶠ[𝓝 x] data g :=
  (cd_zero.continuous.continuousAt.eventually hg.eventually).mono fun _ hy => hy.dec_wire

lemma Sheet.symm_wire [SecondAPI] (hg : Sheet g (tx 0 x)) :
    (wire g x).1.IsSymm ∧ (wire g x).2.IsSymm :=
  have hs : (data g x).1.IsSymm := hg.s.isSymm.submatrix _
  ⟨hs.inv.smul _, toK_symm hs hg.data_good.2⟩

lemma symm_dec {d : HK} (hh : d.1.IsSymm) (hk : d.2.IsSymm) :
    (dec d).1.IsSymm ∧ (dec d).2.IsSymm :=
  have hs : (dec d).1.IsSymm := hh.inv.smul _
  ⟨hs, fromK_symm hs hk⟩

lemma cd_fromH {h : M₃} (hd : 0 < h.det) : ContDiffAt ℝ ω fromH h :=
  (contDiffAt_id.matrix_det.sqrt hd.ne').smul (contDiffAt_id.matrix_inv hd.ne')

lemma smooth_feed {u : Slot} (hu : 0 < u.1.1.det) : Smooth feed u :=
  of_ana (contDiffAt_pi.mpr fun i =>
    (((cd_fromH hu).fderiv_right le_top).comp u contDiffAt_fst.fst).clm_apply
      (contDiffAt_pi.mp contDiffAt_snd i))

variable [Change.API]

omit [Change.API] in
lemma det_open {d : HK} (hd : 0 < d.1.det) : ∀ᶠ d' in 𝓝 d, 0 < d'.1.det :=
  continuous_fst.matrix_det.continuousAt.eventually (lt_mem_nhds hd)

lemma smooth_enc {d : HK} (hd : 0 < d.1.det) : Smooth enc d :=
  (det_open hd).mono fun _ => Change.API.enc

lemma smooth_dec {d : HK} (hd : 0 < d.1.det) : Smooth dec d :=
  (det_open hd).mono fun _ => Change.API.dec

lemma Sheet.smooth_wire (hg : Sheet g (tx 0 x)) : Smooth (wire g) x :=
  (smooth_enc hg.det_data).comp hg.smooth_data

lemma Sheet.feed_jet (hg : Sheet g (tx 0 x)) :
    feed (Change.jet (wire g) x) = dc (frame g (tx 0 x)) := by
  rw [← dv_data hg.sm]
  funext i
  have he : fromH ∘ fst (wire g) =ᶠ[𝓝 x] fst (data g) :=
    hg.decode_germ.fun_comp Prod.fst
  exact (pd_comp (f := fst (wire g)) ((cd_fromH hg.det_wire).differentiableAt (by simp))
    hg.smooth_wire.diff.fst).symm.trans he.pd_eq

end Encoding

abbrev Payload := ℝ × V 4 × Gauge × Slot

def unpack (a : Gauge) (u : Slot) : G1 := rebuild a (dec u.1) (feed u)

/-- Lower-order function for weighted wire unknowns. -/
def reaction (q : Payload) : Src :=
  let j := unpack q.2.2.1 q.2.2.2
  Change.lower 0 q.2.2.2 + project j.1 (extra q.1 q.2.1 j)

def payload (s w : ℝ) (g : Tensor) (x : V 3) : Payload :=
  (s, tx 0 x, gauge (scale1 w (frame g (tx 0 x))), weight w (Change.jet (wire g) x))

lemma Sheet.unpack_weight [Change.API] (hg : Sheet g (tx 0 x)) (w : ℝ) :
    unpack (gauge (scale1 w (frame g (tx 0 x)))) (weight w (Change.jet (wire g) x)) =
      scale1 w (frame g (tx 0 x)) := by
  rw [unpack, feed_weight, hg.feed_jet, ← dc_scale]
  simp only [weight, Change.jet, decode_scale, hg.dec_wire]
  rw [show scaleHK w (data g x) = forms (scale1 w (frame g (tx 0 x))) from
    (forms_scale w _).symm]
  exact rebuild_forms hg.s (fun i => (pd_symm hg.t.symm i).smul w)

theorem Sheet.wire_eq [SecondAPI] [Change.API] (hg : Sheet g (tx 0 x)) {w s : ℝ}
    (hw : w = s * z (tx 0 x)) :
    s^2 • probe g (tx 0 x) =
      w^2 • L (wire g) x + reaction (payload s w g x) := by
  have hres := hg.res 0
  rw [zero_smul, add_zero] at hres
  rw [Change.API.identity_at _
    ((cd_zero.continuous.continuousAt.eventually hg.eventually).mono fun _ hy => hy.data_good)
    (hg.smooth_data.cd.of_le (by decide))] at hres
  rw [probe, ← map_smul, hg.shiftQ, ← hw, map_add, map_smul, ← hres, smul_add, add_assoc]
  simp only [reaction, payload, hg.unpack_weight, lower_scale]
  rfl

section

variable {E F D : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {y : E}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Smooth.mfst {f : E → F × D} (h : Smooth f y) :
    Smooth (fun y => (f y).1) y := h.mono fun _ hz => hz.fst

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Smooth.msnd {f : E → F × D} (h : Smooth f y) :
    Smooth (fun y => (f y).2) y := h.mono fun _ hz => hz.snd

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Smooth.mpost {f : E → F} {g : F → D}
    (hf : Smooth f y) (hg : Smooth g (f y)) :
    Smooth (fun y => g (f y)) y := hg.comp hf

lemma sm_rebuild {a : E → Gauge} {d : E → HK} {dh : E → DH}
    (ha : Smooth a y) (hd : Smooth d y) (hh : Smooth dh y)
    (hs : Sliced (loom (a y).1 (d y).1)) :
    Smooth (fun y => rebuild (a y) (d y) (dh y)) y := by
  refine Smooth.comp (g := fun z : Gauge × HK × DH => rebuild z.1 z.2.1 z.2.2) ?_
    (ha.prodMk (hd.prodMk hh))
  exact of_ana (cd_rebuild contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd hs)

lemma sm_extra [CoreAPI] {s : E → ℝ} {p : E → V 4} {j : E → G1}
    (hs : Smooth s y) (hp : Smooth p y) (hj : Smooth j y)
    (hd : (j y).1.det ≠ 0) :
    Smooth (fun y => extra (s y) (p y) (j y)) y := by
  exact (hs.and (hp.and (hj.and
    (hj.cd.fst.matrix_det.continuousAt.eventually_ne hd)))).mono
    fun _ ⟨a, b, c, d⟩ => cd_extra a b c d

lemma sm_lower [Change.API] {u : Slot} (hu : 0 < u.1.1.det) :
    Smooth (Change.lower 0) u :=
  (continuous_fst.continuousAt.eventually (det_open hu)).mono fun _ hd =>
    Change.API.lower 0 hd

lemma sm_reaction [Change.API] [CoreAPI] {q : Payload}
    (hd : 0 < q.2.2.2.1.1.det) (hs : Sliced (unpack q.2.2.1 q.2.2.2).1) :
    Smooth reaction q := by
  have hq : Smooth (fun y => y) q := of_ana contDiffAt_id
  have ha := hq.msnd.msnd.mfst
  have hu := hq.msnd.msnd.msnd
  have hj : Smooth (fun q => unpack q.2.2.1 q.2.2.2) q :=
    sm_rebuild ha (hu.mfst.mpost (smooth_dec hd))
      (hu.mpost (smooth_feed hd)) hs
  refine (hu.mpost (sm_lower hd)).add ?_
  have he := sm_extra hq.mfst hq.msnd.mfst hj hs.det_ne
  exact (hj.mfst.prodMk he).mpost (smooth_project hs)

lemma Sheet.sm_payload [Change.API] [CoreAPI] (hg : Sheet g (tx 0 x)) (s w : ℝ) :
    Smooth reaction (payload s w g x) := by
  apply sm_reaction
  · exact hg.det_wire
  · simp only [payload, hg.unpack_weight]
    exact hg.s

end

/-! ## The two radial problems -/

private lemma socket_cut {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hk : IsCompact K) {f : E → F} (hf : ∀ y ∈ K, Smooth f y) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ y ∈ K, g =ᶠ[𝓝 y] f) ∧ (∀ y, f y = 0 → g y = 0) := by
  obtain ⟨r, hr⟩ := hk.isBounded.subset_ball 0
  let U := {y | Smooth f y} ∩ Metric.ball 0 r
  have ho : IsOpen U :=
    (isOpen_iff_mem_nhds.mpr fun _ hy => Smooth.eventually hy).inter Metric.isOpen_ball
  obtain ⟨w, hw, _, h1, h0⟩ := PDE.exists_contDiff_cutoff_of_isClosed hk.isClosed
    ho.isClosed_compl (Set.disjoint_left.mpr fun y hy h => h ⟨hf y hy, hr hy⟩)
  refine ⟨fun y => w y • f y, contDiff_iff_contDiffAt.mpr fun y => ?_,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) r) ?_,
    fun y hy => ?_, fun y hy => by simp [hy]⟩
  · by_cases h : y ∈ U
    · exact hw.contDiffAt.smul (Smooth.cd h.1)
    refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
    exact (h0.filter_mono (nhds_le_nhdsSet (show y ∈ Uᶜ from h))).mono fun _ hw => by
      simp [hw]
  · intro y hy
    by_cases h : y ∈ U
    · exact Metric.ball_subset_closedBall h.2
    have hw := (h0.filter_mono (nhds_le_nhdsSet (show y ∈ Uᶜ from h))).self_of_nhds
    exact (hy (by simp [hw])).elim
  · exact (h1.filter_mono (nhds_le_nhdsSet hy)).mono fun _ hw => by simp [hw]

open Radial

abbrev Roll := V 4 × G1 × Slot
abbrev Plug := (ℝ × Roll) × Slot

def roll (g : Tensor) (x : V 3) : Roll :=
  (tx 0 x, frame g (tx 0 x), Change.jet (wire g) x)

def ratio : Side → ℝ → V 4 → ℝ
  | .center, w, p => w / z p
  | .wall, _, _ => 1

def ratioX (s : Side) (x : V 3) : ℝ := ratio s (s.w x) (tx 0 x)

def plug (s : Side) (g : Tensor) (du : Slot) (x : V 3) : Plug :=
  ((s.w x, roll g x), du)

def upload (s : Side) (b : Plug) : Payload :=
  let w := b.1.1
  let r := b.1.2
  (ratio s w r.1, r.1, gauge (scale1 w r.2.1), weight w r.2.2 + b.2)

def kick (s : Side) : Lower Roll :=
  fun b => reaction (upload s b) - reaction (upload s (b.1, 0))

variable {s : Side}

lemma upload_zero (s : Side) (g : Tensor) (x : V 3) :
    upload s (plug s g 0 x) = payload (ratioX s x) (s.w x) g x := by
  simp only [upload, plug, add_zero]
  rfl

lemma center_short (hx : x ∈ Side.center.D) : rad x < π / 2 :=
  lt_of_le_of_lt (show rad x ≤ 0.7 from hx) (by linarith [Real.two_le_pi])

lemma center_z (hx : x ∈ Side.center.D) : 0 < z (tx 0 x) :=
  z_pos (by rw [sp_tx]; exact center_short hx)

lemma D_ball (hx : x ∈ s.D) : rad x ≤ π / 2 := by
  cases s
  · exact (center_short hx).le
  · exact hx.2

lemma goal_D (hx : x ∈ s.goal) : x ∈ s.D := by
  cases s
  · exact hx.2.le.trans (by norm_num)
  · exact ⟨le_trans (by norm_num) hx.1.le, hx.2.le⟩

lemma ratio_mul (hx : x ∈ s.D) : s.w x = ratioX s x * z (tx 0 x) := by
  cases s
  · exact (div_mul_cancel₀ _ (center_z hx).ne').symm
  · simp [ratioX, ratio, z_eq, Side.w]

lemma ratio_pos (hx : x ∈ s.goal) : 0 < ratioX s x := by
  cases s
  · exact div_pos hx.1 (center_z (goal_D hx))
  · exact zero_lt_one

lemma sm_factor [CoreAPI] (hx : x ∈ s.D) : Smooth (fun y => ratioX s y ^ 2) x := by
  cases s
  · simp only [ratioX, ratio, Side.w, div_pow]
    have hz := CoreAPI.smooth_z.comp cd_zero
    exact (hz.continuous.continuousAt.eventually_ne (center_z hx).ne').mono fun _ hy =>
      contDiff_sq_rad.contDiffAt.div (hz.contDiffAt.pow _) (pow_ne_zero _ hy)
  · simp only [ratioX, ratio]; exact of_ana contDiffAt_const

lemma cont_w (s : Side) : Continuous s.w := by
  cases s
  · exact continuous_rad
  · exact Real.continuous_cos.comp continuous_rad

lemma smooth_wirejet {d : Pair} (hd : Smooth d x) : Smooth (Change.jet d) x :=
  hd.prodMk (Smooth.pi hd.mfst.pd)

lemma Sheet.sm_roll [Change.API] (hg : Sheet g (tx 0 x)) : Smooth (roll g) x :=
  have ht : Smooth (tx 0) x := Eventually.of_forall fun _ => cd_zero.contDiffAt
  ht.prodMk ((ht.mpost (smooth_frame hg.sm)).prodMk (smooth_wirejet hg.smooth_wire))

lemma cd_weight : ContDiff ℝ ∞ (fun y : ℝ × Slot => weight y.1 y.2) :=
  (contDiff_snd.fst.fst.prodMk (contDiff_fst.smul contDiff_snd.fst.snd)).prodMk
    (contDiff_fst.smul contDiff_snd.snd)

lemma sm_upload [CoreAPI] (hx : x ∈ s.D) (g : Tensor) :
    Smooth (upload s) (plug s g 0 x) := by
  let b := plug s g 0 x
  have hr : Smooth (fun b : Plug => ratio s b.1.1 b.1.2.1) b := by
    dsimp only [b]
    cases s
    · have hz : ContDiff ℝ ∞ (fun b : Plug => z b.1.2.1) :=
        CoreAPI.smooth_z.comp contDiff_fst.snd.fst
      have hn : z (plug Side.center g 0 x).1.2.1 ≠ 0 := (center_z hx).ne'
      exact (hz.continuous.continuousAt.eventually_ne hn).mono fun _ hy =>
        contDiffAt_fst.fst.div hz.contDiffAt hy
    · simp only [ratio]; exact of_ana contDiffAt_const
  refine hr.mono fun y hy => hy.prodMk (contDiffAt_fst.snd.fst.prodMk
    ((cd_gauge (cd_scale1 contDiffAt_fst.fst contDiffAt_fst.snd.snd.fst)).prodMk
      (ContDiffAt.add ?_ contDiffAt_snd)))
  exact (cd_weight.comp (contDiff_fst.fst.prodMk contDiff_fst.snd.snd.snd)).contDiffAt

lemma sm_kick [Change.API] [CoreAPI] (hx : x ∈ s.D) (hg : Sheet g (tx 0 x)) :
    Smooth (kick s) (plug s g 0 x) := by
  have h : Smooth (reaction ∘ upload s) (plug s g 0 x) := by
    refine (sm_upload hx g).mpost ?_
    rw [upload_zero]
    exact hg.sm_payload ..
  refine h.sub ?_
  have hc : Smooth (fun b : Plug => ((b.1, 0) : Plug)) (plug s g 0 x) :=
    of_ana (contDiffAt_fst.prodMk contDiffAt_const)
  exact hc.mpost h

/-- Marching solver and exactness range, one for each end. -/
structure Engine (s : Side) where
  kickCut : Lower Roll
  solve : Solver Roll
  full (x : V 3) (hx : x ∈ s.D) : kickCut =ᶠ[𝓝 (plug s emptyMetric 0 x)] kick s
  law : Law s kickCut solve

lemma sheet_D [EmptyAPI] (hx : x ∈ s.D) : Sheet emptyMetric (tx 0 x) :=
  sheet_empty (by rw [sp_tx]; exact D_ball hx)

lemma engine [Change.API] [CoreAPI] [EmptyAPI] [Radial.API] (s : Side) : Nonempty (Engine s) := by
  have hc : IsCompact (plug s emptyMetric 0 '' s.D) :=
    s.compact.image_of_continuousOn fun _ hx =>
      (((cont_w s).continuousAt.prodMk (sheet_D hx).sm_roll.cd.continuousAt).prodMk
        continuousAt_const).continuousWithinAt
  obtain ⟨f, hf, hk, he, hz⟩ := socket_cut hc (f := kick s) (by
    rintro _ ⟨x, hx, rfl⟩; exact sm_kick hx (sheet_D hx))
  obtain ⟨solve, h⟩ := Radial.API.exists_solver s f hf hk (fun p => hz _ (sub_self _))
  exact ⟨f, solve, fun _ hx => he _ ⟨_, hx, rfl⟩, h⟩

section
variable {v u r : Pair}

private lemma pd_sum {f g h : V 3 → M₃}
    (hf : Smooth f x) (hg : Smooth g x) (he : h =ᶠ[𝓝 x] f + g) (i) :
    pd i h =ᶠ[𝓝 x] pd i f + pd i g :=
  (he.pd i).trans ((hf.eventually.and hg.eventually).mono fun _ hy =>
    pd_add hy.1.diff hy.2.diff)

lemma sum_L (hv : Smooth v x) (hu : Smooth u x) (he : r =ᶠ[𝓝 x] v + u) :
    L r x = L v x + L u x := by
  have h1 (i j) :=
    (pd_sum (hv.mfst.pd j) (hu.mfst.pd j)
      (pd_sum hv.mfst hu.mfst (h := fst r) (he.fun_comp Prod.fst) j) i).eq_of_nhds
  have h2 (i) :=
    (pd_sum hv.msnd hu.msnd (h := snd r) (he.fun_comp Prod.snd) i).eq_of_nhds
  simp only [L, h1, h2, Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib]
  rfl

lemma sum_first (hv : Smooth v x) (hu : Smooth u x) (he : r =ᶠ[𝓝 x] v + u) (s : Side) :
    s.first r x = s.first v x + s.first u x := by
  have h (i) :=
    (pd_sum hv.mfst hu.mfst (h := fst r) (he.fun_comp Prod.fst) i).eq_of_nhds
  simp only [Side.first, he.eq_of_nhds, Change.jet, h, Pi.add_apply,
    Prod.fst_add, Prod.snd_add, smul_add]
  refine Prod.ext rfl ?_
  funext i
  exact smul_add (s.w x) (pd i (fst v) x) (pd i (fst u) x)

end

def request (s : Side) (g : Tensor) : Source :=
  fun x => -(ratioX s x ^ 2 • probe g (tx 0 x))

lemma gauge_scale (w : ℝ) (j : G1) :
    gauge (scale1 w j) = ((gauge j).1, w • (gauge j).2) := rfl

lemma upload_add {g' : Tensor} {u : Pair}
    (ha : gauge (frame g' (tx 0 x)) = gauge (frame g (tx 0 x)))
    (hs : s.first (wire g') x = s.first (wire g) x + s.first u x) :
    upload s (plug s g (s.first u x) x) =
      payload (ratioX s x) (s.w x) g' x := by
  simp only [upload, plug, payload, roll, ratioX, gauge_scale, ha]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hs.symm))

/-- If the kick fires as-is, the radial solution cancels the probe. -/
theorem fire [SecondAPI] [Change.API] (hx : x ∈ s.goal) {g' : Tensor}
    (hg : Sheet g (tx 0 x)) (hg' : Sheet g' (tx 0 x))
    {Φ : Lower Roll} {f : Source} {u : Pair}
    (hu : Solution s Φ (roll g) f u)
    (ha : gauge (frame g' (tx 0 x)) = gauge (frame g (tx 0 x)))
    (he : wire g' =ᶠ[𝓝 x] wire g + u) (hf : f x = request s g x)
    (hk : Φ (plug s g (s.first u x) x) = kick s (plug s g (s.first u x) x)) :
    probe g' (tx 0 x) = 0 := by
  have hv := hg.smooth_wire
  have hd : Smooth u x := Eventually.of_forall fun _ => hu.cd.contDiffAt
  have h := hu.solves x hx
  change _ = _ - Φ (plug s g (s.first u x) x) at h
  rw [hk, kick, upload_add ha (sum_first hv hd he s),
    show ((plug s g (s.first u x) x).1, 0) = plug s g 0 x from rfl, upload_zero,
    hf, request, hg.wire_eq (ratio_mul (goal_D hx))] at h
  suffices hh : ratioX s x ^ 2 • probe g' (tx 0 x) = 0 from
    (smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (ratio_pos hx).ne')
  rw [hg'.wire_eq (ratio_mul (goal_D hx)), sum_L hv hd he, smul_add, h]
  abel

end Moor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC
