module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker.Read
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Root
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSteps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransportAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Angular transmission, density and reading criterion [V] J5

* `Reads.density`: exact finite-dimensional identity, including off-shell,
  from the explicit normalization in `Source.Kernel`. `Reads.angle`:
  recovers angle velocity given fixed pose and Eulerian metric.
* `Pattern` is the dim and bright sample template.
  `Pattern.match_rate` is the local obstruction test. In particular we don't
  need a Lie relation on a full interior cone; just at neighborhoods of the
  few sample sequences (`Mimics`). Also `Pattern.blind`: the jet recovered
  in the test kills all non-decaying pose rows.
* Finally `Record` and `Record.givesSample` automate passing from a simpler
  asymptotic calculation to high-derivative signatures (`Sample`). All we
  need is a germ written smoothly as regular + zoomed part; work jointly in
  a variation parameter and a comoving time shift.

Public surface for later files: mostly the names above, and `balance` to
differentiate the density during verification of `Pattern`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker

open scoped Accelerate

noncomputable section
open Extensions
open scoped Est PD TensRing

set_option autoImplicit false

section
open scoped ER.Tensor

open Set _root_.Filter Topology Cyl

open Source ER
variable {c : Source.Config}

@[expose] public section

abbrev A := Fin 2

def block (F : Mat 4) : Mat 2 := fun i j => F i.succ.succ j.succ.succ

def col (F : Mat 4) (i : I) : Pt := F.tp i

def sq (p : X 2) := p 0 ^ 2 + p 1 ^ 2

/-- Aligned component matrix pulled by the full chart Jacobian on axis. -/
def axis (g : Ten ℝ) (j : Mat 4) : Mat 4 := Mat.pull (unpack g) j

/-- Leading TT-root matrix in aligned coordinates on the ray. -/
def signal (g : Ten ℝ) (s : Slots c) (j : Mat 4) (p : X 2) : Mat 4 :=
  axis (liftColumn g s p) j

/-- Axis hypotheses for the angular block reading. Note we only prescribe the
spatial columns of the chart Jacobian; useful on formal families lacking exact
evolution. `Tracks` prescribes also the time column (ray tangent). -/
structure Reads (g : Ten ℝ) (s : Slots c) (j : Mat 4) : Prop where
  valid : s.Valid
  temporal : Temporal (unpack g)
  spatial (i : J) : col j i.succ =
    X.cons 0 ((jac s.1.1.fwd focus).tp i)

def raylift (g : Ten ℝ) (s : Slots c) :=
  Raw.mv (invTen g) (s.1.cov g)

def Tracks (g : Ten ℝ) (s : Slots c) (j : Mat 4) :=
  col j 0 = (raylift g s 0)⁻¹ • raylift g s

end

section
variable (g : Ten ℝ) (s : Slots c) (j : Mat 4)

lemma axis_entry (i k : I) :
    axis g j i k = Raw.bil g (col j i) (col j k) := by
  unfold axis col Mat.pull Mat.mm Mat.tp Raw.bil
  tens_ring

public lemma axis_symm : (axis g j).Symm := by
  apply Mat.Symm.pull
  intro i k
  simp [unpack, Sym2.eq_swap]

public lemma signal_symm (p : X 2) : (signal g s j p).Symm := axis_symm _ _

public lemma axis_add (g' : Ten ℝ) : axis (g+g') j = axis g j + axis g' j :=
  Mat.add_pull (unpack g) (unpack g') j

public lemma axis_smul (a : ℝ) : axis (a • g) j = a • axis g j :=
  Mat.smul_pull a (unpack g) j

public lemma signal_linear : IsLinearMap ℝ (signal g s j) := by
  constructor
  · intro p q
    simp [signal, liftColumn, add_smul, Finset.sum_add_distrib, axis_add]
  · intro a p
    simp only [signal, liftColumn, Pi.smul_apply, smul_eq_mul, ← smul_smul,
      ← Finset.smul_sum, axis_smul]

end

/-- Auxiliary frame substituting the ray tangent (without speed normalization)
for the time column. -/
def base (g : Ten ℝ) (s : Slots c) : Mat 4 :=
  Mat.tp <| Fin.cons (raylift g s)
    (fun i => X.cons 0 ((jac s.1.1.fwd focus).tp i))

namespace Reads

variable {g : Ten ℝ} {s : Slots c} {j : Mat 4} (h : Reads g s j)
include h

lemma lower (v : Pt) : Raw.bil g (raylift g s) v = s.1.cov g ⬝ᵥ v := by
  have hu := invTen_isInv_temporal h.temporal
  ein_tensor [Raw.bil, raylift, Raw.mv, dotProduct] with [hu]

lemma ray_null : s.1.cov g ⬝ᵥ raylift g s = 0 := by
  have hu := Frame.cov_null h.valid h.temporal
  unfold Raw.quad Raw.bil at hu
  unfold dotProduct raylift Raw.mv
  tens_ring [hu]

lemma van_col (i : J) : s.1.cov g ⬝ᵥ col j i.succ = X.cons (-1) (0 : X 2) i := by
  rw [h.spatial i, X.dot_tail, X.cons_zero, mul_zero, zero_add, X.tail_cons, dotProduct_comm]
  exact congrFun (Frame.cov_spatial h.valid h.temporal) _

lemma van (i : A) : s.1.cov g ⬝ᵥ col j i.succ.succ = 0 := by simp [h.van_col]

lemma cov_ne : s.1.cov g ≠ 0 := by
  intro e
  simpa [e] using h.van_col 0

omit h in
lemma base_zero : col (base g s) 0 = raylift g s := rfl

omit h in
lemma base_succ (i : J) :
    col (base g s) i.succ = X.cons 0 ((jac s.1.1.fwd focus).tp i) := by
  simp [col, base]

lemma same (i : J) : col (base g s) i.succ = col j i.succ :=
  (base_succ i).trans (h.spatial _).symm

omit h in
lemma base_det :
    (base g s).det = raylift g s 0 * (jac s.1.1.fwd focus).det := by
  have e : (base g s).toMatrix.submatrix Fin.succ Fin.succ =
      (jac s.1.1.fwd focus).toMatrix := by
    ext; simp [base, Mat.tp, Mat.toMatrix]
  rw [Mat.det, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero, e]
  simp [base, Mat.toMatrix, Mat.tp, Mat.det]

omit h in
lemma null_det (B : Mat 4) (hB : B.Symm) (hz : B 0 0 = 0)
    (hv : B 0 (Fin.succ 0) = -1) (ha : ∀ i : A, B 0 i.succ.succ = 0) :
    B.det = -(block B).det := by
  rw [Mat.det, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ (n := 3), Fin.sum_univ_succ (n := 2), Mat.toMatrix,
    Matrix.of_apply, hz, ha, hv, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [Matrix.det_succ_column_zero]
  have hav i := (hB _ _).trans (ha i)
  simp only [Fin.sum_univ_succ (n := 2), Matrix.submatrix_apply, Matrix.of_apply,
    Fin.succ_succAbove_zero, hav, (hB _ _).trans hv, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  have e : Fin.succAbove (1 : I) ∘ Fin.succ = Fin.succ ∘ Fin.succ := by
    ext i; fin_cases i <;> rfl
  have sub : ((Matrix.of B).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)) =
      Matrix.of (block B) := rfl
  simp [Mat.det, Mat.toMatrix, e, sub]

/-- Compute axis angular volume via a null frame. The Jacobian from alignment
has produced exactly the fourth power of the TT normalization. -/
lemma frame_vol :
    |(block (axis g j)).det| = (s.1.density g)^4 := by
  have eq : block (axis g j) = block (axis g (base g s)) := by
    ext; rw [block, block, axis_entry, axis_entry, h.same, h.same]
  have sp : 0 < raylift g s 0 := Frame.speed_pos h.valid h.temporal
  rw [eq, ← abs_neg, ← null_det _ (axis_symm _ _)]
  · rw [axis, Mat.det_pull, base_det, abs_mul, abs_pow, abs_mul, abs_of_pos sp, Frame.density]
    change _ = Real.sqrt (_ * raylift g s 0 * _) ^ (2*2)
    rw [pow_mul, Real.sq_sqrt (by positivity), mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    ring
  · rw [axis_entry, base_zero, h.lower, h.ray_null]
  · rw [axis_entry, base_zero, h.lower, h.same, h.van_col, X.cons_zero]
  · intro i; rw [axis_entry, base_zero, h.lower, h.same, h.van]

end Reads

def pair (g : Ten ℝ) (s : Slots c) (v : Pt) : X 2 :=
  fun i => Raw.bil g (s.1.screen g i) v

/-- Change of angular basis expressed via screen pairings. Columns are the
angular directions in the orthonormal basis of the screen quotient. -/
def transfer (g : Ten ℝ) (s : Slots c) (j : Mat 4) : Mat 2 :=
  fun i k => pair g s (col j k.succ.succ) i

def spinTwo (p : X 2) : Mat 2 :=
  ![ ![p 0, p 1], ![p 1, -p 0]]

variable {g : Ten ℝ} {s : Slots c} {j : Mat 4}

lemma lift_bil {v w : Pt}
    (hv : s.1.cov g ⬝ᵥ v = 0) (hw : s.1.cov g ⬝ᵥ w = 0) (p : X 2) :
    Raw.bil (liftColumn g s p) v w =
      (s.1.density g)⁻¹ * ((spinTwo p).bil (pair g s v) (pair g s w)) := by
  rw [liftColumn, Fin.sum_univ_two, column_root]
  unfold spinTwo Mat.bil
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [Kernel.lead, Raw.liftTT, Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero,
    Pi.single_eq_of_ne zero_ne_one]
  ein_tensor [pair, Raw.symJ, Raw.symMul, Raw.bil, Raw.mv, dotProduct] with [hv, hw]

namespace Reads

variable (h : Reads g s j)
include h

lemma resolve {v w : Pt}
    (hv : s.1.cov g ⬝ᵥ v = 0) (hw : s.1.cov g ⬝ᵥ w = 0) :
    Raw.bil g v w = pair g s v ⬝ᵥ pair g s w := by
  rw [dotProduct, Fin.sum_univ_two]
  exact (screen_resolve h.temporal.lorentz.det h.cov_ne
    (Frame.cov_null h.valid h.temporal) (Frame.screen_cov h.valid h.temporal) hv hw).symm

lemma factor :
    block (axis g j) = (transfer g s j).tp.mm (transfer g s j) := by
  ext; rw [block, axis_entry, h.resolve (h.van _) (h.van _)]; rfl

lemma factor_signal (p : X 2) :
    block (signal g s j p) = (s.1.density g)⁻¹ • (spinTwo p).pull (transfer g s j) := by
  ext; rw [block, signal, axis_entry, lift_bil (h.van _) (h.van _)]
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold Mat.pull Mat.mm Mat.tp Mat.bil transfer
  tens_ring

lemma det_transfer :
    (block (axis g j)).det = (transfer g s j).det^2 := by
  rw [h.factor, Mat.det_mm, Mat.det_tp, pow_two]

lemma vol : (block (axis g j)).det = s.1.density g ^ 4 := by
  rw [← h.frame_vol, h.det_transfer, abs_of_nonneg (sq_nonneg _)]

public lemma det_axis : (block (axis g j)).det ≠ 0 := by
  rw [h.vol]
  exact pow_ne_zero _ (Frame.density_pos h.valid h.temporal).ne'

omit h in
lemma det_spinTwo (p : X 2) : (spinTwo p).det = -sq p := by
  simp [spinTwo, sq, Mat.det, Mat.toMatrix, Matrix.det_fin_two]
  ring

/-- Exact density identity; squared form convenient for differentiating. -/
public lemma density (p : X 2) :
    (block (signal g s j p)).det ^ 2 =
      sq p ^ 2 * (block (axis g j)).det := by
  rw [h.factor_signal, Mat.det_smul, Mat.det_pull, ← h.det_transfer, h.vol, det_spinTwo]
  have := (Frame.density_pos h.valid h.temporal).ne'
  field_simp

public lemma axis_time (ht : Tracks g s j) (i : A) : axis g j 0 i.succ.succ = 0 := by
  rw [axis_entry, ht]
  have := h.lower (col j i.succ.succ)
  rw [h.van] at this
  ein_tensor [Raw.bil] with [this]

public lemma signal_time (ht : Tracks g s j) (i : A) (p : X 2) :
    signal g s j p 0 i.succ.succ = 0 := by
  have hz : s.1.cov g ⬝ᵥ col j 0 = 0 := by rw [ht, dotProduct_smul, h.ray_null, smul_zero]
  have he : pair g s (col j 0) = 0 := by
    ext k
    rw [pair, ht]
    have := h.lower (s.1.screen g k)
    rw [(Frame.screen_cov h.valid h.temporal).ker] at this
    simp only [Pi.zero_apply]
    ein_tensor [Raw.bil] with [this]
  rw [signal, axis_entry, lift_bil hz (h.van _), he]
  simp

end Reads

public lemma sq_pos {p : X 2} (hp : p ≠ 0) : 0 < sq p := by
  by_contra! h
  unfold sq at h
  apply hp
  funext i; change _ = 0; fin_cases i <;> nlinarith! [sq_nonneg (p 0), sq_nonneg (p 1)]

public lemma Reads.det_signal (h : Reads g s j) {p : X 2} (hp : p ≠ 0) :
    (block (signal g s j p)).det ≠ 0 := by
  have nz := mul_ne_zero (pow_ne_zero 2 (sq_pos hp).ne') h.det_axis
  rw [← h.density] at nz
  intro e; simp [e] at nz

public lemma Reads.signal_block (h : Reads g s j) {p : X 2} (hp : p ≠ 0) :
    block (signal g s j p) ≠ 0 := by
  intro e
  exact h.det_signal hp (by rw [e]; simp [Mat.det, Mat.toMatrix])

/-! ## Angle reading -/

lemma pair_shift {s' : Slots c} {r : ℝ} (he : s'.1.1 = s.1.1) (ha : s'.1.2 = s.1.2 + r)
    (v : Pt) : pair g s' v = rot (-r) (pair g s v) := by
  unfold pair Frame.screen Frame.axes rot
  rw [he, ha, Real.sin_add, Real.cos_add]
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_neg, Real.sin_neg] <;>
    ein_tensor [Raw.bil]

lemma bil_torque (p v w : X 2) (t : ℝ) :
    HasDerivAt (fun a => (spinTwo p).bil (rot (-(a*t)) v) (rot (-(a*t)) w))
      ((spinTwo (Raw.ttDrift t p)).bil v w) 0 := by
  let k := (spinTwo p).bil v w
  let l := (spinTwo (Raw.ttDrift 1 p)).bil v w
  have eq r : (spinTwo p).bil (rot (-r) v) (rot (-r) w) =
      (Real.cos r ^ 2 - Real.sin r ^ 2)*k + Real.cos r*Real.sin r*l := by
    simp only [k, l, spinTwo, Raw.ttDrift, rot, Mat.bil, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_neg, Real.sin_neg]
    tens_ring
  have ed : (spinTwo (Raw.ttDrift t p)).bil v w = t*l := by
    simp [l, spinTwo, Raw.ttDrift, Mat.bil, Fin.sum_univ_two]; ring
  simp only [eq, ed]
  have a := (hasDerivAt_id' (0 : ℝ)).mul_const t
  simpa using! (((a.cos.pow 2).sub (a.sin.pow 2)).mul_const k).add ((a.cos.mul a.sin).mul_const l)

lemma density_eq {s' : Slots c} (he : s'.1.1 = s.1.1) : s'.1.density g = s.1.density g := by
  unfold Frame.density Frame.cov; rw [he]

/-- With fixed pose and Eulerian axis metric and chart matrix, the angular
block derivative detects axis-slot angle velocity. Indeed on a pure angular
variation it's the same lift with a differentiated double-angle rotation
of the pulse. -/
public lemma Reads.angle (h : Reads g s j) {p : X 2} (hp : p ≠ 0) (t : ℝ)
    (S : ℝ → Slots c) (he : ∀ a, (S a).1.1 = s.1.1) (ha : ∀ a, (S a).1.2 = s.1.2 + a*t)
    (hd : HasDerivAt (fun a => block (signal g (S a) j p)) 0 0) : t = 0 := by
  have d : block (signal g s j (Raw.ttDrift t p)) = 0 := by
    apply HasDerivAt.unique _ hd
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun k => ?_
    have van a l : (S a).1.cov g ⬝ᵥ col j (Fin.succ (Fin.succ l)) = 0 := by
      rw [Frame.cov, he]; exact h.van _
    simp only [block, signal, axis_entry]
    rw [lift_bil (h.van _) (h.van _)]
    refine HasDerivAt.congr_of_eventuallyEq ((bil_torque ..).const_mul _)
      (Eventually.of_forall fun a => ?_)
    dsimp only
    rw [lift_bil (van _ _) (van _ _), pair_shift (he _) (ha _), pair_shift (he _) (ha _),
      density_eq (he _)]
  have zero : Raw.ttDrift t p = 0 := by_contra fun hn => h.signal_block hn d
  by_contra ht
  have h0 : p 1 = 0 := by simpa [Raw.ttDrift, ht] using congrFun zero 0
  have h1 : p 0 = 0 := by simpa [Raw.ttDrift, ht] using congrFun zero 1
  apply hp; ext i; fin_cases i <;> simp [h1, h0]

@[expose] public section

/-! ## Differentiating action density -/

def dd (g g' : Mat 2) : ℝ :=
  (g' 0 0*g 1 1+g 0 0*g' 1 1)-(g' 0 1*g 1 0+g 0 1*g' 1 0)

def weight (g g' : Mat 4) :=
  dd (block g) (block g') / (block g).det

/-- Infinitesimal form of `Reads.density`. The `weight`s are logarithmic
derivatives of determinants (angular blocks); `r` is pulse dilation rate.
Subtraction lets us apply it separately to variation and flow. -/
structure Balance (G M G' M' : Mat 4) (r : ℝ) : Prop where
  base : (block G).det ≠ 0
  signal : (block M).det ≠ 0
  eq : 2 * weight M M' = 4*r + weight G G'

/-- Angular-block part of a deformation. -/
def Acting (G G' : Mat 4) (a : ℝ) (l : Mat 2) :=
  block G' = a • block G + (l.tp.mm (block G) + (block G).mm l)

lemma deriv_block {f : ℝ → Mat 4} {f' : Mat 4} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun a => block (f a)) (block f') t :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp h i.succ.succ) j.succ.succ

end

variable {G M G' M' : Mat 4}

lemma deriv_det {f : ℝ → Mat 2} {f' : Mat 2} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun a => (f a).det) (dd (f t) f') t := by
  simp only [Mat.det, Mat.toMatrix, Matrix.det_fin_two, Matrix.of_apply]
  have e i j := hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j
  exact ((e 0 0).mul (e 1 1)).sub ((e 0 1).mul (e 1 0))

lemma base_algebra {x y z u v r : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (e : y*y = z*z*x)
    (d : v*y+y*v = ((2*r*z)*z+z*(2*r*z))*x+z*z*u) :
    2*(v/y) = 4*r + u/x := by
  apply mul_right_cancel₀ (mul_ne_zero hy hy)
  linear_combination (norm := (field_simp; ring)) d - (4*r+u/x)*e

public lemma balance {t r : ℝ} {g : ℝ → Ten ℝ} {s : ℝ → Slots c} {j : ℝ → Mat 4} {p : ℝ → X 2}
    (h : ∀ᶠ u in 𝓝 t, Reads (g u) (s u) (j u)) (hp : p t ≠ 0)
    (hg : HasDerivAt (fun u => axis (g u) (j u)) G' t)
    (hm : HasDerivAt (fun u => signal (g u) (s u) (j u) (p u)) M' t)
    (hr : HasDerivAt (fun u => sq (p u)) (2*r*sq (p t)) t) :
    Balance (axis (g t) (j t)) (signal (g t) (s t) (j t) (p t)) G' M' r := by
  have x := h.self_of_nhds.det_axis
  have y := h.self_of_nhds.det_signal hp
  have e := h.mono fun u hu => hu.density (p u)
  simp only [pow_two] at e
  refine ⟨x, y, base_algebra x y e.self_of_nhds ?_⟩
  have dx := deriv_det (deriv_block hg)
  have dy := deriv_det (deriv_block hm)
  exact (dy.mul dy).unique (((hr.mul hr).mul dx).congr_of_eventuallyEq e)

lemma weight_sub (U V W : Mat 4) (f : ℝ) :
    weight U (V - f • W) = weight U V - f * weight U W := by
  unfold weight dd block
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring

public lemma Balance.sub {G₁ M₁ G₂ M₂ : Mat 4} {r₁ r₂ : ℝ}
    (h : Balance G M G₁ M₁ r₁) (h' : Balance G M G₂ M₂ r₂) (f : ℝ) :
    Balance G M (G₁ - f • G₂) (M₁ - f • M₂) (r₁ - f*r₂) := by
  refine ⟨h.base, h.signal, ?_⟩
  rw [weight_sub, weight_sub]
  linear_combination h.eq - f * h'.eq

lemma Acting.rate {a : ℝ} {l : Mat 2} (h : Acting G G' a l)
    (hx : (block G).det ≠ 0) :
    weight G G' = 2*(a+l.tr) := by
  apply (div_eq_iff hx).mpr
  rw [h]
  unfold dd Mat.mm Mat.tp Mat.tr Mat.det
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Mat.toMatrix,
    Matrix.det_fin_two, Matrix.of_apply]
  tens_ring

lemma Balance.value {a r : ℝ} {l : Mat 2} (h : Balance G M G' M' r)
    (hg : Acting G G' a l) (hm : Acting M M' a l) :
    a + l.tr = 2*r := by
  have := h.eq
  rw [hm.rate h.signal, hg.rate h.base] at this
  linarith only [this]

end

section

open Source Set _root_.Filter Topology Cyl
variable {c : Config} {v : Rates} {G H : Tensor} {Z : Vec} {a n t : ℝ}
  {τ : ℋ ℝ} {U : Set (X 3)} {M N Q : Mat 4}

@[expose] public section

/-! ## The local test -/

def depth (c : Config) := 4*c.N

def rate (v : Rates) : X 3 := X.cons v.κ v.b
def zoom (v : Rates) (τ : ℝ) : X 3 := fun j => Real.exp (rate v j * τ)
def samplePoint (v : Rates) (t τ : ℝ) (x : X 3) : Pt := spot t (zoom v τ) x

/-- High-derivative signature at a point relative to the dilation. -/
def Sample (v : Rates) (G H : Tensor) (t : ℝ) (τ : ℋ ℝ) (x : X 3)
    (M N Q : Mat 4) (P : J → Mat 4) :=
  ∃ k : ℕ, ∃ e : ℋ ℝ, Burst v (pole t) k (samplePoint v t τ x) e
    (zoom v τ) G H M N Q P

/-- A successful readout pattern on the marker patch U.
The dim (pulse-zero) samples detect the polynomial slip;
at a single bright sample the action density must also match. -/
structure Pattern (c : Config) (v : Rates) (G H : Tensor) (n t : ℝ) (τ : ℋ ℝ)
    (U : Set (X 3)) (M N Q : Mat 4) : Prop where
  good : Source.Good c v
  early : Follows τ atBot
  dim (i : J) : Determines (depth c)
    {x ∈ U | ∃ P, Sample v G H t τ x 0 0 0 P ∧ block (P i) ≠ 0 ∧ ∀ j, j ≠ i → P j = 0}
  bright : ∃ x ∈ U, ∃ P, Sample v G H t τ x M N Q P
  regG : CAt 1 G (pole t)
  regH : ContinuousAt H (pole t)
  symmG : (G (pole t)).Symm
  symmM : M.Symm
  timeG (i : A) : G (pole t) 0 i.succ.succ = 0
  timeM (i : A) : M 0 i.succ.succ = 0
  flow : Balance (G (pole t)) M (pd 0 G (pole t)) Q (v.κ*m v)
  vary : Balance (G (pole t)) M (H (pole t)) N n

/-- `H` represented by the aligned Lie action on `G`, near the zoom samples. -/
structure Mimics (c : Config) (v : Rates) (G H : Tensor) (t : ℝ) (τ : ℋ ℝ)
    (U : Set (X 3)) (Z : Vec) (a : ℝ) : Prop where
  reg : CAt (depth c+1 : ℕ) Z (pole t)
  smooth (x) : x ∈ U → Ev (CAt ⊤ Z (samplePoint v t τ x))
  lie (x) : x ∈ U → Ev (H =ᶠ[𝓝 (samplePoint v t τ x)] Lie G Z a)

lemma rate_floor (h : Source.Good c v) (j : J) : v.κ*(c.α/2) ≤ rate v j := by
  cases j using Fin.cases with
  | zero => exact mul_le_of_le_one_right h.pos.le (by linarith only [h.α_small])
  | succ i =>
    rw [rate, X.cons_succ, h.b_eq]
    gcongr
    · exact h.pos.le
    · linarith only [(h.α_bounds i).1, c.α_pos]

lemma rate_pos (h : Source.Good c v) (j : J) : 0 < rate v j :=
  (mul_pos h.pos (half_pos c.α_pos)).trans_le (rate_floor h j)

lemma rate_lt (h : Source.Good c v) {j : J} (hj : j ≠ 0) : rate v j < v.κ := by
  cases j using Fin.cases with
  | zero => contradiction
  | succ i =>
    rw [rate, X.cons_succ, h.b_eq]
    exact mul_lt_of_lt_one_right h.pos (by linarith only [(h.α_range i).2])

lemma rate_le (h : Source.Good c v) (j : J) : rate v j ≤ v.κ := by
  obtain rfl | ne := eq_or_ne j 0
  · exact le_rfl
  · exact (rate_lt h ne).le

lemma dissipate (h : Follows τ atBot) {r : ℝ} (hr : 0 < r) :
    Cv (Real.exp (r*τ)) 0 :=
  Real.tendsto_exp_atBot.comp (h.const_mul_atBot hr)

lemma cv_zoom (hg : Source.Good c v) (h : Follows τ atBot) : Cv (zoom v τ) 0 :=
  tendsto_pi_nhds.mpr fun j => dissipate h (rate_pos hg j)

lemma cv_point (hg : Source.Good c v) (h : Follows τ atBot) (x : X 3) :
    Cv (samplePoint v t τ x) (pole t) :=
  spot_cv t (cv_zoom hg h) (tendsto_const_nhds (x := x))

lemma prod_zoom (w : List J) (z : ℝ) :
    (w.map (zoom v z)).prod = Real.exp ((w.map (rate v)).sum * z) := by
  induction w <;> simp [*, zoom, add_mul, Real.exp_add]

end

lemma long_word (hg : Source.Good c v) (h : Follows τ atBot) (w : List J)
    (hw : w.length = depth c + 1) (j : J) :
    Cv ((w.map (zoom v τ)).prod / zoom v τ j) 0 := by
  simp only [prod_zoom]
  simp only [zoom, ← Real.exp_sub, ← sub_mul]
  apply dissipate h
  apply sub_pos.mpr
  apply lt_of_lt_of_le _ (List.sum_le_sum fun i _ => rate_floor hg i)
  apply lt_of_le_of_lt (rate_le hg j)
  rw [List.map_const', hw, depth, List.sum_replicate, nsmul_eq_mul]
  push_cast
  have e : (1 : ℝ) < (4*c.N+1)*(c.α/2) := by linarith only [hg.α_small, c.Nα]
  linear_combination mul_lt_mul_of_pos_left e hg.pos

lemma Mimics.base (h : Mimics c v G H t τ U Z a) : CAt 1 Z (pole t) :=
  h.reg.lower (by simp)

lemma Mimics.probe (h : Mimics c v G H t τ U Z a) {x : X 3} (hx : x ∈ U)
    {P : J → Mat 4} (hb : Sample v G H t τ x M N Q P)
    {r : ℋ ℝ} {L : ℝ} (hr : Cv r L) {q : X 3}
    (hq : ∀ j, Cv (r * slip v Z j (samplePoint v t τ x) / zoom v τ j) (q j))
    (clean : M = 0 ∨ ∀ i : J, pd i.succ (slip v Z 0) (pole t) = 0)
    (i j : A) :
    let u := i.succ.succ; let w := j.succ.succ; let z := pole t
    L * N u w = L * amp a Z z * M u w +
      (L * Z z 0 * Q u w + ∑ k, q k * P k u w) +
      (L * stress M Z z u w + L * stress M Z z w u) := by
  obtain ⟨_, _, hb⟩ := hb
  have off (l : A) : l.succ.succ ≠ vu :=
    fun e => Fin.succ_ne_zero _ (Fin.succ_inj.mp e)
  exact Moment.angular ⟨hb, h.lie x hx, h.smooth x hx, h.base, hr,
    .all fun _ => Real.exp_ne_zero _, hq, clean⟩ _ _
    (Ne.symm (Fin.succ_ne_zero _)) (Ne.symm (Fin.succ_ne_zero _))
    (off _) (off _)

public lemma cons_zero_axis {d : ℕ} (i : Fin d) :
    X.cons 0 (StableAttractors.axis (X d) i) = StableAttractors.axis (X (d+1)) i.succ := by
  ext j; cases j using Fin.cases <;> simp [(Fin.succ_ne_zero _).symm]

namespace Pattern

variable (p : Pattern c v G H n t τ U M N Q) (h : Mimics c v G H t τ U Z a)
include p h

lemma decoded : Decoded (zoom v τ) t (depth c) (slip v Z) := by
  refine decode p.dim (cv_zoom p.good p.early) (.all fun _ => Real.exp_pos _)
    (long_word p.good p.early) (slip_reg h.reg) ?_
  rintro _ _ hr i x ⟨hx, P, hb, hP, hz⟩ q hq
  by_contra hi
  apply hP
  ext j k
  have e := h.probe hx hb hr hq (Or.inl rfl) j k
  dsimp only at e
  rw [Finset.sum_eq_single i] at e
  · simpa [stress, hi] using! e.symm
  · intro j _ hj; simp [hz j hj]
  · simp

public lemma kill (j : J) (w : List J) (hw : w.length ≤ depth c)
    (he : (w.map (rate v)).sum ≤ rate v j) :
    pds (w.map Fin.succ) (slip v Z j) (pole t) = 0 := by
  apply (p.decoded h).kill j w hw
  refine (p.early.ev (eventually_le_atBot 0)).mono fun hu => ?_
  rw [prod_zoom]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right he hu)

lemma center (j : J) : Z (pole t) j.succ = 0 := by
  simpa [slip, dilator, pole] using p.kill h j [] (by simp) (rate_pos p.good j).le

lemma clean (i j : J) (he : rate v i ≤ rate v j) :
    pd i.succ (slip v Z j) (pole t) = 0 := by
  have := p.good.many
  exact p.kill h j [i] (by simp [depth]; omega) (by simpa)

lemma jacZ (i j : J) (he : rate v i ≤ rate v j) :
    pd i.succ (comp Z j.succ) (pole t) =
      Z (pole t) 0 * (rate v j * (if j = i then 1 else 0)) := by
  have := h.base
  apply sub_eq_zero.mp
  convert p.clean h i j he using 1
  unfold slip comp dilator rate
  pdiff
  simp [pole, ← cons_zero_axis]

def grad (Z : Vec) (t : ℝ) : Mat 2 :=
  fun i j => pd j.succ.succ (comp Z i.succ.succ) (pole t)

lemma trace : (grad Z t).tr = Z (pole t) 0 * (v.b 0 + v.b 1) := by
  simp [Mat.tr, Fin.sum_univ_two, grad, p.jacZ h _ _ le_rfl, rate, mul_add]

lemma stress_eq (F : Mat 4) (i j : A) (ht : F 0 j.succ.succ = 0) :
    stress F Z (pole t) i.succ.succ j.succ.succ = (grad Z t).tp.mm (block F) i j := by
  rw [stress, Fin.sum_univ_succ, Fin.sum_univ_succ, ht, zero_mul, zero_add,
    p.jacZ h _ _ (rate_le p.good _),
    ite_eq_right (Ne.symm (Fin.succ_ne_zero _)), mul_zero, mul_zero, mul_zero, zero_add]
  unfold grad Mat.mm Mat.tp block
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Bright law. Once slip has been decoded as zero (with the help of dim
samples), this gives the deformation of the angular signal from `Moment.angular`. -/
public lemma law (i j : A) :
    let u := i.succ.succ; let w := j.succ.succ; let z := pole t
    N u w = amp a Z z * M u w + Z z 0 * Q u w +
      (stress M Z z u w + stress M Z z w u) := by
  obtain ⟨x, hx, P, hb⟩ := p.bright
  have := h.probe hx hb (show Cv 1 1 from tendsto_const_nhds) (q := 0)
    (fun j => by simp only [one_mul]; exact (p.decoded h).value j x)
    (Or.inr fun i => p.clean h i 0 (rate_le p.good _)) i j
  simpa using this

lemma act {F R S : Mat 4} (hs : F.Symm) (ht : ∀ j : A, F 0 j.succ.succ = 0)
    (hl : ∀ i j : A, let u := i.succ.succ; let w := j.succ.succ; let z := pole t
      R u w = amp a Z z * F u w + Z z 0 * S u w +
        (stress F Z z u w + stress F Z z w u)) :
    Acting F (R - Z (pole t) 0 • S) (amp a Z (pole t)) (grad Z t) := by
  ext i j
  have e := hl i j
  dsimp only at e
  rw [p.stress_eq h _ _ _ (ht _), p.stress_eq h _ _ _ (ht _)] at e
  simp only [block, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, e, Mat.mm, Mat.tp]
  tens_ring [hs]

lemma ray : H (pole t) = Lie G Z a (pole t) := by
  have g := p.regG
  have z := h.base
  have cont : CAt 0 (Lie G Z a) (pole t) := by
    unfold Lie amp drag row comp
    est
  obtain ⟨x, hx, _⟩ := p.bright
  have cv : Cv (samplePoint v t τ x) (pole t) := cv_point p.good p.early x
  exact tendsto_nhds_unique ((cv.post p.regH).congr_ev ((h.lie x hx).mono
    fun h => h.self_of_nhds)) (cv.post cont.continuousAt)

/-- Compatibility of marker action and density forces the
homothety coefficient. This is the local obstruction test. -/
public theorem match_rate : a = n := by
  have g := p.regG
  have e := (p.vary.sub p.flow (Z (pole t) 0)).value
    (p.act h p.symmG p.timeG (by
      intro i j u w z
      have e : pd 0 (row G u w) z = pd 0 G z u w := by
        unfold row; unfold z; pdiff; rfl
      unfold z
      rw [p.ray h, Lie, Fin.sum_univ_succ, e]
      simp only [p.center h, zero_mul, Finset.sum_const_zero, add_zero]; rfl))
    (p.act h p.symmM p.timeM (p.law h))
  rw [amp, p.trace h, p.good.b_eq, p.good.b_eq, m, mul_sub v.κ, p.good.κs] at e
  linear_combination e/2

public theorem silent (ha : a = 0) (hz : Z = 0) : block N = 0 := by
  subst Z a
  ext i j
  rw [block, p.law h]
  simp [amp, stress, show ∀ i, comp 0 i = fun _ => (0 : ℝ) from fun _ => rfl]

lemma kill_ang (j : J) {m : ℕ} (b : AM m) (hm : m ≤ depth c)
    (hr : b.dot v.b ≤ rate v j) :
    pds b.list (fun θ => slip v Z j (X.cons t (here 0 θ))) 0 = 0 := by
  let cut : X 2 → Pt := fun θ => X.cons t (here 0 θ)
  have z : cut 0 = pole t := by simp [cut, pole, here]
  have l : b.list.length ≤ depth c := by simpa using b.deg_le.trans hm
  have d x i : pd i cut x = (1 : ℝ) • StableAttractors.axis Pt i.succ.succ := by
    unfold cut here; pdiff
    simp [cons_zero_axis]
  change pds b.list (fun x => slip v Z j (cut x)) 0 = 0
  rw [pds_steps ((@Fin.succ _) ∘ Fin.succ) (fun _ => 1)
    (by intro; unfold cut here; fun_prop) d _ (by
      rw [z]; exact (slip_reg h.reg j).lower (Nat.cast_le.mpr (Nat.le_succ_of_le l))),
    z, ← List.map_map, p.kill h _ _ (by simpa using l) _, smul_zero]
  simpa [AM.dot, AM.list, rate] using! hr

lemma kill_vert :
    deriv (fun u => slip v Z 0 (X.cons t (here u 0))) 0 = 0 := by
  let cut := fun u => X.cons t (here u 0)
  have z : cut 0 = pole t := by simp [cut, pole, here]
  have hd : HasDerivAt cut (StableAttractors.axis Pt (Fin.succ 0)) 0 := by
    rw [← cons_zero_axis]
    exact ((hasDerivAt_const _ t).xcons ((X.hasDerivAt_time 0 0).const_add focus) :)
  change deriv (slip v Z 0 ∘ cut) 0 = 0
  rw [fderiv_comp_deriv _ (by rw [z]; exact (slip_reg h.base 0).diff1)
    hd.differentiableAt, hd.deriv, z]
  exact p.clean h _ _ le_rfl

public theorem blind {Y : X 3 → X 3} (he : ∀ u j, Y u j = slip v Z j (X.cons t u))
    (k : Key c) (hk : 0 ≤ k.rate v) :
    Source.read c (fiber Y) k = 0 := by
  have hy : CAt 1 Y focus := by
    refine contDiffAt_pi.mpr fun j => ?_
    simp only [he]
    exact (slip_reg h.base j).comp focus (by change CAt 1 _ _; est)
  have d : c.N+1 ≤ depth c := by have := p.good.many; unfold depth; omega
  cases k with
  | vert =>
    simp only [fiber_vert c hy, he]
    exact p.kill_vert h
  | pure b =>
    simp only [fiber_pure, he]
    apply p.kill_ang h _ _ d
    simpa [rate] using sub_nonneg.mp hk
  | angular i b =>
    simp only [fiber_angular c hy, he]
    apply p.kill_ang h _ _ (by omega)
    simpa [rate] using sub_nonneg.mp hk

end Pattern
end

open Set _root_.Filter Topology Cyl Source
/-! ## Reading a rescaled family with a regular remainder -/

@[expose] public section

/-- Coordinates ((variation a, time shift b), spacetime). In the zoom,
the spacetime slots are time and relative space; independent of the
shifting and varying. -/
abbrev Band := (ℝ × ℝ) × Pt
abbrev Reel := ℝ × Pt → Mat 4

abbrev axesBand := (Unit ⊕ Unit) ⊕ I
def ia : axesBand := .inl (.inl ())
def ib : axesBand := .inl (.inr ())

/-- First number of vertical differentiations strictly above m. -/
def order (v : Rates) : ℕ := ⌊m v⌋₊+1
def tone (v : Rates) : ℝ := v.κ*m v

def center (t : ℝ) (x : X 3) : Band := ((0, 0), X.cons t x)

def stretch (v : Rates) (τ : ℝ) (z : Pt) : Pt :=
  samplePoint v (z 0) τ (X.tail z)

/-- Read a reel after zoom and a comoving time shift `b`, leaving the
variation parameter `a` untouched. -/
def advance (v : Rates) (τ : ℝ) (r : Band) : ℝ × Pt :=
  (r.1.1, samplePoint v (r.2 0+r.1.2) (τ+r.1.2) (X.tail r.2))

/-- Rescale singular part into the zoom; also applying an independent
comoving time shift. -/
def scan (v : Rates) (τ : ℝ) (S : Reel) (r : Band) : Mat 4 :=
  Real.exp (-(tone v*τ)) • S (advance v τ r)

/-- Leading signal of the zoom, with both shifts. -/
def film (v : Rates) (L : Band → Mat 4) : Band → Mat 4 :=
  pds (List.replicate (order v) (.inr vu)) L

/-- On the sample germs: fit `G` and `H` together as a jet (in a free parameter)
of a regular plus a singular reel. The regular part is smooth there, with
derivatives through k+1 staying bounded. Later specialized directly to
the single-echo ansatz for the singular reel. -/
structure Fit (v : Rates) (G H : Tensor)
    (t : ℝ) (τ : ℋ ℝ) (x : X 3) (B : Reel) (S : ℋ Reel) : Prop where
  match_jet : Ev (∀ᶠ y in 𝓝 (samplePoint v t τ x), (B+S) (0, y) = G y ∧
    HasDerivAt (fun r => (B+S) (r, y)) (H y) 0)
  regB : Ev (CAt ⊤ B (0, samplePoint v t τ x))
  regular : ordinary.Sym (order v+1 : ℕ) B (0, samplePoint v t τ x) 1 1

/-- Zoom-friendly conditions implying a high-derivative sample signature. -/
structure Record (c : Config) (v : Rates) (G H : Tensor)
    (t : ℝ) (τ : ℋ ℝ) (x : X 3) (B : Reel) (S : ℋ Reel) (L : Band → Mat 4) : Prop
    extends Fit v G H t τ x B S where
  good : Source.Good c v
  early : Follows τ atBot
  base : ContinuousAt G (pole t)
  det : (G (pole t)).det ≠ 0
  regS : Ev (CAt ⊤ S (0, samplePoint v t τ x))
  limit : CvJet ⊤ (scan v τ S) (center t x) L (center t x)

end

/-! ### Unscaling the film
`move` applies the time shift to an unzoomed spacetime point; `live` reads
a reel in those variables. The zoom factors through them by an affine
diagonal scaling.
-/
def move (v : Rates) (b : ℝ) (z : Pt) : Pt :=
  samplePoint v (z 0 + b) b (X.tail z - focus)

def live (v : Rates) (r : Band) : ℝ × Pt := (r.1.1, move v r.1.2 r.2)

def zoomBand (v : Rates) (τ : ℝ) (r : Band) : Band :=
  (r.1, stretch v τ r.2)

def beta (v : Rates) : Pt := X.cons 0 (rate v)
def fee (v : Rates) : axesBand → ℝ := Sum.elim (fun _ => 0) (beta v)

variable {c : Config} {v : Rates} {G H : Tensor}
  {t : ℝ} {τ : ℋ ℝ} {x : X 3} {B : Reel} {S : ℋ Reel} {L : Band → Mat 4}

public lemma zoom_add (v : Rates) (r s : ℝ) : zoom v (r+s) = zoom v r * zoom v s := by
  ext; simp [zoom, mul_add, Real.exp_add]

public lemma zoom_zero (v : Rates) : zoom v 0 = 1 := by
  ext; simp [zoom]

lemma move_zero (z : Pt) : move v 0 z = z := by
  simp [move, samplePoint, spot, zoom_zero]

lemma live_zoom (s : ℝ) (r : Band) :
    live v (zoomBand v s r) = advance v s r := by
  simp [live, zoomBand, move, stretch, samplePoint, spot, advance, zoom_add,
    mul_assoc, mul_left_comm]

lemma live_reg (r : Band) : CAt ⊤ (live v) r := by
  unfold live move samplePoint spot zoom
  est

lemma zoom_reg (s : ℝ) (r : Band) : CAt ⊤ (zoomBand v s) r := by
  unfold zoomBand stretch samplePoint spot
  est

lemma zoom_pd (s : ℝ) (r : Band) (i : axesBand) :
    pd i (zoomBand v s) r = Real.exp (fee v i * s) • StableAttractors.axis Band i := by
  unfold zoomBand stretch samplePoint spot
  pdiff

  cases i with
  | inl i => simp [fee, axis_inl]
  | inr i =>
    rw [axis_inr]
    cases i using Fin.cases with
    | zero =>
      rw [← X.cons_one_zero]
      simp [fee, beta]
    | succ i =>
      have a : zoom v s * StableAttractors.axis _ i = Real.exp (rate v i * s) • StableAttractors.axis _ i := by
        ext j
        by_cases h : j = i <;> simp [h, zoom]
      rw [← cons_zero_axis]
      simp [fee, beta, a, ← X.cons_smul]

def toll (v : Rates) (w : List axesBand) := (w.map (fee v)).sum

lemma zoom_read {S : Reel} (s : ℝ) (w : List axesBand) (r : Band)
    (hs : CAt w.length (S ∘ live v) (zoomBand v s r)) :
    pds w (scan v s S) r =
      Real.exp ((toll v w - tone v)*s) • pds w (S ∘ live v) (zoomBand v s r) := by
  let d := fun i => Real.exp (fee v i*s)
  have e : scan v s S = ((Real.exp (-(tone v*s)) • ContinuousLinearMap.id ℝ (Mat 4)) ∘
      ((S ∘ live v) ∘ zoomBand v s)) := by
    funext; simp [scan, live_zoom]
  have prod (w : List axesBand) : (w.map d).prod = Real.exp (toll v w * s) := by
    induction w <;> simp [*, toll, d, add_mul, Real.exp_add]
  rewrite [e]
  refine (pds_steps_clm (Real.exp (-(tone v*s)) • ContinuousLinearMap.id ℝ (Mat 4)) id d
    (fun z => (zoom_reg s z).diff le_top) (zoom_pd s) w hs).trans ?_
  rw [List.map_id, prod, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
    ← Real.exp_add, sub_mul, sub_eq_add_neg]

lemma m_one (h : Source.Good c v) : 1 ≤ m v := by
  have hw : (1 : ℝ) ≤ c.W := by
    have := h.deep
    have := h.many
    exact_mod_cast show 1 ≤ c.W from by unfold Config.W; omega
  linarith [h.reg, h.m_bounds.1]

public lemma order_hi (h : Source.Good c v) : 2 ≤ order v :=
  Nat.succ_le_succ (Nat.le_floor (by simpa using m_one h))

def peak (v : Rates) : ℝ := v.κ * order v
def shrink (v : Rates) (s : ℝ) := Real.exp ((peak v - tone v)*s)

lemma peak_hi (h : Source.Good c v) : tone v < peak v :=
  mul_lt_mul_of_pos_left (by simpa [order] using Nat.lt_floor_add_one (m v)) h.pos

lemma beta_vu : beta v vu = v.κ := rfl

lemma beta_lt (h : Source.Good c v) {i : I} (hi : i ≠ vu) : beta v i < v.κ := by
  cases i using Fin.cases with
  | zero => exact h.pos
  | succ i =>
    rw [beta, X.cons_succ]
    exact rate_lt h (fun e => hi (congrArg Fin.succ e))

/-- Vertical words uniquely carry the maximal scaling weight. -/
lemma mass (h : Source.Good c v) (k : ℕ) (w : List I) (hw : w.length ≤ k) :
    (w.map (beta v)).sum ≤ v.κ*k ∧
    ((w.map (beta v)).sum = v.κ*k ↔ w = List.replicate k vu) := by
  induction k generalizing w with
  | zero => simp at hw; simp [hw]
  | succ k ih =>
    cases w with
    | nil =>
      have hp : 0 < v.κ*↑(k+1) := mul_pos h.pos (by positivity)
      exact ⟨hp.le, iff_of_false hp.ne (by simp)⟩
    | cons i w =>
      obtain ⟨hw, e⟩ := ih w (by simpa using hw)
      rw [List.map_cons, List.sum_cons, Nat.cast_succ, mul_add, mul_one, add_comm (v.κ*_),
        List.replicate_succ, List.cons.injEq]
      by_cases hi : i = vu
      · simpa [hi, beta_vu] using And.intro hw e
      · have hl := add_lt_add_of_lt_of_le (beta_lt h hi) hw
        exact ⟨hl.le, iff_of_false hl.ne (by simp [hi])⟩

namespace Record

variable (p : Record c v G H t τ x B S L)

local notation "z" => center t x
local notation "y" => samplePoint v t τ x
local notation "Y" => (((0, 0) : ℝ × ℝ), y)
local notation "W" => B + S

lemma toll_append (w : List I) (l : List axesBand) :
    toll v (w.map Sum.inr ++ l) = (w.map (beta v)).sum + toll v l := by
  rw [toll, List.map_append, List.map_map, List.sum_append]; rfl

lemma zoom_here (s : ℝ) :
    zoomBand v s z = ((0, 0), samplePoint v t s x) := by simp [zoomBand, center, stretch]

lemma live_smooth (u : Pt) {T : Reel} (h : CAt ⊤ T (0, u)) :
    CAt ⊤ (T ∘ live v) ((0, 0), u) :=
  ContDiffAt.comp _ (by simpa [live, move_zero] using h) (live_reg _)

def full (w : List axesBand) (_ : Record c v G H t τ x B S L) : ℋ (Mat 4) :=
  pds w (W ∘ live v) Y

include p

lemma at_spot : Ev (CAt ⊤ (W ∘ live v) Y) :=
  (p.regB.and p.regS).mono fun h => live_smooth _ (h.1.add h.2)

lemma smooth :
    ordinary.Sym (order v+1 : ℕ) (B ∘ live v) Y 1 1 := by
  have h : Cv Y ((0, 0), pole t) :=
    tendsto_const_nhds.prodMk_nhds (cv_point p.good p.early x)
  refine Gauge.Sym.comp ?_ ((CvJet.fixed ((live_reg _).lower le_top) h).sym.drift.fits_one)
  simp only [live, move_zero]
  exact p.regular

lemma trim {i k : ℝ} (h : i ≤ k) :
    Cv (Real.exp ((k-i)*τ)) (if i = k then 1 else 0) := by
  rcases h.eq_or_lt with rfl | e
  · simp
  · rw [ite_eq_right e.ne]
    exact dissipate p.early (sub_pos.mpr e)

/-- Normalize a derivative word for a ceiling `k` (a rate).
Background and signal have different critical rates (`tone` and `toll`);
terms of strictly lower rate drop out. The twice-shifted film accounts also
for derivatives in the variation and comoving-time parameters. -/
lemma split (w : List axesBand) (hw : w.length ≤ order v + 1)
    (k : ℝ) (hk : tone v ≤ k) (hl : toll v w ≤ k) :
    ∃ b : Mat 4, Cv (Real.exp ((k-tone v)*τ) • p.full w)
      ((if tone v = k then (1 : ℝ) else 0) • b +
        (if toll v w = k then (1 : ℝ) else 0) • pds w L z) := by
  obtain ⟨b, hb⟩ := (p.smooth.bound_one w (Nat.cast_le.mpr hw)).exists_cv
  refine ⟨b, Cv.congr_ev (((p.trim hk).smul hb).add
    ((p.trim hl).smul (p.limit.cv w le_top))) ?_⟩
  evt [p.regB, p.regS] with h g
  have hs := (live_smooth y (v := v) g).lower (show (w.length : ℕ∞) ≤ _ from le_top)
  rw [zoom_read τ w z (by rwa [zoom_here]), smul_smul, ← Real.exp_add,
    ← add_mul, sub_add_sub_cancel, zoom_here, ← smul_add,
    ← pds_add w ((live_smooth _ h).lower le_top) hs]
  rfl

lemma read_low (w : List I) (hw : w.length < order v)
    (l : List axesBand) (hl : l.length ≤ 1) (he : toll v l = 0) :
    ∃ b, Cv (p.full (w.map Sum.inr ++ l)) b := by
  have hm : toll v (w.map Sum.inr ++ l) ≤ tone v := by
    rw [toll_append, he, add_zero]
    have e : w.length ≤ ⌊m v⌋₊ := Nat.le_of_lt_succ hw
    exact (mass p.good _ w e).1.trans (mul_le_mul_of_nonneg_left
      (Nat.floor_le ((m_one p.good).trans' zero_le_one)) p.good.pos.le)
  obtain ⟨_, h⟩ := p.split _ (by rw [List.length_append, List.length_map]; omega) _ le_rfl hm
  simp only [sub_self, zero_mul, Real.exp_zero, one_smul] at h
  exact ⟨_, h⟩

lemma read_high (w : List I) (hw : w.length ≤ order v)
    (l : List axesBand) (hl : l.length ≤ 1) (he : 0 ≤ toll v l) :
    Cv ((shrink v τ * Real.exp (toll v l * τ)) • p.full (w.map Sum.inr ++ l))
      (tag (order v) w • pds l (film v L) z) := by
  obtain ⟨a, b⟩ := mass p.good _ w hw
  have hk : tone v < peak v + toll v l :=
    lt_of_lt_of_le (peak_hi p.good) (le_add_of_nonneg_right he)
  obtain ⟨_, h⟩ := p.split (w.map Sum.inr ++ l)
    (by rw [List.length_append, List.length_map]; omega) _ hk.le
    (by rw [toll_append]; exact add_le_add_left a _)
  simp only [shrink, ← Real.exp_add, ← add_mul, sub_add_eq_add_sub, tag]
  rw [ite_eq_right hk.ne, zero_smul, zero_add] at h
  simp only [toll_append, add_left_inj, peak, b] at h
  by_cases e : w = List.replicate (order v) vu
  · rw [pds_perm List.perm_append_comm (p.limit.reg.lower le_top)] at h
    subst w; simpa only [film, pds_append, List.map_replicate] using! h
  · simpa only [ite_eq_right e, zero_smul] using! h

/-! ### Connecting to the Lie tests
Six applications of low/high limits will prove the sample result;
just check the function to differentiate is a slice of that shifted reel
on sample germs.
-/

def Slice (_ : Record c v G H t τ x B S L) (l : List axesBand) (a b : I) (f : F) :=
  Ev (f =ᶠ[𝓝 y] fun u => pds l (W ∘ live v) ((0, 0), u) a b)

variable {p} {a b : I} {f : F} {l : List axesBand}

lemma Slice.value (h : p.Slice l a b f) (w : List I) :
    Ev (p.full (w.map Sum.inr ++ l) a b = pds w f y) := by
  unfold Slice at h
  evt [h, p.at_spot] with he hr
  have hl := hr.pds (l := w.length) l le_top
  have hs : CAt w.length (fun u => pds l (W ∘ live v) ((0, 0), u)) y :=
    hl.comp y (contDiffAt_const.prodMk contDiffAt_id)
  rw [full, pds_congr w he, pds_apply w (contDiffAt_pi.mp hs a), pds_apply w hs,
    pds_right w hl, pds_append]

lemma Slice.low (h : p.Slice l a b f) (hl : l.length ≤ 1) (he : toll v l = 0)
    (w : List I) (hw : w.length < order v) : ∃ b, Cv (pds w f y) b := by
  obtain ⟨_, hb⟩ := p.read_low w hw l hl he
  exact ⟨_, Cv.congr_ev (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hb a) b) (h.value w)⟩

lemma Slice.high (h : p.Slice l a b f) (hl : l.length ≤ 1) (he : 0 ≤ toll v l)
    (w : List I) (hw : w.length ≤ order v) :
    Cv (shrink v τ * Real.exp (toll v l * τ) * pds w f y)
      (tag (order v) w * pds l (film v L) z a b) :=
  Cv.congr_ev (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (p.read_high w hw l hl he) a) b)
    ((h.value w).mono fun h => by rw [← h]; rfl)

lemma Slice.high₀ (h : p.Slice l a b f) (hl : l.length ≤ 1) (he : toll v l = 0)
    (w : List I) (hw : w.length ≤ order v) :
    Cv (shrink v τ * pds w f y) (tag (order v) w * pds l (film v L) z a b) := by
  simpa only [he, zero_mul, Real.exp_zero, mul_one] using h.high hl he.ge w hw

variable (p)

lemma axis : Ev (G =ᶠ[𝓝 y] fun u => (W ∘ live v) ((0, 0), u)) :=
  p.match_jet.mono fun h => h.mono fun u hu => by simp [live, move_zero, hu.1]

lemma regG : Ev (CAt ⊤ G y) := by
  evt [p.at_spot, p.axis] with h e
  exact (h.comp y (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq e

lemma diff : Ev (∀ᶠ u in 𝓝 y, DifferentiableAt ℝ (W ∘ live v) ((0, 0), u)) := by
  evt [p.at_spot] with h
  have d := (h.lower (show 1 ≤ ⊤ from le_top)).ev (by simp)
  exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually d).mono fun _ h => h.diff1

omit p in
public lemma deriv_ia {f : Band → Mat 4} {u : Pt} (h : DifferentiableAt ℝ f ((0, 0), u)) :
    HasDerivAt (fun r => f ((r, 0), u)) (pd ia f ((0, 0), u)) 0 := by
  exact (h.along_path ((hasDerivAt_pair_left 0 (0 : ℝ)).prodMk (hasDerivAt_const _ u)) rfl :)

omit p in
public lemma deriv_ib {f : Band → Mat 4} {u : Pt} (h : DifferentiableAt ℝ f ((0, 0), u)) :
    HasDerivAt (fun r => f ((0, r), u)) (pd ib f ((0, 0), u)) 0 := by
  exact (h.along_path ((hasDerivAt_pair_right (0 : ℝ) 0).prodMk (hasDerivAt_const _ u)) rfl :)

lemma delta : Ev (H =ᶠ[𝓝 y] fun u => pd ia (W ∘ live v) ((0, 0), u)) := by
  evt [p.diff, p.match_jet] with h e
  exact (e.and h).mono fun _ h => h.1.2.unique (by simpa [live, move_zero] using! deriv_ia h.2)

lemma base_read : p.Slice [] a b (row G a b) :=
  p.axis.mono fun h => h.mono fun _ h => congrFun (congrFun h a) b

lemma vary_read : p.Slice [ia] a b (row H a b) :=
  p.delta.mono fun h => h.mono fun _ h => congrFun (congrFun h a) b

omit p in
lemma pd_row {u : Pt} (h : DifferentiableAt ℝ G u) (i : I) :
    pd i (row G a b) u = pd i G u a b := by
  unfold row; rw [pd_apply _ (differentiableAt_pi.mp h _), pd_apply _ h]

lemma diffG : Ev (∀ᶠ u in 𝓝 y, DifferentiableAt ℝ G u) :=
  p.regG.mono fun h => ((h.lower (show 1 ≤ ⊤ from le_top)).ev (by simp)).mono fun _ h => h.diff1

lemma pd_read (i : I) : p.Slice [.inr i] a b (pd i (row G a b)) := by
  unfold Slice
  evt [p.axis, p.diff, p.diffG] with e h hG
  filter_upwards [h, hG, e.eventually_nhds] with u d g e
  rw [pd_row g, pd_congr i e]
  exact congrFun (congrFun (pd_inr i d).symm a) b

omit p in
lemma deriv_move (u : Pt) :
    HasDerivAt (fun r => move v r u) (X.cons 1 (dilator v (X.tail u))) 0 := by
  unfold move samplePoint spot
  refine ((hasDerivAt_id' _).const_add _).xcons (hasDerivAt_pi.mpr fun j => ?_)
  simp only [dilator, zoom, rate, Pi.add_apply, Pi.mul_apply]
  simpa using! ((((hasDerivAt_id' (0 : ℝ)).const_mul (X.cons v.κ v.b j)).exp.mul_const
    ((X.tail u - focus) j)).const_add (focus j))

omit p in
lemma adv_deriv {u : Pt} (h : DifferentiableAt ℝ G u) :
    HasDerivAt (fun r => row G a b (move v r u)) (adv v (row G a b) u) 0 := by
  have hr : DifferentiableAt ℝ (row G a b) u :=
    differentiableAt_pi.mp (differentiableAt_pi.mp h _) _
  have d := hr.along_path (deriv_move (v := v) u) (move_zero _)
  rw [fderiv_eq_sum, Fin.sum_univ_succ] at d
  simpa [adv] using! d

lemma adv_read : p.Slice [ib] a b (adv v (row G a b)) := by
  unfold Slice
  evt [p.match_jet, p.diff, p.diffG] with e h hG
  filter_upwards [e.eventually_nhds, h, hG] with u e g d
  apply (adv_deriv d).unique
  apply (hasDerivAt_pi.mp (hasDerivAt_pi.mp (deriv_ib g) a) b).congr_of_eventuallyEq
  have hu : Tendsto (fun r => move v r u) (𝓝 0) (𝓝 u) := by
    simpa only [move_zero] using (deriv_move (v := v) u).continuousAt.tendsto
  exact (hu.eventually e).mono fun _ h => congrFun (congrFun h.1.symm a) b

/-- The high derivative sample read from a joint family. -/
public theorem givesSample : Sample v G H t τ x
    (film v L z)
    (pd ia (film v L) z)
    (pd ib (film v L) z)
    (fun j => pd (.inr j.succ) (film v L) z) := by
  have toward := cv_point (t := t) p.good p.early x
  have zeroA : toll v [ia] = 0 := by simp [toll, fee, ia]
  have zeroB : toll v [ib] = 0 := by simp [toll, fee, ib]
  refine ⟨order v, shrink v τ, {
    high := order_hi p.good
    toward := toward
    tiny := dissipate p.early (sub_pos.mpr (peak_hi p.good))
    frame := toward.post p.base
    det := p.det
    regG := p.regG
    low := fun _ _ => p.base_read.low (by simp) rfl
    lowAdv := fun _ _ => p.adv_read.low (by simp) zeroB
    rise := fun _ _ => p.base_read.high₀ (by simp) rfl
    vary := fun _ _ => p.vary_read.high₀ (by simp) zeroA
    flow := fun _ _ => p.adv_read.high₀ (by simp) zeroB
    drift := ?_ }⟩
  intro a b w j hw
  have tj : toll v [.inr j.succ] = rate v j := by simp [toll, fee, beta]
  have e := (p.pd_read (a := a) (b := b) j.succ).high (by simp)
    (by rw [tj]; exact (rate_pos p.good j).le) w hw
  rw [tj] at e
  exact e

end Record

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker
