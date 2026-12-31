module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing.Run
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVComm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice

/-!
# Intertwining at the two spectral windows

We will estimate commutators by passing through a window on one side,
then through physical-side factors, then through a window again. The
TT twist need not commute with the symbol we are passing through!
But it is an involution, so the window intertwines with a conjugated
symbol. We realize the latter using the same twisted spectral multiplier
with a wider annulus.

Here:
* spectral windows for the spatial quantization and for compression
  of the spacetime quantization;
* their matrix symbols, the square and intertwining identities;
* the estimates at these windows for the commutator calculation:
  annular calculus, to leading order with error one order better.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction
open Ultra hiding CIdx
open RM Years Micro
open MeasureTheory
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Action

/-! ## The matrix identities -/

abbrev Mix := Matrix WaveIx WaveIx ℂ

def Block (A : Mix) := ∀ j i, A j i ≠ 0 → j.1 = i.1

theorem Block.pass {A} (h : Block A) (s : Sense) :
    A * senseMat s = senseMat s * A := by
  ext j i
  rw [senseMat, senseDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases e : A j i = 0
  · rw [e, zero_mul, mul_zero]
  · rw [h j i e, mul_comm]

theorem sq_sense (s) : senseMat s * senseMat s = senseMat s := by
  rw [senseMat, senseDiag, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; split <;> simp

def jawMat (b : Bool) (ξ : V 3) : Mix :=
  if b then ttMat ξ + ttMat ξ - 1 else 1

def nib (s : Sense) (b : Bool) (ξ : V 3) : Mix := jawMat b ξ * senseMat s

section
variable [SpectralAPI]

theorem sq_jaw (b) {ξ} (h : ξ ≠ 0) :
    jawMat b ξ * jawMat b ξ = 1 := by
  cases b
  · simp [jawMat]
  simp only [jawMat, ite_true, sub_mul, mul_sub, add_mul, mul_add, ttMat_mul h,
    mul_one, one_mul]
  abel

omit [SpectralAPI] in
theorem nib_right (s b ξ) : nib s b ξ * senseMat s = nib s b ξ := by
  rw [nib, mul_assoc, sq_sense]

theorem nib_eq (s b ξ) : nib s b ξ = senseMat s * jawMat b ξ := by
  rw [nib, jawMat, senseMat]
  split <;> simp [sub_mul, mul_sub, add_mul, mul_add, ttMat_comm]

theorem nib_left (s b ξ) : senseMat s * nib s b ξ = nib s b ξ := by
  rw [nib_eq, ← mul_assoc, sq_sense]

theorem nib_sq (s b) {ξ} (h : ξ ≠ 0) : nib s b ξ * nib s b ξ = senseMat s := by
  calc
    _ = jawMat b ξ * senseMat s * nib s b ξ := rfl
    _ = _ := by rw [mul_assoc, nib_left, nib, ← mul_assoc, sq_jaw _ h, one_mul]

end

/-- Passing a symbol in and out. -/
def Pass (A l f : Mix) : Prop :=
  A * l = l * (f * (A * f)) ∧ l * A = (f * (A * f)) * l

theorem pass_nib [SpectralAPI] {A} (s b ξ) (c d : ℂ)
    (h : c ≠ 0 → ξ ≠ 0 ∧ d = 1 ∧ Block A) :
    Pass A (c • nib s b ξ) (d • nib s b ξ) := by
  by_cases hc : c = 0
  · simp [Pass, hc]
  obtain ⟨hx, rfl, ha⟩ := h hc
  rw [one_smul]
  constructor
  · rw [smul_mul_assoc, ← mul_assoc, nib_sq _ _ hx, ← mul_assoc,
      ← ha.pass, mul_assoc, nib_left, mul_smul_comm]
  · rw [mul_smul_comm, mul_assoc, mul_assoc, nib_sq _ _ hx, ha.pass,
      ← mul_assoc, nib_right, smul_mul_assoc]

/-- Spectral cutoff parameters. -/
structure Pad where
  χ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  supp {x} (h : χ x ≠ 0) : 1/32 ≤ x ∧ x ≤ 32
  a : ℝ
  b : ℝ
  pos : 0 < a
  gap : a < b
  narrow : b < 1

def corePad : Pad where
  χ := shelf
  smooth := shelf_cut.smooth
  supp h := by obtain ⟨h,g⟩ := shelf_supp h; constructor <;> linarith
  a := 0.45
  b := 0.6
  pos := by norm_num
  gap := by norm_num
  narrow := by norm_num

def spare : Pad where
  χ x := Real.smoothTransition (32*x-1) * Real.smoothTransition (32-x)
  smooth := by fun_prop
  supp h := by
    constructor
    · by_contra! e
      exact left_ne_zero_of_mul h (Real.smoothTransition.zero_of_nonpos (by linarith))
    · by_contra! e
      exact right_ne_zero_of_mul h (Real.smoothTransition.zero_of_nonpos (by linarith))
  a := 0.6
  b := 0.7
  pos := by norm_num
  gap := by norm_num
  narrow := by norm_num

theorem spare_eq {x} (h : corePad.χ x ≠ 0) : spare.χ x = 1 := by
  obtain ⟨h,g⟩ := shelf_supp h
  simp only [spare]
  rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem tintDiag (s : Sense) (c : ℂ) :
    senseDiag (fun u => if u = s then c else 0) = c • senseMat s := by
  ext j i
  simp only [senseMat, senseDiag, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem tintJaw (s ξ) (c : ℂ) :
    ttMat ξ * (c • senseMat s) + ttMat ξ * (c • senseMat s) - c • senseMat s =
      c • nib s true ξ := by
  simp only [nib, jawMat, ite_true, mul_smul_comm, sub_mul, add_mul, one_mul, smul_sub, smul_add]

private theorem jawTT (m k : ℕ) (z : ℂ) :
    let t : ℂ := if m+4=k ∨ k+4=m then 1 else 0
    t*z+t*z-z = z * tooth true m k := by
  simp only [tooth, ite_true]
  split <;> push_cast <;> ring

/-! ## Spatial window -/

namespace Pad
variable [Request] [Design]

section
variable [Moment]

def tip (w : Pad) (i : Tile) (ξ : V 3) : Mix :=
  (w.χ (rad ξ) : ℂ) • nib i.sg i.twist ξ

theorem tip_sense [SpectralAPI] (w : Pad) (i : Tile) (ξ) {j k}
    (h : w.tip i ξ j k ≠ 0) : j.1 = i.sg ∧ k.1 = i.sg := by
  have e (A : Mix) (s : Sense) (l : senseMat s * A = A) (r : A * senseMat s = A)
      (h : A j k ≠ 0) : j.1 = s ∧ k.1 = s := by
    constructor <;> by_contra g <;> apply h
    · rw [← l, senseMat, senseDiag, Matrix.diagonal_mul, ite_eq_right g, zero_mul]
    · rw [← r, senseMat, senseDiag, Matrix.mul_diagonal, ite_eq_right g, mul_zero]
  exact e _ _ (by rw [tip, mul_smul_comm, nib_left])
    (by rw [tip, smul_mul_assoc, nib_right]) h

omit [Request] [Design] [Moment] in
theorem away (w : Pad) {ξ : V 3} (h : w.χ (rad ξ) ≠ 0) : ξ ≠ 0 := by
  rintro rfl
  have := (w.supp h).1; norm_num [rad_zero] at this

theorem sq_tip [SpectralAPI] (w : Pad) (i : Tile) (ξ) :
    w.tip i ξ * w.tip i ξ = (w.χ (rad ξ) : ℂ)^2 • senseMat i.sg := by
  rw [tip, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq]
  by_cases h : w.χ (rad ξ) = 0
  · simp [h]
  rw [nib_sq _ _ (w.away h)]

theorem pass_tip [SpectralAPI] {A} (h : Block A) (i : Tile) (ξ) :
    Pass A (corePad.tip i ξ) (spare.tip i ξ) := by
  apply pass_nib; intro h'
  replace h' := Complex.ofReal_ne_zero.mp h'
  exact ⟨corePad.away h', by rw [spare_eq h', Complex.ofReal_one], h⟩

end

theorem snap_space [Scene] [GlideAPI] [JointAPI] [SnapAPI] (w : Pad) (i : Pieces)
    {p : Hy ℝ} (hp : Ev (1 ≤ p)) {n} (hn : 5 ≤ n) :
    Snap .space faint 1 p 1 n 1 (sSlot w.χ p i) (fun _ => w.tip i) := by
  obtain ⟨s,hs⟩ := lock i.sg
  obtain ⟨b,hb⟩ := lock i.twist
  let f (u) (r) : ℂ := if u = s then w.χ r else (0 : ℂ)
  obtain ⟨h,h'⟩ := snap_sp (k := 1) (b := faint) (f := f) (fun u => by
    by_cases e : u = s
    · simp only [f, ite_eq_left e]
      exact Complex.ofRealCLM.contDiff.comp w.smooth
    · simpa only [f, ite_eq_right e] using contDiff_const)
    ⟨32, by norm_num, fun u r g => by
      simp only [f] at g
      split at g
      · simpa only [one_div] using w.supp (Complex.ofReal_ne_zero.mp g)
      · exact (g rfl).elim⟩ hp n
  cases b
  · refine h.congr ?_ ?_
    · filter_upwards [hs,hb] with _ hs hb
      rw [RM.sp, sSlot]
      apply jointDegree_congr; intro u m k _
      simp [slot, hs, hb, tooth, f]
    · filter_upwards [hs,hb] with _ hs hb
      funext x ξ
      simp [f, tintDiag, tip, hs, hb, nib, jawMat]

  · refine ((h'.add h' hn).sub h hn).congr ?_ ?_
    · filter_upwards [hs,hb] with _ hs hb
      rw [sprojectTT, RM.sp, jointDegree_mul, jointDegree_add, jointDegree_sub, sSlot]
      apply jointDegree_congr; intro u m k _
      rw [jawTT, slot, hs, hb]
      simp only [f, ite_mul, zero_mul]
    · filter_upwards [hs,hb] with _ hs hb
      funext x ξ
      simp only [Pi.sub_apply, Pi.add_apply, f, tintDiag, tip, hs, hb, tintJaw]

end Pad

/-! ## Cylinder window -/

namespace Pad
variable (w : Pad)

theorem cone_div {p} (hp : 0 < p) (s t r) :
    coneSwitch w.a w.b s (t/p) (r/p) = coneSwitch w.a w.b s t r := by
  rw [coneSwitch, coneSwitch]
  simp only [div_pos_iff_of_pos_right hp, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hp,
    div_div_div_cancel_right₀ hp.ne']

private theorem smooth_cone (s : Sense) {x : ℝ × ℝ} (h : 0 < x.2) :
    ContDiffAt ℝ ∞ (fun z => coneSwitch w.a w.b s z.1 z.2) x := by
  let d (z : ℝ × ℝ) := s.val*z.1 - z.2
  let f (r v : ℝ) := Real.smoothTransition ((w.b*r - v) / ((w.b-w.a)*r))
  have hg := sub_pos.mpr w.gap
  have e : ContDiffAt ℝ ∞ (fun z => f z.2 (d z) * f z.2 (-d z)) x := by
    unfold f d; fun_prop (disch := positivity)
  apply e.congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt continuousAt_snd h] with z hz
  rw [coneSwitch, ite_eq_left hz]
  change f z.2 |d z| = _
  have one {v} (hv : v ≤ 0) : f z.2 v = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_pos w.pos hz]
  rcases le_total (d z) 0 with g|g
  · rw [abs_of_nonpos g, one g, one_mul]
  · rw [abs_of_nonneg g, one (neg_nonpos.mpr g), mul_one]

/-- The scalar cylinder profile, in units of annulus size. -/
def cone (s : Sense) (t r : ℝ) : ℂ := (coneSwitch w.a w.b s t r : ℂ) * w.χ r

theorem smooth_profile (s) : ContDiff ℝ ∞ (Function.uncurry (w.cone s)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : 0 < x.2
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x (w.smooth_cone s h)).mul
      ((Complex.ofRealCLM.contDiff.comp (w.smooth.comp contDiff_snd)).contDiffAt)
  refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually_lt continuousAt_const
    (show x.2 < 1/32 by linarith)] with z hz
  have e : w.χ z.2 = 0 := by_contra fun e => hz.not_ge (w.supp e).1
  rw [Function.uncurry_apply_pair, cone, e, Complex.ofReal_zero, mul_zero]

theorem window {s t r} (h : w.cone s t r ≠ 0) :
    1/32 ≤ r ∧ r ≤ 32 ∧ |s.val*t-r| < w.b*r ∧ |t| ≤ 64 := by
  obtain ⟨l,u⟩ := w.supp (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul h))
  have d : |s.val*t-r| < w.b*r :=
    lt_of_not_ge fun g =>
      Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul h) (coneSwitch_zero w.gap g)
  refine ⟨l,u,d,?_⟩
  rw [← one_mul |t|, ← s.abs_val, ← abs_mul]
  rw [abs_lt] at d
  rw [abs_le]
  constructor <;> linarith [mul_lt_mul_of_pos_right w.narrow (show 0 < r by linarith)]

def edgeFactor (p : ℝ) (s : Sense) (ζ : V 4) : ℂ :=
  w.cone s (-ζ 0 / p) (rad (space ζ) / p)

theorem spare_one {s t r} (h : corePad.cone s t r ≠ 0) : spare.cone s t r = 1 := by
  obtain ⟨l,_,d,_⟩ := corePad.window h
  rw [cone, coneSwitch_one spare.gap (by linarith) d.le,
    spare_eq (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul h)), Complex.ofReal_one, mul_one]

theorem high {p : ℝ} (hp : 256 ≤ p) {s ζ} (h : w.edgeFactor p s ζ ≠ 0) :
    space ζ ≠ 0 ∧ 4 ≤ ‖ζ‖ := by
  have e : 8 ≤ rad (space ζ) := by
    linarith [(le_div_iff₀ (by linarith : 0 < p)).mp (w.window h).1]
  refine ⟨fun g => ?_, ?_⟩
  · rw [g, rad_zero] at e; norm_num at e
  have m : ‖space ζ‖ ≤ ‖ζ‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg ζ)).mpr fun i => norm_le_pi_norm ζ i.succ
  linarith [(e.trans (rad_le _)).trans
    (mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num : Real.sqrt (↑(3:ℕ)) ≤ 2)
      m (norm_nonneg _) (by norm_num))]

variable [Request] [Design]

section
variable [Moment]

/-- Cylinder window. -/
def bed (p : ℝ) (i : Tile) : InkC := coneBump w.a w.b ⊚ cSlot w.χ p i

def edge (p : ℝ) (i : Tile) (ζ : V 4) : Mix :=
  w.edgeFactor p i.sg ζ • nib i.sg i.twist (space ζ)

theorem low {p} (hp : 256 ≤ p) (i : Tile) {ζ} (h : ‖ζ‖ < 4) :
    w.edge p i ζ = 0 := by
  have g : w.edgeFactor p i.sg ζ = 0 := by_contra fun e => h.not_ge (w.high hp e).2
  rw [edge, g, zero_smul]

theorem pass_edge [SpectralAPI] {p} (hp : 256 ≤ p) (i : Tile) {ζ A} (h : 1 < ‖ζ‖ → Block A) :
    Pass A (corePad.edge p i ζ) (spare.edge p i ζ) := by
  apply pass_nib; intro g
  obtain ⟨g₁,g₂⟩ := corePad.high hp g
  exact ⟨g₁,spare_one g,h (by linarith)⟩

variable [JointAPI]

theorem bed_alt (p i) : cSlot w.χ p i ⊚ coneBump w.a w.b = w.bed p i := by
  rw [bed, cSlot, coneBump, csp_eq, cjoint_mul, cjoint_mul]
  exact cjoint_congr fun _ _ _ _ _ => mul_comm _ _

theorem row_bed (p i) : (w.bed p i).RowFin :=
  (rowFin_coneBump _ _).mul (row_cSlot _ _ _)

theorem col_bed (p i) : (w.bed p i).ColFin :=
  (colFin_coneBump _ _).mul (col_cSlot _ _ _)

private theorem bed_joint {p} (hp : 1 ≤ p) (i : Tile) :
    w.bed p i =
      cjoint fun u l m k =>
        (if u = i.sg then w.cone i.sg (tau l/p) (waveFreq m k/p) else 0) * tooth i.twist m k := by
  rw [bed, coneBump, csp_eq, cSlot, cjoint_mul]
  apply cjoint_congr; intro u l m k _
  rw [slot]
  split
  · subst u; rw [cone, w.cone_div (by linarith), mul_assoc]
  · rw [mul_zero, zero_mul]

end

theorem focus [Scene] [GlideAPI] [JointAPI] {p : Hy ℝ} (hp : Ev (1 ≤ p)) (i : Pieces) :
    Focus faint 1 p (w.bed p i) (fun _ => w.edge p i) := by
  obtain ⟨s,hs⟩ := lock i.sg
  obtain ⟨b,hb⟩ := lock i.twist
  let f (u t r) := if u = s then w.cone s t r else 0
  obtain ⟨h,h'⟩ := focus_csp (b := faint) (f := f)
    (fun u => by
      by_cases e : u = s
      · simpa only [f, ite_eq_left e] using w.smooth_profile s
      · simp only [f, ite_eq_right e]; exact contDiff_const)
    ⟨64, by norm_num, fun u t r g => by
      simp only [f] at g
      split at g
      · obtain ⟨l,r,_,m⟩ := w.window g
        exact ⟨m, by linarith, by linarith⟩
      · exact (g rfl).elim⟩ hp
  have e (p : ℝ) (ζ) :
      waveMat (fun u t r => f u (t/p) (r/p)) ζ =
        w.edgeFactor p s ζ • senseMat s := tintDiag _ _

  cases b
  · refine h.congr ?_ ?_
    · filter_upwards [hs,hb,hp] with _ hs hb hp
      rw [csp_eq, w.bed_joint hp, hs, hb]
      simp [f, tooth]
    · filter_upwards [hs,hb] with _ hs hb
      funext x ζ; simp [e, edge, hs, hb, nib, jawMat]
  · refine ((h'.add h').sub h).congr ?_ ?_
    · filter_upwards [hs,hb,hp] with _ hs hb hp
      rw [projectTT_eq, csp_eq, cjoint_mul, cjoint_add, cjoint_sub, w.bed_joint hp, hs, hb]
      apply cjoint_congr; intro u l m k _
      exact jawTT m k _
    · filter_upwards [hs,hb] with _ hs hb
      funext x ζ
      simp only [Pi.sub_apply, Pi.add_apply, e, edge, hs, hb, tintJaw]

end Pad

section
attribute [local instance] pressData
variable [Request] [Design] [Scene] [BaseAPI] [LocalGeoAPI]

/-- One stencil in the compressed quantization. -/
def castTile [UIdx] (v : PartVeil) (i : Tile) : InkC :=
  sandwich (corePad.bed v.p i) (punch v i)

theorem compress_sum [UIdx] (w : Veil) :
    compress w.op = ∑ n ∈ spanVeil w, compress (entry w n).op := by
  unfold compress; rw [veil_sum, MatOp.sum_mul, MatOp.mul_sum]

variable [TranslateAPI] [TimeAPI] [JointAPI]

theorem compress_piece [UIdx] (v : PartVeil) :
    compress v.op = ratio v.p v.R • ∑ i, castTile v i := by
  rw [compress, plate_eq, plate_apply, MatOp.smul_mul, MatOp.mul_smul,
      MatOp.sum_mul, MatOp.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [cTile_eq, castTile, sandwich, sandwich]
  change coneBump corePad.a corePad.b ⊚
    (cSlot corePad.χ v.p i ⊚ punch v i ⊚ cSlot corePad.χ v.p i) ⊚
    coneBump corePad.a corePad.b = _
  rw [(colFin_coneBump _ _).mul_assoc, (colFin_coneBump _ _).mul_assoc, Pad.bed_alt,
      ← (rowFin_coneBump _ _).mul_assoc, Pad.bed]

theorem compression :
    Ev (∀ (v : Veil) {x : Wave}, InCone 0.4 x → compress v.op x = v.op x) := by
  filter_upwards [wide] with _ h v x hx
  rw [compress, (rowFin_coneBump _ _).mul_ap, (instant_veil v).rowFin.mul_ap,
    coneBump_fixed (by norm_num) (hx.mono (by norm_num : (0.4:ℝ) ≤ 0.45))]
  exact coneBump_fixed (by norm_num)
    ((h.cone (by norm_num) (by norm_num) v hx).mono (by linarith [h.amount]))

end

/-! ## Estimates on the operators around a window -/

abbrev PressOp (d : Page) := d.Op WaveIx WaveIx
abbrev PressSym (d : Page) := d.Sym WaveIx WaveIx

variable [Request] [Design]

section
variable [Moment]

def Pad.windowOp (w : Pad) (d : Page) (p : ℝ) (i : Tile) : PressOp d :=
  match d with
  | .space => sSlot w.χ p i
  | .cyl => w.bed p i

def Pad.tab (w : Pad) (d : Page) (p : ℝ) (i : Tile) : d.Vec → Mix :=
  match d with
  | .space => w.tip i
  | .cyl => fun ξ => w.edge p i (p • ξ)

/-- Observable sandwiched between two spare windows. -/
def innerOp (d : Page) (p : ℝ) (i : Tile) (T : PressOp d) :=
  sandwich (spare.windowOp d p i) T

def innerSym (d : Page) (p : ℝ) (i : Tile) (a : PressSym d) : PressSym d :=
  fun x ξ => spare.tab d p i ξ * (a x ξ * spare.tab d p i ξ)

theorem Pad.window_row [JointAPI] (w : Pad) (d p i) : (w.windowOp d p i).RowFin := by
  cases d
  case space => exact row_sSlot _ _ _
  case cyl => exact w.row_bed _ _

theorem Pad.window_col [JointAPI] (w : Pad) (d p i) : (w.windowOp d p i).ColFin := by
  cases d
  case space => exact col_sSlot _ _ _
  case cyl => exact w.col_bed _ _

end

variable [Scene]

structure AtPad (d : Page) (p r A : Hy ℝ) (i : Pieces)
    (T : Hy (PressOp d)) (a : Hy (PressSym d)) (w : Pad) (n : ℕ) : Prop where
  pad : Snap d faint 1 p r n 1 (w.windowOp d p i) (fun _ => w.tab d p i)
  feed : Snap d faint A p r n 1 (T ⊚ w.windowOp d p i)
    (fun x ξ => a x ξ * w.tab d p i ξ)
  read : Snap d faint A p r n 1 (w.windowOp d p i ⊚ T)
    (fun x ξ => w.tab d p i ξ * a x ξ)

/-- Calculus at the windows. -/
structure Bench (d : Page) (p r A : Hy ℝ) (i : Pieces)
    (T : Hy (PressOp d)) (a : Hy (PressSym d)) : Prop where
  range : SnapRange faint p r
  cuts (w) : AtPad d p r A i T a w 192
  pass : Ev (∀ x ξ, Pass (a x ξ) (corePad.tab d p i ξ) (spare.tab d p i ξ))

namespace Bench
variable {d : Page} {p r A : Hy ℝ} {i : Pieces} {T : Hy (PressOp d)} {a : Hy (PressSym d)}

theorem p_pos (h : Bench d p r A i T a) : Ev (0 < p) := by
  filter_upwards [h.range.hp] with _ hp using zero_lt_one.trans_le hp

variable [SnapAPI]

theorem inner (h : Bench d p r A i T a) :
    Snap d faint A p r 128 1 (innerOp d p i T) (innerSym d p i a) := by
  have h' := h.cuts spare
  simpa only [one_mul] using! h'.pad.mul (n := 128) h'.feed h.range

variable [KernelAPI]

private theorem pay {X Y : Hy (PressOp d)} {b c : Hy (PressSym d)}
    (h : Bench d p r A i T a) (hX : Snap d faint A p r 192 1 X b)
    (hY : Snap d faint A p r 64 1 Y c) (he : Ev (∀ x ξ, b x ξ = c x ξ)) :
    OMB faint 1 1 (X - Y) (A * (r/p)) := by
  have hX' : Snap d faint A p r 64 1 X b :=
    hX.adjust h.range.hp .rfl .rfl (by decide) le_rfl
  have hg : Snap d faint A p r 64 1 (X-Y) 0 := by
    refine (hX'.sub hY (by decide)).congr (.of_forall rfl) ?_
    filter_upwards [he] with _ he
    funext x ξ
    exact sub_eq_zero.mpr (he x ξ)
  exact (hg.gain (n := 48) h.range).omb h.p_pos (by decide)

theorem into (h : Bench d p r A i T a) :
    OMB faint 1 1
      (T ⊚ corePad.windowOp d p i - corePad.windowOp d p i ⊚ innerOp d p i T)
      (A * (r/p)) := by
  have h' := h.cuts corePad
  have g := (h'.pad.adjust h.range.hp .rfl .rfl
    (by decide : 128 ≤ 192) le_rfl).mul (n := 64) h.inner h.range
  simp only [one_mul] at g
  apply h.pay h'.feed g
  filter_upwards [h.pass] with _ e x ξ using (e x ξ).1

theorem leave (h : Bench d p r A i T a) :
    OMB faint 1 1
      (corePad.windowOp d p i ⊚ T - innerOp d p i T ⊚ corePad.windowOp d p i)
      (A * (r/p)) := by
  have h' := h.cuts corePad
  have g := h.inner.mul (n := 64) (h'.pad.adjust h.range.hp .rfl .rfl (by decide) le_rfl) h.range
  simp only [mul_one] at g
  apply h.pay h'.read g
  filter_upwards [h.pass] with _ e x ξ using (e x ξ).2

end Bench

/-! ### The scales -/

open scoped Years.TimePrice

variable {v : Hy PartVeil}

theorem range_one (h : PartVeil.Scale v) : SnapRange faint v.p 1 :=
  ⟨base_p h, .of_forall le_rfl, by aprice [base_p h]⟩

theorem range_space (h : PartVeil.Scale v) : SnapRange faint v.p v.R⁻¹ where
  hp := base_p h
  hr := by
    filter_upwards [h.R_pos, h.R_le] with _ l u using (one_le_inv₀ l).mpr u
  hrp := by aprice [h.R_pos, h.high, vast, big]

theorem tall (h : PartVeil.Scale v) : Ev (256 ≤ v.p) := by
  aprice [h.high, h.R_pos, h.R_le, h.p_pos, vast, big]

/-! ### Spatial bench -/

section
variable [GlideAPI] [SnapAPI] [JointAPI] [SpectralAPI]

theorem space_bench {A : Hy ℝ} {T : Hy InkS} {a : Hy (PressSym .space)}
    (h : PartVeil.Scale v) (hT : Snap .space faint A v.p v.R⁻¹ 256 1 T a)
    (ha : Ev (∀ x ξ, Block (a x ξ))) (i : Pieces) :
    Bench .space v.p v.R⁻¹ A i T a where
  range := range_space h
  cuts w := by
    have hs := range_space h
    have g : Snap .space faint 1 v.p v.R⁻¹ 256 1
        (w.windowOp .space v.p i) (fun _ => w.tab .space v.p i) :=
      (w.snap_space i hs.hp (n := 256) (by decide)).adjust hs.hp .rfl
        (by aprice [hs.hr]) le_rfl le_rfl
    constructor
    · exact g.adjust hs.hp .rfl .rfl (by decide) le_rfl
    · simpa only [mul_one] using hT.mul (n := 192) g hs
    · simpa only [one_mul] using g.mul (n := 192) hT hs
  pass := by
    filter_upwards [ha] with _ ha x ξ using Pad.pass_tip (ha x ξ) i ξ

end

/-! ### Cylinder bench, including for the momentum test -/

section
variable [GlideAPI] [SnapAPI]

omit [Request] [Design] [Scene] [GlideAPI] [SnapAPI] in
private theorem high_cap {ζ : V 4} (h : 4 ≤ ‖ζ‖) : freqCap ζ = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have g := h.trans (norm_le_rad _)
  rw [rad, Real.le_sqrt' (by norm_num)] at g
  linarith

variable {A : Hy ℝ} {T : Hy InkC} {a : Hy (PressSym .cyl)}

private theorem snap_zoom (h : PartVeil.Scale v) (hz : ZoomPDO faint A v.p T a)
    (hc : Ev (∀ x ζ, ‖ζ‖ < 4 → a x ζ = 0)) (n : ℕ) :
    Snap .cyl faint A v.p 1 n 1 T (expand v.p a) := by
  refine (hz.snap (base_p h) n 1).congr (.of_forall rfl) ?_
  filter_upwards [hc] with _ hc
  have e : cutLow a = a := by
    funext x ζ
    rw [cutLow]
    rcases lt_or_ge ‖ζ‖ 4 with l|g
    · rw [hc _ _ l, smul_zero]
    · rw [high_cap g, one_smul]
  rw [e]

variable [JointAPI] [SymbolAPI] {m : ℝ} {C : Hy ℝ}

theorem cyl_pad (h : PartVeil.Scale v) (hT : Principal faint C m T a)
    (hC : C * v.p ^ m ≲[faint] A) (i : Pieces) (w : Pad) (n : ℕ) :
    AtPad .cyl v.p 1 A i T (expand v.p a) w n := by
  have hf := w.focus (base_p h) i
  have hp := tall h
  constructor
  · exact hf.snap (base_p h) n 1
  · have g : ZoomPDO faint A v.p (T ⊚ w.bed v.p i)
        (fun x ζ => a x ζ * w.edge v.p i ζ) := by
      intro k
      exact (hT.mul (hf.zoom (k-m))).adjust (by aprice [hp, hC]) (by linarith)
    refine snap_zoom h g ?_ n
    filter_upwards [hp] with _ hp x ζ e
    rw [w.low hp i e, mul_zero]
  · have g : ZoomPDO faint A v.p (w.bed v.p i ⊚ T)
        (fun x ζ => w.edge v.p i ζ * a x ζ) := by
      intro k
      exact ((hf.zoom (k-m)).mul hT).adjust (by aprice [hp, hC]) (by linarith)
    refine snap_zoom h g ?_ n
    filter_upwards [hp] with _ hp x ζ e
    rw [w.low hp i e, zero_mul]

theorem cyl_bench [SpectralAPI] (h : PartVeil.Scale v) (hT : Principal faint C m T a)
    (ha : Ev (∀ x ζ, 1 < ‖ζ‖ → Block (a x ζ)))
    (hC : C * v.p ^ m ≲[faint] A) (i : Pieces) :
    Bench .cyl v.p 1 A i T (expand v.p a) where
  range := range_one h
  cuts w := cyl_pad h hT hC i w _
  pass := by
    filter_upwards [ha, tall h] with _ ha hp x ζ
    exact Pad.pass_edge hp i (ha x (v.p • ζ))

end

/-! ## Effective rate away from windows

In a commutator with multiplication by the ink, the ink's Lipschitz
estimate would lead to an inverse patch-scale loss, even when the
other symbol has order-one Lipschitz rate. Sometimes this is fine;
sometimes we recover this loss from a *value* bound on the latter
symbol, better by a factor of the patch radius. We work throughout
the calculation with an effective rate `s`, allowing us to specialize
to either case.
-/

def seat (d : Page) (t : ℝ) : d.M → ESU :=
  match d with
  | .space => fun x => (t,x)
  | .cyl => id

/-- The hypotheses for a gain with effective rate s: the observable has
rate r, at most s; near the ink its conjugated symbol has size smaller
in proportion to s times the patch radius. -/
structure ReadyBench (d : Page) (v : Hy PartVeil) (t r s A : Hy ℝ)
    (i : Pieces) (T : Hy (PressOp d)) (a : Hy (PressSym d)) : Prop
    extends Bench d v.p r A i T a where
  veil : PartVeil.Basic v
  rate : r ≲[faint] s
  near (x : Hy d.M) (hx : Ev (Nearby v (seat d t x))) :
    Fleet faint (A * s * v.R) 128 (innerSym d v.p i a x)

section
variable {d : Page} {t r s A : Hy ℝ} {i : Pieces} {T : Hy (PressOp d)} {a : Hy (PressSym d)}

theorem ReadyBench.one (h : ReadyBench d v t r s A i T a) : 1 ≲[faint] s :=
  (show 1 ≲[faint] r by aprice [h.range.hr]).trans h.rate

theorem d_nonneg [GeoMetric] {x y : Hy d.M} : Ev (0 ≤ d.cdist x y) := by
  cases d
  case space => exact .of_forall dist_nonneg
  case cyl => exact .of_forall (cdist_nonneg _ _)

variable [SnapAPI]

theorem Bench.ready (h : Bench d v.p r A i T a) (hv : PartVeil.Basic v)
    (hr : r ≲[faint] v.R⁻¹) (t : Hy ℝ) :
    ReadyBench d v t r v.R⁻¹ A i T a :=
  ⟨h, hv, hr, fun x _ => (h.inner.profile.fleet x).adjust (by aprice [hv.R_pos]) le_rfl⟩

theorem ReadyBench.kernel_near [GeoMetric] (h : ReadyBench d v t r s A i T a)
    (x y : Hy d.M) (he : Ev (Nearby v (seat d t x)) ∨ Ev (Nearby v (seat d t y))) :
    ‖kernel d (innerOp d v.p i T) x y‖ ≲[faint]
      A * s * v.R * v.p ^ d.dim / (1 + v.p * d.cdist x y)^111 := by
  have hp := h.range.hp
  have hd : Ev (0 ≤ d.cdist x y) := d_nonneg
  have hr := h.veil.R_pos
  have hl := (range_space h.veil.toScale).hrp
  let B : Hy ℝ := A * s * v.R * (1 + v.p * d.cdist x y)
  have hB : A * s * v.R ≲[faint] B := by unfold B; aprice [hp, hd]
  have hf : Fleet faint B 120 (innerSym d v.p i a x) := by
    rcases he with he|he
    · exact (h.near x he).adjust hB (by decide)
    · have l : A * r * d.cdist x y ≲[faint] B := by
        unfold B; aprice [hp, hd, h.rate, hr, hl]
      exact (((h.inner.profile.lip x y).adjust l le_rfl).add
        ((h.near y he).adjust hB le_rfl)).congr (.of_forall (sub_add_cancel _ _))
        |>.adjust .rfl (by decide)
  exact (h.inner.bound_at (n := 112) h.range hf
    (Budget.Bound.trans (by aprice [hp, hr, hl, h.rate]) hB) y).trans
      (by unfold B; aprice [hp, hd])

end

/-- Symbol of momentum. -/
def momEdge (z : ESU → V 4) : PressSym .cyl := fun x ζ => (z x ⬝ᵥ ζ) • 1

section
variable [SnapAPI] [GlideAPI] [JointAPI] [SpectralAPI] [SymbolAPI]
variable {C : Hy ℝ} {z : Hy (ESU → V 4)}

theorem mom_bench (h : PartVeil.Scale v) (hz : Coeff faint C z) (i : Pieces) :
    Bench .cyl v.p 1 (C*v.p) i (momOp z) (expand v.p (momEdge z)) := by
  apply cyl_bench h hz.principal_momOp
  · refine .of_forall ?_
    intro _ x ζ _ j k h
    by_contra e
    have : j ≠ k := fun g => e (congrArg Prod.fst g)
    exact h (by rw [Matrix.smul_apply, Matrix.one_apply_ne this, smul_zero])
  · simp only [Real.rpow_one]; exact .rfl

theorem mom_ready [RoughAPI] (h : PartVeil.Basic v) (hz : Coeff faint C z)
    (he : ∀ x : Hy ESU, Ev (Nearby v x) → ‖z x‖ ≲[faint] C*v.R)
    (i : Pieces) :
    ReadyBench .cyl v 0 1 1 (C*v.p) i (momOp z) (expand v.p (momEdge z)) := by
  refine ⟨mom_bench h.toScale hz i, h, .rfl, fun x hx => ?_⟩
  -- Use the same calculus for momentum with vector field frozen at x.
  exact ((mom_bench h.toScale (Coeff.const (he x hx)) i).inner.profile.fleet x).adjust
    (by aprice []) le_rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing
