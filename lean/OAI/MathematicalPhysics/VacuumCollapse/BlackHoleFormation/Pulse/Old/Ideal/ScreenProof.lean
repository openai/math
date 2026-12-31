module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Ideal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalExtractAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketSch
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy.PhysicalCarry
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketSchExact
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemRadialLemmas
import all Mathlib.Basic.Complex.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Incoming AP datum for ideal configurations

On the ideal ingoing slice the *screen* metric in the thin layer
converges to round, in depth variables. Here we deduce control of
ψ₄ in these variables, with a cutoff extension beyond the required
depth. No uniform estimates off the single v-slice are required.
The same datum works when the old solution is re-marked with a
different v-origin. Main result: `CutData.exists_left`.

Also records how extraction acts in a Schwarzschild region near past
null infinity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Matrix Filter Set AP
open AP.Scri (Sky Beam)
open scoped Topology ContDiff ComplexConjugate Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- A choice of incoming Weyl datum compatible with the ideal solution
through depth D + δ/2. -/
public structure Left [ExtractAPI] (k : ℕ) (m ε v : ℝ) (a : V 4 → Mat 4 4)
    (D : V 3 → ℝ) (δ : ℝ) (f : Beam) : Prop where
  cd {p : Sky} : p.2 ≠ 0 → ContDiffAt ℝ k f p
  spin : Scri.Weight 2 f
  zero {w} : w ≤ (2 * m)⁻¹ → ∀ u, f (w, u) = 0
  eq {b : BondiChart} {p : Pt} : b.Good p →
    (∀ q, b.h q = a (q + tx (v - p.v) 0)) →
    p.w ≤ level m ε (D (n p.u) + δ / 2) →
    f (p.w, p.u) = (extract b p).ψ 4

namespace CutData
open SmoothBranching.Extensions
open scoped AP.CR

/-!
## Converting between depth and reciprocal AP radius
-/

section Depth

variable {m ε d d' w : ℝ}

lemma level_zero (m ε : ℝ) : level m ε 0 = (2 * m)⁻¹ := by simp [level]

lemma level_depth (he : ε ≠ 0) (m w : ℝ) : level m ε (depth m ε w) = w := by
  simp [level, depth, mul_div_cancel₀ _ he]

lemma depth_level (he : ε ≠ 0) (m d : ℝ) : depth m ε (level m ε d) = d := by
  simp [level, depth, mul_div_cancel_left₀ _ he]

lemma level_pos (he : 0 < ε) (hp : 0 < level m ε d') (hd : d ≤ d') :
    0 < level m ε d :=
  inv_pos.mpr <| (inv_pos.mp hp).trans_le <| sub_le_sub_left (by gcongr) _

lemma depth_le_iff (he : 0 < ε) (hw : 0 < w) (hp : 0 < level m ε d) :
    depth m ε w ≤ d ↔ w ≤ level m ε d := by
  rw [depth, div_le_iff₀' he, sub_le_comm, ← le_inv_comm₀ hw (inv_pos.mp hp)]
  rfl

lemma level_mono (he : 0 < ε) (hp : 0 < level m ε d') (hd : d ≤ d') :
    level m ε d ≤ level m ε d' :=
  (depth_le_iff he (level_pos he hp hd) hp).mp (by rwa [depth_level he.ne'])

lemma hd_level (hp : level m ε d ≠ 0) :
    HasDerivAt (level m ε) (ε * level m ε d ^ 2) d := by
  simpa [level, div_eq_mul_inv, inv_pow] using!
    (((hasDerivAt_id' d).const_mul ε).const_sub (2 * m)).inv (inv_eq_zero.not.mp hp)

lemma cd_depth {k : ℕ∞ω} (hw : w ≠ 0) : ContDiffAt ℝ k (depth m ε) w :=
  (contDiffAt_const.sub (contDiffAt_id.inv hw)).div_const _

end Depth

/-!
## Static and angular metric formulas
-/

section ScreenMetric

open AP.BondiChart AP.Phy

variable {p : Pt} {b : BondiChart}

lemma static_matrix {a : V 4 → Mat 4 4} {ε : ℝ} (hu : p.u ≠ 0) (hw : p.w < 2)
    (hs : SchwarzAt ε a (event p)) :
    a (event p) = gmat 1 (Sch.rest ε p.w) p := by
  symm
  apply bil_ext
  intro ξ η
  rw [Phy.bil_gmat, hs]
  unfold gval yval xval zval
  rw [Phy.vrow_polar hu hw, Phy.vrow_polar hu hw]
  have hx : W (event p) = p.w := Phy.x_event hu hw
  have ha : n p.u ⬝ᵥ fderiv ℝ N (event p) ξ = 0 := by
    rw [← Phy.ang_event hu hw]
    exact Kerr.ang_dot_fderiv (x_event_lt hu hw) ξ
  rw [hx, ← dyad_real hu ha]
  rw [show W = Kerr.x from rfl, show N = Kerr.ang from rfl]
  apring

lemma rest_represents (hu : p.u ≠ 0) (hw : p.w < 2) {ε : ℝ}
    (hs : SchwarzAt ε b.h (event p)) :
    b.Represents (fun q => Sch.rest ε q.w) p where
  cd := Sch.cd_rest contDiffAt_const contDiffAt_fst.snd
  full := Sch.fullAt_rest ε hu
  z e := by apring [e]
  k e := by apring [e]
  metric := by
    rw [Phy.cg_event hu hw (l := fun _ => 1) (fun _ _ => rfl) (Sch.isEquiv_rest ε p hu)]
    exact (static_matrix hu hw hs).symm

/-- Extraction of static fields, via uniqueness. -/
public theorem extract_sch [ExtractAPI] (hb : b.Good p) {ε : ℝ}
    (hs : Along (fun q => SchwarzAt ε b.h (event q)) p) :
    extract b p = Sch.rest ε p.w := by
  change Ray b p at hb
  refine (extract_unique hb (Sch.isEquiv_rest ε) fun w hw => ?_).symm
  filter_upwards [(hb.depth hw).eventually, hs w hw] with q hq hs h
  exact rest_represents (hq h).hu (hq h).hw (hs h)

variable {a : V 4 → Mat 4 4} {v ε : ℝ}

/-- Marking change by translation in `v`. -/
structure Change (a : V 4 → Mat 4 4) (v : ℝ) (b : BondiChart) (p : Pt) : Prop where
  eq (q) : b.h q = a (q + tx (v - p.v) 0)

lemma shift_event (p : Pt) (v : ℝ) :
    event p + tx (v - p.v) 0 = ap v p.w (n p.u) := by
  rw [event, Kerr.polar, ← tx_add, add_zero, add_sub_cancel]
  rfl

lemma Change.depth (h : Change a v b p) (w : ℝ) : Change a v b (atDepth p w) := ⟨h.eq⟩

lemma Change.sch (h : Change a v b p) {q}
    (hs : SchwarzAt ε a (q + tx (v - p.v) 0)) :
    SchwarzAt ε b.h q := by
  intro ξ η
  rw [h.eq, hs, ← fderiv_comp_add_right, ← fderiv_comp_add_right]
  unfold W N
  simp [sp_add]

variable {j : ℕ∞ω} {m δ : ℝ} {D : V 3 → ℝ}

lemma rest [ExtractAPI] (bf : Buffered j m ε v a D δ)
    (hb : Ray b p) (c : Change a v b p) (hw : p.w ≤ (2 * m)⁻¹) :
    extract b p = Sch.rest ε p.w := by
  refine extract_sch hb fun w h => ?_
  have hs := bf.static (rad_n hb.hu) (w := w) ⟨h.1, h.2.trans hw⟩
  have ht := (Phy.cd_event (k := 0) (hb.depth h).hu).continuousAt.tendsto.add
    (tendsto_const_nhds (x := tx (v - (atDepth p w).v) 0))
  rw [shift_event] at ht
  exact (ht.eventually hs).mono fun _ h _ => c.sch h.2

/-! ### Ambient angular pullback -/

variable {x : V 3} {w d : ℝ}

lemma ne (h : rad x = 1) : x ≠ 0 := rad_pos_iff.mp (h.symm ▸ zero_lt_one)

lemma pd_dir (h : rad x = 1) (i) : pd i dir x = Pi.single i 1 - x i • x := by
  rw [pd, fderiv_dir (ne h), h, dir_eq h, inv_one, one_smul, dotProduct_single_one]

lemma tangent (h : rad x = 1) (i) : x ⬝ᵥ pd i dir x = 0 := by
  rw [pd_dir h, dotProduct_sub, dotProduct_single_one, dotProduct_smul, rad_eq_one.mp h,
      smul_eq_mul, mul_one, sub_self]

lemma round_apply (d x i j) :
    round (d, x) i j = pd i dir x ⬝ᵥ pd j dir x := by
  rw [← bil_single (round _), round, Coord.pullback, bil_pull, bil_one,
      jacmat_mulVec, jacmat_mulVec]; rfl

lemma round_unit (h : rad x = 1) (d i j) :
    round (d, x) i j = (1 : Mat 3 3) i j - x i * x j := by
  rw [round_apply, pd_dir h i, sub_dotProduct, smul_dotProduct, tangent h, smul_zero,
      sub_zero, single_one_dotProduct, pd_dir h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm, one_apply, Pi.single_apply]

def angVec (w : ℝ) (x : V 3) (i : Fin 3) : V 4 :=
  tx 0 ((2 - w) • pd i dir x)

lemma screen_apply (h : rad x = 1) (hw : level m ε d = w) (i j) :
    screen m ε v a (d, x) i j =
      bil (a (ap v w x)) (angVec w x i) (angVec w x j) := by
  have pd' (i) : fderiv ℝ (fun z => ap v w (dir z)) x (Pi.single i 1) = angVec w x i := by
    change pd i (fun z => tx v (((2 - w) • dir) z)) x = _
    rw [pd_tx (differentiableAt_const _) ((differentiableAt_dir (ne h)).const_smul _),
        pd_const, pd_const_smul]
    rfl
  rw [← bil_single (screen _ _ _ _ _), screen, hw, Coord.pullback, bil_pull,
      jacmat_mulVec, jacmat_mulVec, pd', pd', dir_eq h]

abbrev Trip := Fin 3 → ℂ

def dy (u : Q) : Trip := fun i => dyad u (Pi.single i 1)
def angCol (u : Q) (i : Fin 3) : AP.Row := quad 0 (dy u i) (conj (dy u i)) 0
def Z (u : Q) (w : ℝ) (s : State) : Trip := fun i => pair (s.z w) (angCol u i)

lemma ang_vrow (hu : p.u ≠ 0) (hw : p.w < 2) (i) :
    vrow p (angVec p.w (n p.u) i) = angCol p.u i := by
  simp only [vrow, angVec, sp_tx, dotProduct_smul, tangent (rad_n hu)]
  rw [(dyad_linear _).map_smul, pd_dir (rad_n hu), (dyad_linear _).map_sub,
      (dyad_linear _).map_smul, dyad_n hu, smul_zero, sub_zero, Complex.real_smul,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hw).ne')]
  simp only [tx_zero, smul_zero, neg_zero, Complex.ofReal_zero]
  rfl

/-!
### Orthogonal frame on the extended screen

Extend the screen metric in the normal direction by declaring
the normal `n` orthogonal, with norm one. Concretely use
`medium`: identity plus (screen minus round); this agrees
with that extension on the unit sphere and is defined even in
an ambient angular neighborhood.

Given AP fields, this metric has a natural coframe `U`. Its rows
are the real and imaginary parts of z on the screen, and the
normal. Thus the metric matrix is UᵀηU with η = diag(2,2,1)
(`weight`).
-/

abbrev Mat3 := Mat 3 3

def rows (Z : Trip) (x : V 3) : Mat3 :=
  of fun i j => ![(Z j).re, (Z j).im, x j] i

def weight : Mat3 := diagonal ![2, 2, 1]

def shake (z : ℂ) : Mat3 :=
  !![z.re, z.im, 0; z.im, -z.re, 0; 0, 0, 0]

lemma cross (Z T : Trip) (x y : V 3) (i j) :
    ((rows Z x)ᵀ * weight * rows T y) i j =
      2 * (Z i * conj (T j)).re + x i * y j := by
  apring

def colMap (u : Q) : AP.Row →L[ℝ] Mat3 :=
  fdCLM (fun r => rows (fun i => pair r (angCol u i)) 0)
    (fun _ _ => by apring) (fun _ _ => by apring)

def U (u : Q) (w : ℝ) (s : State) : Mat3 := rows (Z u w s) (n u)

def B (u : Q) (s : State) : Mat3 := colMap u s.t

abbrev Layer := V 3 × ℝ

def medium (m ε v : ℝ) (a : V 4 → Mat 4 4) (p : Layer) : Mat3 :=
  1 + (screen m ε v a p.swap - round p.swap)

lemma medium_eq (hu : p.u ≠ 0) (hl : p.w < 2) (hw : level m ε d = p.w)
    {s : State} (he : a (ap v p.w (n p.u)) = gmat 1 s p) :
    medium m ε v a (n p.u, d) = (U p.u p.w s)ᵀ * weight * U p.u p.w s := by
  ext i j
  simp only [medium, Prod.swap_prod_mk, Matrix.add_apply, Matrix.sub_apply]
  rw [U, cross, round_unit (rad_n hu), screen_apply (rad_n hu) hw,
    he, Phy.bil_gmat, gval, zval, zval, ang_vrow hu hl, ang_vrow hu hl]
  simp [yval, angVec, Z]
  ring

lemma U_rest (u w ε) : U u w (Sch.rest ε w) = rows (dy u) (n u) := by
  have : Z u w (Sch.rest ε w) = dy u := by funext; apring
  rw [U, this]

/-!
### The optical equations

In radial AP gauge along w, the curvature equations give

* dU/dw = B (built from the connection component t);
* dB/dw = w S U with S = `shake` ψ₄;
* twist-free condition: BᵀηU is symmetric (from Fʸ = 0).
-/

lemma twist {s : Pt → State} (hs : FullAt 1 (fun _ => 1) s p) :
    (B p.u (s p))ᵀ * weight * U p.u p.w (s p) =
      (U p.u p.w (s p))ᵀ * weight * B p.u (s p) := by
  have h : (s p).fy 1 1 2 = 0 := by
    have h := congrFun (hs.curv 1 2) 5
    rw [F_5, Fy, curl, D_const, D_const, Pi.zero_apply, Pi.zero_apply, sub_self, zero_add] at h
    exact h
  have hB : B p.u (s p) = rows (fun i => pair (s p).t (angCol p.u i)) 0 := rfl
  ext i j
  rw [hB, U, cross, cross]
  apring [h]

lemma z_hd {s : ℝ → State} {s' : State} (hd : HasDerivAt s s' w)
    (hc : s'.conn = (s w).radial w 1) :
    HasDerivAt (fun t => (s t).z t) (s w).t w ∧
    HasDerivAt (fun t => (s t).t) (w • (s w).L w 1 3) w := by
  have hb : HasDerivAt (fun t => (s t).b) (s'.conn.b) w :=
    State.bL.hasFDerivAt.comp_hasDerivAt w hd
  have ht : HasDerivAt (fun t => (s t).t) (s'.conn.t) w :=
    State.tL.hasFDerivAt.comp_hasDerivAt w hd
  have h := hb.neg.add ((hasDerivAt_id' w).ofReal_comp.smul ht)
  rw [hc, State.radial_t] at ht
  rw [hc, State.radial_b, State.radial_t] at h
  refine ⟨?_, ht⟩
  convert! h using 1
  apring

lemma U_split (u w s) : U u w s = colMap u (s.z w) + rows 0 (n u) := by
  apring

lemma L_shake (u w s) : colMap u (State.L s w 1 3) = shake (s.ψ 4) * U u w s := by
  apring

/-- First and second radial derivatives of the screen coframe. -/
lemma hd_screen [ExtractAPI] (hb : Ray b p) :
    HasDerivAt (fun t => U p.u t (extract b (atDepth p t))) (B p.u (extract b p)) p.w ∧
    HasDerivAt (fun t => B p.u (extract b (atDepth p t)))
      (p.w • (shake ((extract b p).ψ 4) * U p.u p.w (extract b p))) p.w := by
  have hf := represents_extract hb
  have hd := hf.cd.differentiableAt (by decide)
  have hs := hd.hasFDerivAt.comp_hasDerivAt p.w (hd_atDepth p p.w)
  have hc := hf.full.radial hd
  obtain ⟨hz, ht⟩ := z_hd hs hc
  constructor
  · simp_rw [U_split]
    exact ((colMap p.u).hasFDerivAt.comp_hasDerivAt p.w hz).add_const _
  · rw [← L_shake, ← map_smul]
    exact (colMap p.u).hasFDerivAt.comp_hasDerivAt p.w ht

end ScreenMetric

/-!
## Reading the Weyl signal from the screen

In a twist-free frame U, screen metric g = Uᵀ η U, along depth d,
the frame satisfies U' = U A with A = ½ g⁻¹ g'. Thus U = U₀ T for
the transport matrix T of A. The Jacobi equation

  U'' - 2εw U' = ε² w⁵ S U

(w = reciprocal affine radius, S the trace-free matrix of ψ₄)
now reads ε² S from T, A, A', g and U₀. We write this as
a contravariant tensor (`signal`) to be contracted with the
initial coframe; in fact its pairing with the initial dyad
twice gives ε² ψ₄ directly (`emit`).
-/

section ScreenFlow

open AP.Phy AP.BondiChart

def generator (g : ℝ → Mat3) (d : ℝ) : Mat3 :=
  (g d)⁻¹ * ((1 / 2 : ℝ) • deriv g d)

def accel (ε w : ℝ) (A : ℝ → Mat3) (d : ℝ) : Mat3 :=
  A d * A d + deriv A d - (2 * ε * w) • A d

def signal (ε w : ℝ) (g : ℝ → Mat3) (d : ℝ) : Mat3 :=
  let A := generator g
  let T := fund A d
  (w ^ 5)⁻¹ • (T * accel ε w A d * (g d)⁻¹ * Tᵀ)

/-! ### Optical equations on an interval -/

structure Regular (g : ℝ → Mat3) (d : ℝ) : Prop where
  det : (g d).det ≠ 0
  diff : DifferentiableAt ℝ g d
  cd : ContDiffAt ℝ 1 (generator g) d

structure Optic (m ε r : ℝ) (g f b S : ℝ → Mat3) : Prop where
  pos : 0 < r
  regular {d} : d ∈ Icc 0 r → Regular g d
  pull {d} : d ∈ Icc 0 r → g d = (f d)ᵀ * weight * f d
  twist {d} : d ∈ Icc 0 r → (b d)ᵀ * weight * f d = (f d)ᵀ * weight * b d
  hd {d} : d ∈ Icc 0 r → HasDerivAt f (b d) d
  jacobi {d} : d ∈ Icc 0 r →
    HasDerivAt b ((ε ^ 2 * level m ε d ^ 5) • (S d * f d) +
      (2 * ε * level m ε d) • b d) d

namespace Optic

variable {m ε r : ℝ} {g f b S : ℝ → Mat3} (h : Optic m ε r g f b S)
    {d : ℝ}
include h

lemma undo (hd : d ∈ Icc 0 r) : f d * (g d)⁻¹ * ((f d)ᵀ * weight) = 1 := by
  apply mul_eq_one_comm.mp
  rw [← mul_assoc, ← h.pull hd]
  exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.regular hd).det)

lemma drive (hd : d ∈ Icc 0 r) : b d = f d * generator g d := by
  have t := (((h.hd hd).matrix_transpose.matrix_mul
    (hasDerivAt_const d weight)).matrix_mul (h.hd hd))
  have e := (uniqueDiffOn_Icc h.pos d hd).eq_deriv _
    (h.regular hd).diff.hasDerivAt.hasDerivWithinAt
    (t.hasDerivWithinAt.congr_of_mem (fun _ => h.pull) hd)
  rw [generator, e, mul_zero, add_zero, h.twist hd,
      ← two_smul ℝ, smul_smul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_smul,
      ← mul_assoc, ← mul_assoc, h.undo hd, one_mul]

lemma transport : f 0 * fund (generator g) r = f r := by
  apply via_fund <;> rw [uIcc_of_le h.pos.le]
  · exact fun _ ht => (h.regular ht).cd
  · intro t ht
    rw [← h.drive ht]; exact h.hd ht

lemma accel_eq (hd : d ∈ Icc 0 r) :
    f d * accel ε (level m ε d) (generator g) d =
      (ε ^ 2 * level m ε d ^ 5) • (S d * f d) := by
  have t := (h.hd hd).matrix_mul ((h.regular hd).cd.differentiableAt one_ne_zero).hasDerivAt
  have e := (uniqueDiffOn_Icc h.pos d hd).eq_deriv _
    (h.jacobi hd).hasDerivWithinAt
    (t.hasDerivWithinAt.congr_of_mem (fun _ => h.drive) hd)
  rw [accel, mul_sub, mul_add, ← mul_assoc, mul_smul_comm, ← h.drive hd,
      ← e, add_sub_cancel_right]

lemma signal_eq (hw : level m ε r ≠ 0) :
    f 0 * signal ε (level m ε r) g r * (f 0)ᵀ * weight =
      ε ^ 2 • S r := by
  have hd := right_mem_Icc.mpr h.pos.le
  simp only [signal]
  rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, h.transport, h.accel_eq hd, mul_assoc _ (fund _ _)ᵀ, ← transpose_mul, h.transport,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_assoc (S r), mul_assoc (S r),
      mul_assoc (S r), mul_assoc _ (f r)ᵀ, h.undo hd, mul_one, smul_smul,
      mul_comm (ε ^ 2), inv_mul_cancel_left₀ (pow_ne_zero 5 hw)]

end Optic

/-! ### Spin-two readout -/

def read (M : Mat3) : ℂ := ⟨M 0 0 - M 1 1, M 0 1 + M 1 0⟩

lemma read_shake {M : Mat3} {c : ℝ} {z : ℂ} (h : M * weight = c • shake z) :
    read M = c • z := by
  have : read M = (1 / 2 : ℝ) • read (M * weight) := by apring
  rw [this, h]
  apring

def emit (u : Q) (M : Mat3) : ℂ :=
  let f := rows (dy u) (n u)
  read (f * M * fᵀ)

def turn3 (z : ℂ) : Mat3 := !![z.re, -z.im, 0; z.im, z.re, 0; 0, 0, 1]

lemma read_turn (z : ℂ) (M : Mat3) :
    read (turn3 z * M * (turn3 z)ᵀ) = z ^ 2 * read M := by apring

lemma turn_rows (z : ℂ) (Z : Trip) (x : V 3) :
    rows (fun i => z * Z i) x = turn3 z * rows Z x := by apring

lemma emit_turn {c : ℂ} (hc : c ≠ 0) {u : Q} (hu : u ≠ 0) (M : Mat3) :
    emit (c • u) M = rot c ^ (2 : ℤ) * emit u M := by
  have e : dy (c • u) = fun i => rot c * dy u i := funext fun _ => dyad_smul_left hc hu _
  simp only [emit, n_smul hc, e, turn_rows, transpose_mul]
  rw [← mul_assoc, mul_assoc (turn3 _), mul_assoc (turn3 _), read_turn]
  rfl

lemma emit_zero (u : Q) : emit u 0 = 0 := by simp [emit, read]; rfl

lemma cd_read {k : ℕ∞ω} : ContDiff ℝ k read :=
  (fdCLM read (fun _ _ => by apring) (fun _ _ => by apring)).contDiff

lemma cd_emit {k : ℕ∞ω} {p : Q × Mat3} (hu : p.1 ≠ 0) :
    ContDiffAt ℝ k (Function.uncurry emit) p := by
  have h : ContDiffAt ℝ k (fun u => rows (dy u) (n u)) p.1 := by
    apply contDiffAt_matrix.mpr
    intro i j
    have hd : ContDiffAt ℝ k (fun u => dy u j) p.1 :=
      (contDiffAt_dyad hu _).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
    fin_cases i
    · exact Complex.reCLM.contDiff.comp_contDiffAt p.1 hd
    · exact Complex.imCLM.contDiff.comp_contDiffAt p.1 hd
    · exact contDiffAt_pi.mp (contDiffAt_n hu) j
  have hf := h.comp p contDiffAt_fst
  exact cd_read.comp_contDiffAt p
    ((hf.matrix_mul contDiffAt_snd).matrix_mul hf.matrix_transpose)

/-! ### Comparing to extraction -/

def profile (m ε : ℝ) (g : Layer → Mat3) (p : Layer) : Mat3 :=
  signal ε (level m ε p.2) (fun t => g (p.1, t)) p.2

lemma hd_scaled {m ε d : ℝ} (hl : level m ε d ≠ 0)
    {b : ℝ → Mat3} {T : Mat3}
    (h : HasDerivAt b (level m ε d • T) (level m ε d)) :
    HasDerivAt (fun t => (ε * level m ε t ^ 2) • b (level m ε t))
      ((ε ^ 2 * level m ε d ^ 5) • T +
        (2 * ε * level m ε d) • (ε * level m ε d ^ 2) • b (level m ε d)) d := by
  have dl := hd_level hl
  convert! ((dl.pow 2).const_mul ε).smul (h.scomp d dl) using 1
  simp [smul_smul]
  congr 2 <;> ring

variable {j : ℕ∞ω} {m ε v δ : ℝ} {a : V 4 → Mat 4 4} {D : V 3 → ℝ}

/-- The reconstruction formula on a good ray, at a positive depth. -/
lemma compare [ExtractAPI] (bf : Buffered j m ε v a D δ) {p : Pt} {b : BondiChart}
    (hb : Ray b p) (c : Change a v b p) (hp : 0 < p.w)
    {d : ℝ} (hpos : 0 < d) (he : level m ε d = p.w)
    (hr : ∀ t ∈ Icc 0 d, Regular (fun s => medium m ε v a (n p.u, s)) t) :
    emit p.u (profile m ε (medium m ε v a) (n p.u, d)) = ε ^ 2 • (extract b p).ψ 4 := by
  have hd : 0 < level m ε d := he.symm ▸ hp
  let q t := atDepth p (level m ε t)
  have rb {t} (ht : t ∈ Icc 0 d) : Ray b (q t) :=
    hb.depth ⟨(level_pos bf.pos hd ht.2).le, (level_mono bf.pos hd ht.2).trans_eq he⟩
  let f t := U p.u (level m ε t) (extract b (q t))
  have h : Optic m ε d (fun s => medium m ε v a (n p.u, s)) f
      (fun t => (ε * level m ε t ^ 2) • B p.u (extract b (q t)))
      (fun t => shake ((extract b (q t)).ψ 4)) := {
    pos := hpos
    regular := hr _
    pull := by
      intro t ht
      refine medium_eq (rb ht).hu (rb ht).hw rfl ?_
      rw [← shift_event, ← (c.depth _).eq, ← (represents_extract (rb ht)).metric,
        Phy.cg_event (rb ht).hu (rb ht).hw (l := fun _ => 1) (fun _ _ => rfl)
          (isEquiv_extract b _ (rb ht).hu)]
    twist := by
      intro t ht
      rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
      exact congrArg (fun z => (ε * level m ε t ^ 2) • z) (twist (represents_extract (rb ht)).full)
    hd := fun {t} ht => (hd_screen (rb ht)).1.scomp (h := level m ε) t
      (hd_level (level_pos bf.pos hd ht.2).ne')
    jacobi := fun ht => hd_scaled (b := fun w => B p.u (extract b (atDepth p w)))
      (level_pos bf.pos hd ht.2).ne' (hd_screen (rb ht)).2
  }
  have he0 : (q 0).w ≤ (2 * m)⁻¹ := (level_zero m ε).le
  have h0 : f 0 = rows (dy p.u) (n p.u) := by
    rw [show f 0 = U p.u (q 0).w (extract b (q 0)) from rfl,
      rest bf (rb (left_mem_Icc.mpr hpos.le)) (c.depth _) he0, U_rest]
  have hh := h.signal_eq hd.ne'
  rw [h0, show q d = p by simp [q, he, atDepth_self]] at hh
  exact read_shake hh

/-!
### Vanishing in the static region

No assumption here about availability of the full Bondi chart
or its extent: radial constancy of the static screen suffices.
-/

lemma signal_zero {g : ℝ → Mat3} {d : ℝ} (X) (h : ∀ᶠ s in 𝓝 d, g s = X) (ε w) :
    signal ε w g d = 0 := by
  have z : generator g =ᶠ[𝓝 d] fun _ => 0 := h.eventually_nhds.mono fun s hs => by
    change g =ᶠ[𝓝 s] (fun _ => X) at hs
    simp [generator, hs.deriv_eq]
  simp [signal, accel, z.eq_of_nhds, z.deriv_eq]

lemma mpos (bf : Buffered j m ε v a D δ) : 0 < m :=
  (by norm_num : (0 : ℝ) < 0.9).trans bf.large

lemma edge_pos (bf : Buffered j m ε v a D δ) : 0 < level m ε 0 := by
  have := mpos bf
  rw [level_zero]; positivity

lemma profile_zero (bf : Buffered j m ε v a D δ) {u : Q} {d : ℝ}
    (hu : u ≠ 0) (hd : d ≤ D (n u) + δ) (he : level m ε d ≤ (2 * m)⁻¹) :
    profile m ε (medium m ε v a) (n u, d) = 0 := by
  have roof := bf.roof (rad_n hu)
  have hw := level_pos bf.pos roof.1 hd
  have hs := bf.static (rad_n hu) ⟨hw.le, he⟩
  have ht := (hd_level hw.ne').continuousAt
  have ha : ContinuousAt (fun s => ap v (level m ε s) (n u)) d :=
    continuousAt_const.tx ((continuousAt_const.sub ht).smul continuousAt_const)
  refine signal_zero ((rows (dy u) (n u))ᵀ * weight * rows (dy u) (n u)) ?_ _ _
  have hl := (level_mono bf.pos roof.1 hd).trans_lt roof.2
  filter_upwards [ha.eventually hs, ht.eventually_lt continuousAt_const hl] with t hs ht
  let p : Pt := ((v, level m ε t), u)
  have he := static_matrix (p := p) hu ht hs.2
  exact (medium_eq (p := p) (v := v) hu ht rfl he).trans (by rw [U_rest])

end ScreenFlow

/-!
## Screen estimates

The extended screen metric converges to identity at points of
the finite depth layer, in the ambient `TendsCAt` sense.
All the ingredients of the signal inherit convergence, with a
loss of two derivatives.

A cutoff to a slightly smaller layer globalizes this signal.
By compactness at large indices the resulting `maskProfile`
is regular for every depth and every unit direction, with
enough control in the uncut region for `compare`.
-/

section ScreenBounds

open AP.Phy

/-! ### Local bounds -/

variable {k : ℕ} {g : ℕ → Layer → Mat3} {p : Layer}

def along (g : Layer → Mat3) (x : V 3) (t : ℝ) : Mat3 := g (x, t)

def coeff (g : Layer → Mat3) (p : Layer) : Mat3 :=
  generator (along g p.1) p.2

abbrev tendsConst (k : ℕ∞ω) (g : ℕ → Layer → Mat3) (c : Mat3) (p : Layer) : Prop :=
  TendsCAt k atTop g (fun _ => c) p

lemma tends_slope {r : ℕ∞ω} {c} (h : tendsConst (r + 1) g c p) :
    tendsConst r (fun i q => deriv (along (g i) q.1) q.2) 0 p := by
  simpa using! (h.fderiv2 le_rfl).clm_apply (tendsCAt_fixed (c := (1 : ℝ)))

lemma tends_inverse {r : ℕ∞ω} (h : tendsConst r g 1 p) :
    tendsConst r (fun i q => (g i q)⁻¹) 1 p := by
  simpa using! h.post (contDiffAt_id.matrix_inv (by simp))

lemma tends_coeff {r : ℕ∞ω} (h : tendsConst (r + 1) g 1 p) :
    tendsConst r (fun i => coeff (g i)) 0 p := by
  simpa only [smul_zero, mul_zero] using! tends_mm (tends_inverse (h.of_le le_self_add))
    ((tendsCAt_fixed (c := (1 / 2 : ℝ))).smul (tends_slope h))

variable {m : ℝ} {ε : ℕ → ℝ}

lemma tends_level {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ∞ω}
    (hm : 0 < m) (he : Tendsto ε atTop (𝓝 0)) (p : E × ℝ) :
    TendsCAt r atTop (fun i q => level m (ε i) q.2) (fun _ => (2 * m)⁻¹) p := by
  simpa using! ((tendsCAt_fixed (c := 2 * m)).sub
    ((tendsCAt_const he).mul (tendsCAt_snd (n := r) (p := p)))).inv (by simp [hm.ne'])

lemma tends_profile (hm : 0 < m) (he : Tendsto ε atTop (𝓝 0))
    (h : ∀ t ∈ uIcc 0 p.2, tendsConst (k + 1 + 1) g 1 (p.1, t)) :
    tendsConst k (fun i => profile m (ε i) (g i)) 0 p := by
  have tf := (tends_fund (p := p.1) (t := p.2) (k := (k : ℕ∞ω) + 1) le_add_self (by simp)
    (fun t ht => tends_coeff (h t ht))).of_le le_self_add
  have hg := h p.2 right_mem_uIcc
  have gi := ((tends_inverse hg).of_le le_self_add).of_le le_self_add
  have ha := (tends_coeff hg).of_le le_self_add
  have ha' := tends_slope (tends_coeff hg)
  have w := tends_level (r := k) hm he p
  have a := ((tends_mm ha ha).add ha').sub
    ((((tendsCAt_fixed (c := 2)).mul (tendsCAt_const he)).mul w).smul ha)
  have r := ((w.pow 5).inv (by positivity)).smul
    (tends_mm (tends_mm (tends_mm tf a) gi) (tf.post contDiffAt_id.matrix_transpose))
  simpa only [mul_zero, zero_mul, add_zero, smul_zero, sub_zero] using! r

lemma ev_regular (h : tendsConst (1 + 1) g 1 p) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, Regular (along (g z.1) z.2.1) z.2.2 := by
  have hn := ((continuous_id.matrix_det.tendsto (1 : Mat3)).comp h.tendsto)
  filter_upwards [hn.eventually_ne (by simp : (1 : Mat3).det ≠ 0),
    h.eventually_differentiableAt le_self_add,
    (tends_coeff h).eventually_contDiffAt le_rfl (by decide)] with z hd hm hc
  exact ⟨hd, hm.comp z.2.2 (f := fun s => (z.2.1, s))
      ((differentiableAt_const _).prodMk differentiableAt_id),
    hc.comp z.2.2 (f := fun s => (z.2.1, s)) (contDiffAt_const.prodMk contDiffAt_id)⟩

/-! ### Depth cutoff -/

def band (D : V 3 → ℝ) (δ : ℝ) (p : Layer) : Prop :=
  p.2 ∈ Icc (-δ) (D p.1 + δ)

def mask (D : V 3 → ℝ) (δ : ℝ) (p : Layer) : ℝ :=
  Real.smoothTransition ((p.2 + δ) / δ) *
    Real.smoothTransition ((D p.1 + δ - p.2) / (δ / 2))

def maskProfile (m e : ℝ) (D : V 3 → ℝ) (δ : ℝ) (h : Layer → Mat3) (p : Layer) : Mat3 :=
  mask D δ p • profile m e h p

variable {D : V 3 → ℝ} {δ : ℝ}

lemma outside (h : ¬band D δ p) (hc : ContinuousAt D p.1) :
    ∀ᶠ q in 𝓝 p, ¬band D δ q := by
  by_cases hl : -δ ≤ p.2
  · exact ((((hc.comp continuousAt_fst).add continuousAt_const).eventually_lt continuousAt_snd)
      (lt_of_not_ge fun he => h ⟨hl, he⟩)).mono fun _ he hb => he.not_ge hb.2
  · exact (continuousAt_snd.eventually_lt continuousAt_const (lt_of_not_ge hl)).mono
      fun _ he hb => he.not_ge hb.1

lemma mask_zero (hm : 0 < δ) (h : ¬band D δ p) : mask D δ p = 0 := by
  simp [mask, div_le_iff₀ hm, div_le_iff₀ (half_pos hm),
    ← le_neg_iff_add_nonpos_right]
  exact (not_and_or.mp h).imp (fun hl => (lt_of_not_ge hl).le) fun hu => (lt_of_not_ge hu).le

lemma mask_one (hm : 0 < δ) (hl : 0 ≤ p.2) (hu : p.2 ≤ D p.1 + δ / 2) :
    mask D δ p = 1 := by
  rw [mask, Real.smoothTransition.one_of_one_le
      ((one_le_div hm).mpr (le_add_of_nonneg_left hl)), one_mul]
  exact Real.smoothTransition.one_of_one_le <|
    (one_le_div (half_pos hm)).mpr (by rwa [le_sub_comm, add_sub_assoc, sub_half])

lemma cd_mask (hd : ContDiffAt ℝ k D p.1) : ContDiffAt ℝ k (mask D δ) p := by
  have f : ContDiff ℝ k Real.smoothTransition := Real.smoothTransition.contDiff (n := k)
  exact (f.comp_contDiffAt p ((contDiffAt_snd.add contDiffAt_const).div_const _)).mul
    (f.comp_contDiffAt p ((((hd.comp p contDiffAt_fst).add contDiffAt_const).sub
      contDiffAt_snd).div_const _))

lemma cut_zero (hm : 0 < δ) (h : ¬band D δ p) (e : ℝ) (g : Layer → Mat3) :
    maskProfile m e D δ g p = 0 := by rw [maskProfile, mask_zero hm h, zero_smul]

/-! ### Uniform regularity -/

variable {j : ℕ} {v : ℕ → ℝ} {a : ℕ → V 4 → Mat 4 4}
    (G : Gathers j m ε v a D δ) (hk : k + 2 ≤ j)

include G hk

lemma tends_medium (hx : rad p.1 = 1) (hb : band D δ p) :
    tendsConst (k + 1 + 1) (fun i => medium m (ε i) (v i) (a i)) 1 p := by
  have hs := (((tendsCAt_snd (p := p)).prodMk tendsCAt_fst).andThen (G.tends hx hb))
  have h := ((tendsCAt_fixed (c := (1 : Mat3))).add
    (hs.sub hs.contDiffAt.tendsCAt)).of_le
      (show (k : ℕ∞ω) + 1 + 1 ≤ j by exact_mod_cast (show k + 1 + 1 ≤ j from hk))
  simpa using! h

lemma tends_cut (hx : rad p.1 = 1) :
    tendsConst k (fun i => maskProfile m (ε i) D δ (medium m (ε i) (v i) (a i))) 0 p := by
  by_cases hb : band D δ p
  · have prof := tends_profile (p := p) (k := k) (mpos (G.buffered 0)) G.small
      (fun _ ht => tends_medium G hk hx <| ordConnected_Icc.uIcc_subset
        ⟨neg_nonpos.mpr G.margin.le, add_nonneg (G.depth_pos hx).le G.margin.le⟩ hb ht)
    have mask := cd_mask (δ := δ) (p := p) (k := k)
      ((G.cd hx).of_le (by exact_mod_cast (show k ≤ j by omega)))
    simpa using! mask.tendsCAt.smul prof
  · exact tendsCAt_fixed.congr
      ((tendsto_snd.eventually (outside hb (G.cd hx).continuousAt)).mono
        fun _ h => (cut_zero G.margin h _ _).symm) (EventuallyEq.refl _ _)

structure Safe (k : ℕ) (m e : ℝ) (D : V 3 → ℝ) (δ : ℝ)
    (g : Layer → Mat3) (p : Layer) : Prop where
  cd : ContDiffAt ℝ k (maskProfile m e D δ g) p
  reg : band D δ p → Regular (along g p.1) p.2

lemma ev_safe (hx : rad p.1 = 1) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, Safe k m (ε z.1) D δ (medium m (ε z.1) (v z.1) (a z.1)) z.2 := by
  have hc := (tends_cut G hk hx).eventually_contDiffAt le_rfl (by simp)
  by_cases hb : band D δ p
  · exact (hc.and (ev_regular ((tends_medium G hk hx hb).of_le
      (add_le_add_left le_add_self 1)))).mono fun _ h => ⟨h.1, fun _ => h.2⟩
  · exact (hc.and (tendsto_snd.eventually (outside hb (G.cd hx).continuousAt))).mono
      fun _ h => ⟨h.1, fun hb => (h.2 hb).elim⟩

lemma uniform : ∀ᶠ i in atTop, ∀ p : Layer, rad p.1 = 1 →
    Safe k m (ε i) D δ (medium m (ε i) (v i) (a i)) p := by
  have K := isCompact_rad_eq (n := 3) 1
  obtain ⟨M, hM⟩ := (K.image_of_continuousOn
    (show ContinuousOn D _ from fun _ hx => (G.cd hx).continuousAt.continuousWithinAt)).bddAbove
  have he := (K.prod (isCompact_Icc (a := -δ) (b := M + δ))).eventually_all
    (p := fun i => Safe k m (ε i) D δ (medium m (ε i) (v i) (a i))) fun _ hz => ev_safe G hk hz.1
  refine he.mono fun i h p hx => ?_
  by_cases hb : band D δ p
  · exact h p ⟨hx, hb.1, hb.2.trans (add_le_add_left (hM ⟨p.1, hx, rfl⟩) _)⟩
  · exact ⟨contDiffAt_const.congr_of_eventuallyEq
      ((outside hb (G.cd hx).continuousAt).mono fun _ h => cut_zero G.margin h _ _),
      fun h => (hb h).elim⟩

end ScreenBounds

/-!
## Incoming Weyl datum, final construction
-/

section ScreenProof

open AP.Phy

def beam (m ε v : ℝ) (a : V 4 → Mat 4 4) (D : V 3 → ℝ) (δ : ℝ) : Beam :=
  open Classical in
  fun p => if p.2 = 0 then 0 else
    (ε ^ 2)⁻¹ • emit p.2 (maskProfile m ε D δ (medium m ε v a) (n p.2, depth m ε p.1))

variable {j k : ℕ} {m δ : ℝ} {D : V 3 → ℝ}

section

variable {ε v : ℝ} {a : V 4 → Mat 4 4}
    (bf : Buffered j m ε v a D δ)
    (margin : 0 < δ)
    (ok : ∀ p : Layer, rad p.1 = 1 → Safe k m ε D δ (medium m ε v a) p)

lemma beam_spin : Scri.Weight 2 (beam m ε v a D δ) := by
  intro w c u hc hu
  simp only [beam, ite_eq_right (smul_ne_zero hc hu), ite_eq_right hu, n_smul hc, emit_turn hc hu,
    mul_smul_comm]

include bf margin

lemma beam_zero {w} (hw : w ≤ (2 * m)⁻¹) (u) : beam m ε v a D δ (w, u) = 0 := by
  by_cases hu : u = 0
  · simp [beam, hu]
  rw [beam, ite_eq_right hu]
  by_cases hb : band D δ (n u, depth m ε w)
  · rw [maskProfile, profile_zero bf hu hb.2 ((level_depth bf.pos.ne' m w).trans_le hw),
      smul_zero, emit_zero, smul_zero]
  · rw [cut_zero margin hb, emit_zero, smul_zero]

include ok

lemma cd_beam {p : Sky} (hu : p.2 ≠ 0) :
    ContDiffAt ℝ k (beam m ε v a D δ) p := by
  by_cases hw : p.1 = 0
  · have hl : p.1 < (2 * m)⁻¹ := by simpa only [level_zero, hw] using edge_pos bf
    exact contDiffAt_const.congr_of_eventuallyEq
      ((continuousAt_fst.eventually_lt continuousAt_const hl).mono
        fun _ h => beam_zero bf margin h.le _)
  · have f : ContDiffAt ℝ k (fun q : Sky => (n q.2, depth m ε q.1)) p :=
      ((contDiffAt_n hu).comp p contDiffAt_snd).prodMk
        ((cd_depth hw).comp p contDiffAt_fst)
    have g := (ok (n p.2, depth m ε p.1) (rad_n hu)).cd.comp p f
    refine (contDiffAt_const (c := (ε ^ 2)⁻¹) |>.smul
      ((cd_emit ?_).comp p (contDiffAt_snd.prodMk g))).congr_of_eventuallyEq ?_
    · exact hu
    · filter_upwards [continuousAt_snd.eventually_ne hu] with q h
      rw [beam, ite_eq_right h]; rfl

lemma left [ExtractAPI] : Left k m ε v a D δ (beam m ε v a D δ) where
  cd := cd_beam bf margin ok
  spin := beam_spin
  zero := beam_zero bf margin
  eq {b} {p} hb sh hw := by
    change Ray b p at hb
    have c : Change a v b p := ⟨sh⟩
    by_cases hl : p.w ≤ (2 * m)⁻¹
    · rw [beam_zero bf margin hl, rest bf hb c hl]
      rfl
    push Not at hl
    rw [← level_zero m ε] at hl
    have hp := (edge_pos bf).trans hl
    have hpos := not_le.mp (mt (depth_le_iff bf.pos hp (edge_pos bf)).mp hl.not_ge)
    have hx := rad_n hb.hu
    have hh : D (n p.u) + δ / 2 ≤ D (n p.u) + δ := by gcongr; exact half_le_self margin.le
    have hd := (depth_le_iff bf.pos hp (level_pos bf.pos (bf.roof hx).1 hh)).mpr hw
    have he := compare bf hb c hp hpos (level_depth bf.pos.ne' m p.w)
      (fun t ht => (ok (n p.u, t) hx).reg
        ⟨(neg_nonpos.mpr margin.le).trans ht.1, (ht.2.trans hd).trans hh⟩)
    rw [beam, ite_eq_right hb.hu, maskProfile, mask_one margin hpos.le hd, one_smul, he,
        inv_smul_smul₀ (pow_ne_zero 2 bf.pos.ne')]

end

/-- Incoming datum with limit. The values on rays only need ψ₄ to
be read in the region where a good chart is available. The signal
defined solely from the screen gives an extension even without
a chart, so this region needn't be known in advance. Convergence of
ε² times the datum is asserted locally everywhere in depth variables. -/
public theorem exists_left [ExtractAPI] {k j : ℕ} (hk : k + 2 ≤ j)
    {m : ℝ} {ε v : ℕ → ℝ} {a : ℕ → V 4 → Mat 4 4} {D : V 3 → ℝ} {δ : ℝ}
    (G : Gathers j m ε v a D δ) :
    ∃ f : ℕ → Beam, (∀ᶠ i in atTop, Left k m (ε i) (v i) (a i) D δ (f i)) ∧
      ∀ (d : ℝ) {u : Q}, u ≠ 0 →
        TendsCAt (k : ℕ∞ω) atTop
          (fun i (p : Sky) => (ε i : ℂ) ^ 2 * f i (level m (ε i) p.1, p.2))
          (fun _ => 0) (d, u) := by
  refine ⟨fun i => beam m (ε i) (v i) (a i) D δ,
    (uniform G hk).mono (fun i h => left (G.buffered i) G.margin h), ?_⟩
  intro d u hu
  have h := ((tendsCAt_snd (p := (d, u))).prodMk
    ((((tendsCAt_snd (p := (d, u))).post (contDiffAt_n hu)).prodMk tendsCAt_fst).andThen
      (tends_cut G hk (rad_n hu)))).post (cd_emit (by exact hu))
  refine h.congr ?_ (Eventually.of_forall fun _ => emit_zero _)
  filter_upwards [tendsto_snd.eventually (continuousAt_snd.eventually_ne hu)] with z hz
  have he := (G.buffered z.1).pos.ne'
  rw [beam, ite_eq_right hz, depth_level he, ← Complex.ofReal_pow, ← Complex.real_smul,
      smul_inv_smul₀ (pow_ne_zero 2 he)]
  rfl

end ScreenProof

end CutData

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal
