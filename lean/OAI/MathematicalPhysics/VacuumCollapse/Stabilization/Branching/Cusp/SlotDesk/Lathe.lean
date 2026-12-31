module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.StabCuspSlotAligning
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspConstruct
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Indicial
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk.Lathe

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Building the slot vector field

V.F3.4/Hc4. Work through the `N` correction steps, reading
an additional background derivative at each step. The debt from
level k to level k+1 is

    M₀ W + M₁ DW + M₂ D²W,

where W is row k, D the folded time derivative, and M the
higher part of the indicial operator. Take D² via an ordinary
Fréchet differential of the formula for DW on level-k lenses:
once row velocities through k are known, this is a static recipe.
No higher ODEs run at the same row.

Also keep the triangularity and affine dependence on all wave slots,
including those not played back (the guard `Used` need not be tested
when assigning a debt to a key).
-/

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame Set Filter SmoothBranching.Weyl Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

open Indicial
open scoped SmoothBranching.Weyl.Fast

open SmoothBranching.Extensions Stabilization

variable {θ : Turf} {k n : ℕ}

/-- Read depth at row k. -/
def D (θ : Turf) (k : ℕ) := N θ + θ.a + 3 + k

abbrev LensK (θ : Turf) (k : ℕ) := Lens θ (D θ k)

theorem depth_le (hθ : θ.Valid) (hk : k ≤ N θ) : D θ k ≤ depth θ := by
  have := room hθ
  unfold D depth
  omega

theorem head_le : θ.a+1 ≤ D θ k := by unfold D; omega

theorem frame_le : θ.a ≤ D θ k := (Nat.le_succ _).trans head_le

/-- Zero the wave slots before computing debt coefficients, which
only depend on background. -/
def rest (a : Lens θ n) : Lens θ n := (a.r, (a.frame, 0), a.g)

def rate (a : LensK θ k) : Mat 10 10 :=
  ((rest a).low head_le).R

def slice (a : LensK θ k) : Slice := (rest a).alc head_le

def symbol (a : LensK θ k) : Triple :=
  code a.r (-2 * a.view.mixed)⁻¹ (jar (N θ) (slice a) 0) - base (rate a)

def frameVel (a : LensK θ k) : Slot θ.a := ((rest a).low frame_le).vel

def db (a : LensK θ 0) : Mat 4 10 :=
  let b := (rest a).low head_le
  fderiv ℝ View.back b.view (b.step (frameVel a, 0)).view

def gauge (a : LensK θ 0) : Mat 4 2 :=
  (db a + a.view.back * rate a) * a.view.J - a.view.Z * a.r.spin

def prev (a : LensK θ (k+1)) : LensK θ k := a.low (Nat.le_succ (D θ k))

/-- Folded derivative of current word given that row's velocity.
For row zero use the lift equation. -/
def dash : (k : ℕ) → LensK θ k → Slots θ → Word
  | 0, a, _ => WOp.C (rate a * a.view.J)
  | k+1, a, v =>
    if hk : k < N θ then v.wave.correction ⟨k,hk⟩ + col a.r (a.view.row (k+1))
    else 0

def second (v : LensK θ k → Slots θ) (a : LensK θ (k+1)) : Word :=
  let f := fun b => dash k b (v b)
  let b := prev a
  fderiv ℝ f b (Lens.step (n := D θ k) a (v b)) + col a.r (f b)

def debt (v : LensK θ k → Slots θ) (a : LensK θ (k+1)) : Word :=
  let b := prev a
  symbol b 0 * b.view.row k + symbol b 1 * dash k b (v b) + symbol b 2 * second v a

def diag (R : Mat 10 10) (r : Rates) (m : Mono) (A : Mat 10 2) : Mat 10 2 :=
  R * A - (m.gain r.speed • A + A * r.spin)

def key (m : CorrKey θ) (q : WaveSlots θ) : Mat 10 2 := Matrix.of (q.2 m)

def advance (v : LensK θ k → Slots θ) (a : LensK θ (k+1)) : Slots θ :=
  let w := v (prev a)
  (w.frame, w.wave.1, fun m =>
    if m.1.val = k then
      diag (rate a) a.r m.2 (key m a.q.wave) - (debt v a).coeff m.2
    else key m w.wave)

/-- Velocity through a given row (all remaining keys returned as zero). -/
def velocity : (k : ℕ) → LensK θ k → Slots θ
  | 0 => fun a => (frameVel a, gauge a, 0)
  | k+1 => advance (velocity k)

def full (a : Readout θ) : Slots θ :=
  if h : D θ (N θ) ≤ depth θ then velocity (N θ) (a.low h) else 0

/-! ### Smoothness -/

private theorem cd_rest {a : Lens θ n} : ContDiffAt ℝ ∞ rest a :=
  contDiffAt_fst.prodMk ((contDiffAt_snd.fst.fst.prodMk contDiffAt_const).prodMk contDiffAt_snd.snd)

theorem fineRest {a : Lens θ n} (ha : a.Fine) : (rest a).Fine :=
  ⟨ha.bright, ha.ok, ha.good⟩

private theorem cd_prev {a : LensK θ (k+1)} : ContDiffAt ℝ ∞ prev a :=
  cd_low (Nat.le_succ _)

theorem fine_prev {a : LensK θ (k+1)} (ha : a.Fine) : (prev a).Fine := ha

abbrev widthK (θ : Turf) (k : ℕ) := k * (N θ+20)

theorem depth_row (w : View θ) (k) : (w.row k).depth ≤ widthK θ k :=
  WOp.depth_le.mpr ((w.used_row k).mono (fun _ h => h.1.1))

theorem depth_col (r : Rates) {W : Word} {k} (h : W.depth ≤ k) : (col r W).depth ≤ k :=
  WOp.depth_le.mpr (col_on (WOp.depth_le.mp h) _)

theorem depth_dash (k) (a : LensK θ k) (v) : (dash k a v).depth ≤ widthK θ k := by
  cases k with
  | zero => simp [dash]
  | succ k =>
    rw [dash]
    split
    · refine WOp.depth_add_le ?_ (depth_col _ (depth_row ..))
      exact WOp.depth_le.mpr ((WaveSlots.used_correction _ _).mono (fun _ h => h.1.1))
    · simp

theorem depth_symbol (a : LensK θ k) (j) : (symbol a j).depth ≤ N θ + 3 := by
  refine WOp.depth_le.mpr ((WOp.depth_le.mp (depth_code _ a.r _ j)).sub (WOp.depth_le.mp ?_))
  fin_cases j <;> simp [base]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

theorem d_line {f : E → F} (h : DifferentiableAt ℝ f x) (v) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have e : x + (0:ℝ) • v = x := by simp
  have := h.hasFDerivAt
  conv at this => arg 3; rw [← e]
  exact this.comp_hasDerivAt _ (hd_line ..)

theorem depth_fd {f : E → Word} {m} (h : ∀ x, (f x).depth ≤ m) (v) :
    (fderiv ℝ f x v).depth ≤ m := by
  by_cases d : DifferentiableAt ℝ f x
  · exact WOp.depth_of_hasDerivAt (.of_forall fun _ => h _) (d_line d v)
  · rw [fderiv_zero_of_not_differentiableAt d]
    simp

theorem depth_second (v : LensK θ k → Slots θ) (a : LensK θ (k+1)) :
    (second v a).depth ≤ widthK θ k := by
  refine WOp.depth_add_le ?_ (depth_col _ (depth_dash ..))
  exact depth_fd (fun _ => depth_dash ..) _

private theorem cd_C {m n : Type} [Fintype m] [Fintype n] {f : E → Matrix m n ℝ}
    (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => WOp.C (f y)) x :=
  (WOp.singleL (m := m) (n := n) 0).contDiff.comp_contDiffAt _ h

private theorem cd_spin {r : E → Rates} (h : ContDiffAt ℝ ∞ r x) :
    ContDiffAt ℝ ∞ (fun y => (r y).spin) x :=
  (contDiffAt_const.mul (Rates.contDiff_ω.comp_contDiffAt _ h)).smul contDiffAt_const

private theorem cd_col {r : E → Rates} {f : E → Word} {m}
    (hr : ContDiffAt ℝ ∞ r x) (hf : ContDiffAt ℝ ∞ f x)
    (d : ∀ y, (f y).depth ≤ m) :
    ContDiffAt ℝ ∞ (fun y => col (r y) (f y)) x :=
  (WOp.contDiffAt_grading (Rates.contDiff_speed.comp_contDiffAt _ hr) hf (.of_forall d)).add
    (WOp.contDiffAt_mul hf (cd_C (cd_spin hr)) (.of_forall d)
      (.of_forall (fun _ => (WOp.depth_C _).le)))

private theorem cd_diag {R : E → Mat 10 10} {r : E → Rates} {A : E → Mat 10 2}
    (m : Mono) (hR : ContDiffAt ℝ ∞ R x) (hr : ContDiffAt ℝ ∞ r x)
    (hA : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun y => diag (R y) (r y) m (A y)) x :=
  (hR.matrix_mul hA).sub (((m.gainL.contDiff.comp_contDiffAt _
    (Rates.contDiff_speed.comp_contDiffAt _ hr)).smul hA).add (hA.matrix_mul (cd_spin hr)))

private theorem cd_base {R : E → Mat 10 10} (h : ContDiffAt ℝ ∞ R x) :
    ContDiffAt ℝ ∞ (fun y => base (R y)) x := by
  refine contDiffAt_pi.mpr fun j => ?_
  fin_cases j
  · exact (cd_C h).neg
  · exact contDiffAt_const
  · exact contDiffAt_const

private theorem cd_corr {q : E → Slots θ} (h : ContDiffAt ℝ ∞ q x) (k) :
    ContDiffAt ℝ ∞ (fun y => (q y).wave.correction k) x :=
  (WaveSlots.correctionL k).contDiff.comp_contDiffAt _ h.snd

def keyL (m : CorrKey θ) : WaveSlots θ →L[ℝ] Mat 10 2 :=
  show WaveSlots θ →L[ℝ] (Fin 10 → Fin 2 → ℝ) from
    (ContinuousLinearMap.proj m).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem cd_key {q : E → Slots θ} (m : CorrKey θ) (h : ContDiffAt ℝ ∞ q x) :
    ContDiffAt ℝ ∞ (fun y => key m (q y).wave) x :=
  (keyL m).contDiff.comp_contDiffAt _ h.snd

section
variable [AlignAPI] (hθ : θ.Valid)
include hθ

theorem cd_rate {a : LensK θ k} (ha : a.Fine) : ContDiffAt ℝ ∞ rate a := by
  have h := fine_low (fineRest ha) head_le
  exact (AlignAPI.cd_R hθ h).1.slotComp ((cd_low head_le).comp _ cd_rest) rfl

theorem cd_frame {a : LensK θ k} (ha : a.Fine) : ContDiffAt ℝ ∞ frameVel a := by
  have h := fine_low (fineRest ha) frame_le
  exact (AlignAPI.cd_vel hθ h).slotComp ((cd_low frame_le).comp _ cd_rest) rfl

omit [AlignAPI] hθ in
private theorem cd_mapParam {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (f : F → G → H) (g : E → F) {z : G}
    (hf : ContDiffAt ℝ ∞ (fun p : F × G => f p.1 p.2) (g x,z))
    (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun e => f (g e))) (x,z) :=
  hf.slotComp ((hg.slotComp contDiffAt_fst rfl).prodMk contDiffAt_snd) rfl

theorem cd_slice {a : LensK θ k} (ha : a.Fine) :
    ContDiffAt ℝ ∞ (Function.uncurry slice) (a,0) := by
  have d := AlignAPI.cd_alc hθ head_le (fineRest ha)
  exact cd_mapParam (fun b => b.alc head_le) rest d cd_rest

variable [TransportAPI]

theorem cd_symbol {a : LensK θ k} (ha : a.Fine) :
    ContDiffAt ℝ ∞ symbol a := by
  have dp := Jar.cd_param (k := ∞) (n := N θ) ((cd_slice hθ ha).of_le (by
    calc
      _ ≤ ∞ + ∞ := add_le_add le_rfl nat_infty
      _ = ∞ := by rfl))
  have dj := dp.slotComp ((contDiffAt_id (x := a)).prodMk contDiffAt_const) rfl
  have hm := (TransportAPI.smooth hθ ha).cd_mixed.slotComp (Lens.cd_view.contDiffAt (x := a)) rfl
  have de := ((contDiffAt_const (c := -2)).mul hm).inv
    (mul_ne_zero (by norm_num) (TransportAPI.facts hθ ha).mixed.ne)
  have ds := cdAt_app₃ code cd_code contDiffAt_fst de dj
  exact ds.sub (cd_base (cd_rate hθ ha))

theorem cd_db {a : LensK θ 0} (ha : a.Fine) :
    ContDiffAt ℝ ∞ db a := by
  have b := (cd_low head_le).comp _ (cd_rest (a := a))
  have dv := Lens.cd_view.comp_contDiffAt _ (Lens.cd_step b ((cd_frame hθ ha).prodMk
    (contDiffAt_const (c := 0))))
  have d := (TransportAPI.smooth hθ (fine_low (fineRest ha) head_le)).cd_back
  have h := ((d.fderiv_right (by simp)).slotComp (Lens.cd_view.comp_contDiffAt _ b) rfl).clm_apply dv
  exact h

omit [AlignAPI] in
private theorem cd_j {a : LensK θ k} (ha : a.Fine) :
    ContDiffAt ℝ ∞ (fun a => a.view.J) a :=
  (TransportAPI.smooth hθ ha).cd_J.slotComp Lens.cd_view.contDiffAt rfl

theorem cd_gauge {a : LensK θ 0} (ha : a.Fine) :
    ContDiffAt ℝ ∞ gauge a := by
  have d := (TransportAPI.smooth hθ ha).cd_back.slotComp (Lens.cd_view.contDiffAt (x := a)) rfl
  have dz : ContDiffAt ℝ ∞ (fun a => a.view.Z) a := contDiffAt_snd.fst.snd.fst
  exact (((cd_db hθ ha).add (d.matrix_mul (cd_rate hθ ha))).matrix_mul (cd_j hθ ha)).sub
    (dz.matrix_mul (cd_spin contDiffAt_fst))

omit [AlignAPI] in
private theorem cd_row {a : LensK θ k} (ha : a.Fine) :
    ContDiffAt ℝ ∞ (fun a => a.view.row k) a := by
  cases k with
  | zero => exact cd_C (cd_j hθ ha)
  | succ k =>
    simp only [View.row]
    split
    · exact cd_corr contDiffAt_snd.fst _
    · exact contDiffAt_const

variable {v : LensK θ k → Slots θ}

theorem cd_dash {a : LensK θ k} (ha : a.Fine) (dv : ContDiffAt ℝ ∞ v a) :
    ContDiffAt ℝ ∞ (fun b => dash k b (v b)) a := by
  cases k with
  | zero => exact cd_C ((cd_rate hθ ha).matrix_mul (cd_j hθ ha))
  | succ k =>
    simp only [dash]
    split
    · exact (cd_corr dv _).add (cd_col contDiffAt_fst (cd_row hθ ha) (fun _ => depth_row ..))
    · exact contDiffAt_const

variable {a : LensK θ (k+1)}

theorem cd_second (ha : a.Fine) (dv : ContDiffAt ℝ ∞ v (prev a)) :
    ContDiffAt ℝ ∞ (second v) a := by
  have d := cd_dash hθ (fine_prev ha) dv
  have s := Lens.cd_step (n := D θ k) contDiffAt_id (dv.slotComp (cd_prev (a := a)) rfl)
  have c := cd_col contDiffAt_fst (d.slotComp (cd_prev (a := a)) rfl) (fun _ => depth_dash ..)
  have e := (((d.fderiv_right (by simp)).slotComp cd_prev rfl).clm_apply s).add c
  exact e

theorem cd_debt (ha : a.Fine) (dv : ContDiffAt ℝ ∞ v (prev a)) :
    ContDiffAt ℝ ∞ (debt v) a := by
  have hb := fine_prev ha
  have p := cd_prev (a := a)
  have s := contDiffAt_pi.mp ((cd_symbol hθ hb).slotComp p rfl)
  have d j : ∀ᶠ b in 𝓝 a, (symbol (prev b) j).depth ≤ N θ + 3 :=
    .of_forall fun _ => depth_symbol ..
  have h0 := WOp.contDiffAt_mul (s 0) ((cd_row hθ hb).slotComp p rfl) (d 0)
    (.of_forall fun _ => depth_row ..)
  have h1 := WOp.contDiffAt_mul (s 1) ((cd_dash hθ hb dv).slotComp p rfl) (d 1)
    (.of_forall fun _ => depth_dash ..)
  have h2 := WOp.contDiffAt_mul (s 2) (cd_second hθ ha dv) (d 2)
    (.of_forall fun _ => depth_second ..)
  exact (h0.add h1).add h2

set_option backward.isDefEq.respectTransparency.types false in
private theorem cd_advance (ha : a.Fine) (dv : ContDiffAt ℝ ∞ v (prev a)) :
    ContDiffAt ℝ ∞ (advance v) a := by
  have d := dv.slotComp (cd_prev (a := a)) rfl
  unfold advance
  dsimp only
  refine d.fst.prodMk (d.snd.fst.prodMk (contDiffAt_pi.mpr fun m => ?_))
  split
  · have w := (cd_diag m.2 (cd_rate hθ ha) contDiffAt_fst (cd_key m contDiffAt_snd.fst)).sub
      (WOp.contDiffAt_coeff (cd_debt hθ ha dv) m.2)
    exact w
  · exact cd_key m d

theorem cd_vel {b : LensK θ k} (hb : b.Fine) : ContDiffAt ℝ ∞ (velocity k) b := by
  induction k with
  | zero =>
    rw [velocity]
    exact (cd_frame hθ hb).prodMk ((cd_gauge hθ hb).prodMk contDiffAt_const)
  | succ k ih =>
    rw [velocity]
    exact cd_advance hθ hb (ih (fine_prev hb))

theorem cd_full {b : Readout θ} (hb : b.Fine) : ContDiffAt ℝ ∞ full b := by
  unfold full
  have h := depth_le hθ le_rfl
  simp only [dite_eq_left h]
  exact (cd_vel hθ (fine_low hb h)).slotComp (cd_low h) rfl

end

/-! ### Partial reads and blends

Along vertical fibers. Use a partial ternary relation to see
triangularity and affinity simultaneously, including under horizontal
differentiation.
-/

def Blend (c : ℝ) (x y z : E) := z = x + c • (y - x)

variable {c : ℝ}

namespace Blend

variable {x₁ y₁ z₁ x₂ y₂ z₂ : E}

theorem refl (c) (x : E) : Blend c x x x := by simp [Blend]

theorem eq (h : Blend 0 x₁ y₁ z₁) : x₁ = z₁ := by simpa [Blend] using h.symm

theorem add (h : Blend c x₁ y₁ z₁) (i : Blend c x₂ y₂ z₂) :
    Blend c (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  rw [h, i]; unfold Blend; rw [add_add_add_comm, ← smul_add, sub_add_sub_comm]

theorem sub (h : Blend c x₁ y₁ z₁) (i : Blend c x₂ y₂ z₂) :
    Blend c (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  rw [h, i]; unfold Blend; rw [add_sub_add_comm, ← smul_sub, sub_sub_sub_comm]

theorem smul (h : Blend c x₁ y₁ z₁) (d : ℝ) :
    Blend c (d • x₁) (d • y₁) (d • z₁) := by
  rw [h]; unfold Blend; rw [smul_add, smul_comm d c, smul_sub d]

theorem map (h : Blend c x₁ y₁ z₁) (f : E →L[ℝ] F) : Blend c (f x₁) (f y₁) (f z₁) := by
  rw [h]; simp [Blend]

theorem deriv {x y z : ℝ → E}
    (h : ∀ᶠ t in 𝓝 0, Blend c (x t) (y t) (z t))
    (dx : HasDerivAt x x₁ 0) (dy : HasDerivAt y y₁ 0) (dz : HasDerivAt z z₁ 0) :
    Blend c x₁ y₁ z₁ :=
  dz.unique ((dx.add ((dy.sub dx).const_smul c)).congr_of_eventuallyEq h)

variable {m n p : ℕ} {x y z : Mat m n}

theorem mulL (h : Blend c x y z) (A : Mat p m) : Blend c (A*x) (A*y) (A*z) := by
  rw [h]; simp [Blend, Matrix.mul_add, Matrix.mul_sub]

theorem mulR (h : Blend c x y z) (A : Mat n p) : Blend c (x*A) (y*A) (z*A) := by
  rw [h]; simp [Blend, Matrix.add_mul, Matrix.sub_mul]

variable {u v w : Word}

theorem C {x y z : Mat 10 2} (h : Blend c x y z) :
    Blend c (WOp.C x) (WOp.C y) (WOp.C z) :=
  h.map (WOp.singleL 0)

theorem drum (h : Blend c u v w) (A : Drum) : Blend c (A*u) (A*v) (A*w) := by
  rw [h]; simp [Blend, WOp.mul_add, WOp.mul_sub, WOp.mul_smul]

theorem column (h : Blend c u v w) (r : Rates) :
    Blend c (col r u) (col r v) (col r w) := by
  apply Blend.add
  · rw [h]; simp [Blend]
  · rw [h]; simp [Blend, WOp.add_mul, WOp.sub_mul, WOp.smul_mul]

theorem coeff (h : Blend c u v w) (m) :
    Blend c (u.coeff m) (v.coeff m) (w.coeff m) :=
  h.map (WOp.coeffL m)

end Blend

def zkey (w : WaveSlots θ) : Mat 4 2 := Matrix.of w.1

structure Prefix (c : ℝ) (k : ℕ) (x y z : Slots θ) : Prop where
  frameY : y.frame = x.frame
  frameZ : z.frame = x.frame
  zkey : Blend c (zkey x.wave) (zkey y.wave) (zkey z.wave)
  keys (m : CorrKey θ) (h : m.1.val < k) :
    Blend c (key m x.wave) (key m y.wave) (key m z.wave)

structure Fiber (c : ℝ) (k : ℕ) (a b d : Lens θ n) : Prop where
  y : rest b = rest a
  z : rest d = rest a
  slots : Prefix c k a.q b.q d.q

namespace Prefix

variable {x y z : Slots θ}

theorem mono (h : Prefix c k x y z) {l} (le : l ≤ k) : Prefix c l x y z :=
  { h with keys := fun m lt => h.keys m (lt.trans_le le) }

theorem refl (c k) (x : Slots θ) : Prefix c k x x x :=
  ⟨rfl,rfl,Blend.refl ..,fun _ _ => Blend.refl ..⟩

theorem line (h : Prefix c k x y z) {u v w} (i : Prefix c k u v w) (t : ℝ) :
    Prefix c k (x + t • u) (y + t • v) (z + t • w) :=
  ⟨congrArg₂ (fun a b => a + t • b) h.frameY i.frameY,
   congrArg₂ (fun a b => a + t • b) h.frameZ i.frameZ,
   h.zkey.add (i.zkey.smul t),
   fun m l => (h.keys m l).add ((i.keys m l).smul t)⟩

theorem blend (h : Prefix c (N θ) x y z) : Blend c x y z := by
  have g : Blend c x.frame y.frame z.frame := by rw [h.frameY,h.frameZ]; exact Blend.refl ..
  refine Prod.ext g (Prod.ext h.zkey (funext fun m => ?_))
  exact h.keys m m.1.isLt

private theorem eq_corr {u v : WaveSlots θ} {j : Fin (N θ)}
    (h : ∀ m, key ⟨j,m⟩ u = key ⟨j,m⟩ v) : u.correction j = v.correction j := by
  have g (m) : Matrix.of (u.2 ⟨j,m⟩) = Matrix.of (v.2 ⟨j,m⟩) := h m
  simp only [WaveSlots.correction, WaveSlots.block, g]

theorem corr (h : Prefix c k x y z) (j : Fin (N θ)) (l : j.val < k) :
    Blend c (x.wave.correction j) (y.wave.correction j) (z.wave.correction j) := by
  have u : Blend c x.wave y.wave (x.wave + c • (y.wave-x.wave)) := rfl
  rw [eq_corr (v := x.wave + c • (y.wave-x.wave)) (fun m => h.keys ⟨j,m⟩ l)]
  exact u.map (WaveSlots.correctionL j)

end Prefix

namespace Fiber

section
variable {a b d : Lens θ n} (h : Fiber c k a b d)

theorem refl (c k) (a : Lens θ n) : Fiber c k a a a :=
  ⟨rfl,rfl,Prefix.refl ..⟩

private theorem fine_of {a b : Lens θ n} (e : rest b = rest a) (ha : a.Fine) : b.Fine := by
  have hb : (rest b).Fine := e.symm ▸ fineRest ha
  exact ⟨hb.bright,hb.ok,hb.good⟩

include h

theorem mono {l} (le : l ≤ k) : Fiber c l a b d :=
  ⟨h.y,h.z,h.slots.mono le⟩

theorem low {m} (l : m ≤ n) : Fiber c k (a.low l) (b.low l) (d.low l) :=
  ⟨congrArg (fun x => x.low l) h.y, congrArg (fun x => x.low l) h.z, h.slots⟩

theorem fineY (ha : a.Fine) : b.Fine := fine_of h.y ha

theorem fineZ (ha : a.Fine) : d.Fine := fine_of h.z ha

theorem rY : b.r = a.r := by
  have e := congrArg Prod.fst h.y
  exact e

theorem rZ : d.r = a.r := by
  have e := congrArg Prod.fst h.z
  exact e

theorem line {e f g : Lens θ n} (i : Fiber c k e f g) (t : ℝ) :
    Fiber c k (a + t • e) (b + t • f) (d + t • g) := by
  let fn := fun v w : Lens θ n => rest (v + t • w)
  have u := congrArg₂ fn h.y i.y
  have v := congrArg₂ fn h.z i.z
  exact ⟨u,v,h.slots.line i.slots t⟩

theorem J : Blend c a.view.J b.view.J d.view.J := by
  let B := fun x : Lens θ n => (rest x).view.bare
  let G := fun x : Lens θ n => (rest x).view.gauge
  change Blend c (B a + G a * a.view.Z) (B b + G b * b.view.Z) (B d + G d * d.view.Z)
  dsimp only [B,G]
  rw [h.y,h.z]
  exact (Blend.refl ..).add (h.slots.zkey.mulL _)

theorem row : Blend c (a.view.row k) (b.view.row k) (d.view.row k) := by
  cases k with
  | zero => exact h.J.C
  | succ k =>
    simp only [View.row]
    split
    · exact h.slots.corr _ (Nat.lt_succ_self k)
    · exact Blend.refl ..

end

theorem step {a b d : Lens θ (n+1)} (h : Fiber c k a b d)
    {x y z : Slots θ} (i : Prefix c k x y z) :
    Fiber c k (a.step x) (b.step y) (d.step z) := by
  let f (a : Lens θ (n+1)) r := rest (a.step (r,0))
  have u := congrArg₂ f h.y i.frameY
  have v := congrArg₂ f h.z i.frameZ
  exact ⟨u,v,i⟩

variable {a b d : LensK θ k}

theorem rateY (h : Fiber c n a b d) : rate b = rate a := by unfold rate; rw [h.y]

theorem rateZ (h : Fiber c n a b d) : rate d = rate a := by unfold rate; rw [h.z]

theorem symY (h : Fiber c n a b d) : symbol b = symbol a := by
  have e := congrArg symbol h.y
  exact e

theorem symZ (h : Fiber c n a b d) : symbol d = symbol a := by
  have e := congrArg symbol h.z
  exact e

theorem mixGauge {a b d : LensK θ 0} (h : Fiber c 0 a b d) :
    Blend c (gauge a) (gauge b) (gauge d) := by
  let f (x : LensK θ 0) := db x + x.view.back * rate x
  have y : f b = f a := by have e := congrArg f h.y; exact e
  have z : f d = f a := by have e := congrArg f h.z; exact e
  unfold gauge
  dsimp only [f] at y z
  rw [y,z,h.rY,h.rZ]
  exact (h.J.mulL _).sub (h.slots.zkey.mulR _)

theorem mixDash (h : Fiber c k a b d) {x y z} (i : Prefix c k x y z) :
    Blend c (dash k a x) (dash k b y) (dash k d z) := by
  cases k with
  | zero =>
    simp only [dash,h.rateY,h.rateZ]
    exact (h.J.mulL _).C
  | succ k =>
    simp only [dash,h.rY,h.rZ]
    split
    · exact (i.corr _ (Nat.lt_succ_self k)).add (h.row.column _)
    · exact Blend.refl ..

end Fiber

def dot (k : ℕ) (a : LensK θ k) : Word := dash k a (velocity k a)

def bill (k : ℕ) : LensK θ (k+1) → Word := debt (velocity k)

/-- Velocity respects through-k vertical affine relations on fine lenses. -/
def Triangular (θ : Turf) (k : ℕ) :=
  ∀ {c : ℝ} {a b d : LensK θ k}, Fiber c k a b d → a.Fine →
    Prefix c k (velocity k a) (velocity k b) (velocity k d)

theorem get_frame (k) (a : LensK θ k) : (velocity k a).frame = frameVel a := by
  induction k with
  | zero => rw [velocity]
  | succ k ih =>
    rw [velocity]
    exact ih (prev a)

theorem advance_key (v : LensK θ k → Slots θ) (a) (m) :
    key m (advance v a).wave =
    if m.1.val = k then
      diag (rate a) a.r m.2 (key m a.q.wave) - (debt v a).coeff m.2
    else key m (v (prev a)).wave := by
  rfl

theorem fineLine {a : Lens θ n} (ha : a.Fine) (x) :
    ∀ᶠ t : ℝ in 𝓝 0, Lens.Fine (a + t • x) := by
  have h := Lens.cd_view (k := ∞) (θ := θ) (n := n)
  have d := h.continuous.continuousAt.comp (hd_line a x).continuousAt
  refine d.eventually (p := View.Fine) ?_
  simpa using ha.eventually

section
variable [AlignAPI] [TransportAPI] (hθ : θ.Valid)
include hθ

theorem cd_dot {a : LensK θ k} (ha : a.Fine) : ContDiffAt ℝ ∞ (dot k) a :=
  cd_dash hθ ha (cd_vel hθ ha)

/-- Differentiation along corresponding directions preserves the blends. -/
theorem mixFd (ih : Triangular θ k) {a b d x y z : LensK θ k}
    (h : Fiber c k a b d) (ha : a.Fine) (j : Fiber c k x y z) :
    Blend c (fderiv ℝ (dot k) a x) (fderiv ℝ (dot k) b y) (fderiv ℝ (dot k) d z) := by
  have l {a : LensK θ k} (ha : a.Fine) :=
    d_line ((cd_dot hθ ha).differentiableAt (by simp))
  refine Blend.deriv ?_ (l ha x) (l (h.fineY ha) y) (l (h.fineZ ha) z)
  filter_upwards [fineLine ha x] with t ht
  exact (h.line j t).mixDash (ih (h.line j t) ht)

theorem mixBill (ih : Triangular θ k) {a b d : LensK θ (k+1)}
    (h : Fiber c k a b d) (ha : a.Fine) :
    Blend c (bill k a) (bill k b) (bill k d) := by
  have p : Fiber c k (prev a) (prev b) (prev d) := h.low _
  have q := ih p (fine_prev ha)
  have r := p.mixDash q
  unfold bill debt
  dsimp only
  rw [p.symY,p.symZ]
  refine ((p.row.drum _).add (r.drum _)).add (Blend.drum ?_ _)
  unfold second
  rw [h.rY,h.rZ]
  have j := Fiber.step (n := D θ k) h q
  exact (mixFd hθ ih p (fine_prev ha) j).add (r.column _)

theorem triangular (k) : Triangular θ k := by
  induction k with
  | zero =>
    intro c a b d h _
    rw [velocity]
    have y := congrArg frameVel h.y
    have z := congrArg frameVel h.z
    exact ⟨y,z,h.mixGauge,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    intro c a b d h ha
    have l := h.mono (Nat.le_succ _)
    have p : Fiber c k (prev a) (prev b) (prev d) := l.low _
    have q := ih p (fine_prev ha)
    rw [velocity]
    refine ⟨q.frameY,q.frameZ,q.zkey,fun m lt => ?_⟩
    rw [advance_key,advance_key,advance_key]
    split
    · refine Blend.sub ?_ ((mixBill hθ ih l ha).coeff _)
      rw [h.rateY,h.rateZ,h.rY,h.rZ]
      have u := h.slots.keys m lt
      exact (u.mulL _).sub ((u.smul _).add (u.mulR _))
    · exact q.keys m (by omega)

theorem mixFull {a b d : Readout θ} (h : Fiber c (N θ) a b d) (ha : a.Fine) :
    Blend c (full a) (full b) (full d) := by
  have l := depth_le hθ le_rfl
  simp only [full,dite_eq_left l]
  exact (triangular hθ _ (h.low l) (fine_low ha l)).blend

end

/-! ### Factory assembly -/

theorem full_frame (hθ : θ.Valid) (a : Readout θ) (hd : θ.a ≤ depth θ) :
    (full a).frame = (a.low hd).vel := by
  rw [full,dite_eq_left (depth_le hθ le_rfl), get_frame]
  rfl

@[instance_reducible] def factory : Factory := ⟨full⟩

attribute [local instance] factory in
theorem factoryAPI [AlignAPI] [TransportAPI] : @FactoryAPI factory where
  smooth hθ _ ha := cd_full hθ ha
  frame hθ _ _ := full_frame hθ _

class Built [Engine] : Prop where
  cook {θ : Turf} (a : Readout θ) : cook a = full a

theorem built [inst : Engine] [@Made factory inst] : Built where
  cook := @Made.cook factory inst _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.SlotDesk.Lathe.factory
  Stabilization.Branching.Cusp.SlotDesk.Lathe.factoryAPI Stabilization.Branching.Cusp.SlotDesk.Lathe.built

/-! ### Running the lathe -/

variable {i : Input θ} {T : Set ℝ} {t : ℝ}

/-- Level-k lens of a path. -/
def read (i : Input θ) (k) (t : ℝ) : LensK θ k := i.lens _ t

def vel (i : Input θ) (k) (t : ℝ) := velocity k (read i k t)

theorem prev_read : prev (read i (k+1) t) = read i k t := rfl

theorem view_read : (read i k t).view = i.view t := i.view_lens

section
variable [Engine] [Built] [LocatorAPI] (hθ : θ.Valid)
include hθ

theorem field_eq (i : Input θ) t : i.field t = vel i (N θ) t := by
  rw [LocatorAPI.field, Built.cook, full, dite_eq_left (depth_le hθ le_rfl)]
  rfl

/-- The actual slot velocity agrees through each level with the velocity used there. -/
theorem field_prefix (hk : k ≤ N θ) :
    Prefix 0 k (vel i k t) (vel i k t) (i.field t) := by
  rw [field_eq hθ]
  generalize h : N θ = m at hk ⊢
  clear h
  induction m, hk using Nat.le_induction with
  | base => exact Prefix.refl ..
  | succ m hk ih =>
    conv => arg 5; rw [vel,velocity]
    refine ⟨ih.frameY,ih.frameZ,ih.zkey,fun p lt => ?_⟩
    rw [advance_key,ite_eq_right (lt.trans_le hk).ne]
    exact ih.keys p lt

theorem field_zkey :
    zkey (i.field t).wave = gauge (read i 0 t) := by
  rw [← (field_prefix hθ (Nat.zero_le _)).zkey.eq, vel,velocity]
  rfl

theorem field_key (p : CorrKey θ) :
    key p (i.field t).wave =
      diag (rate (read i (p.1.val+1) t)) i.r p.2 (key p (i.wave t)) -
      (bill _ (read i (p.1.val+1) t)).coeff p.2 := by
  rw [← ((field_prefix hθ (Nat.succ_le_of_lt p.1.isLt)).keys p (Nat.lt_succ_self _)).eq,
    vel,velocity,advance_key,ite_eq_left rfl]
  rfl

end

section

variable [AlignAPI] (hθ : θ.Valid)
include hθ

theorem rate_read (hT : Span T) (hi : i.Lamp T) (ht : t ∈ T) :
    rate (read i k t) = i.R t :=
  (AlignAPI.sliceRead hθ hT (lamp_setWave hi 0) ht).R

theorem symbol_read (hT : Span T) (hi : i.Lamp T) (ht : t ∈ T) (hk : k ≤ N θ) :
    symbol (read i k t) = i.M t := by
  have hn := (depth_le hθ hk).trans (depth_lt_buffer hθ).le
  have j : EqJet (N θ) (slice (read i k t)) (fun x => i.alc (tx t x)) 0 :=
    (AlignAPI.sliceRead hθ hT (lamp_setWave hi 0) ht).alc head_le hn (by unfold D; omega)
  rw [symbol,j.jar_eq,view_read,rate_read hθ hT hi ht,
      Input.M,overtone, write_eq_code _ _ j.right, (AlignAPI.aligned hθ hi ht).mixed]
  rfl

variable [TransportAPI]

theorem db_read (hi : i.Lamp T) (ht : t ∈ T) :
    db (read i 0 t) = deriv i.back t := by
  let j := i.setWave 0
  have hj : j.Lamp T := lamp_setWave hi _
  have f := hj.framed t ht
  rw [← (AlignAPI.vel hθ hj.toBase ht).1] at f
  have hq : HasDerivAt j.q (frameVel (read i 0 t), 0) t := f.prodMk (hasDerivAt_const _ _)
  have dl := Input.hdr_lens (n := θ.a)
    ((at_of hj.toBase ht).c (Nat.le_of_succ_le (buffer_room hθ))) hq
  have dv := Lens.viewL.hasFDerivAt.comp_hasDerivAt _ dl
  have ds := (TransportAPI.smooth hθ (hj.toFine.lens (n := θ.a) ht)).cd_back.slotHD dv rfl
  change HasDerivAt (fun u => (j.lens θ.a u).view.back) _ _ at ds
  conv at ds => arg 1; ext u; rw [Input.view_lens]
  exact ds.deriv.symm

end

section
variable [AlignAPI] [TransportAPI] [Engine] [Built] [LocatorAPI] (hθ : θ.Valid)
include hθ

/-- Row zero. The field assigns the gauge equation rather than
integrating J freely. Use geometric compatibility to obtain full
lift transport. -/
theorem lift (hT : Span T) (hi : i.Lamp T) (hl : i.Law T) : i.LiftLaw T := by
  apply (TransportAPI.lift hθ hT hi).mp
  intro t ht
  have h : HasDerivAt i.Z (zkey (i.field t).wave) t := (hl t ht).slotSnd.slotFst
  rw [field_zkey hθ, gauge,db_read hθ hi ht,rate_read hθ hT hi ht,view_read] at h
  exact h

/-! ### The indicial identity -/

omit [AlignAPI] [TransportAPI] [Built] [LocatorAPI] hθ in
theorem diff_succ (hl : i.Law T) (ht : t ∈ T) (hk : k < N θ) :
    diff i.r (i.row (k+1)) t = (i.field t).wave.correction ⟨k,hk⟩ + col i.r (i.row (k+1) t) := by
  refine congrArg (· + _) (HasDerivAt.deriv ?_)
  unfold Input.row
  simp only [View.row,dite_eq_left hk]
  exact (WaveSlots.correctionL ⟨k,hk⟩).hasFDerivAt.comp_hasDerivAt _ (hl _ ht).slotSnd

theorem dot_read (hT : Span T) (hi : i.Motion T) (ht : t ∈ T) (hk : k ≤ N θ) :
    dot k (read i k t) = diff i.r (i.row k) t := by
  cases k with
  | zero =>
    have lamp := hi.lamp hθ
    have dj := lift hθ hT lamp hi.law t ht
    have dr : HasDerivAt (i.row 0) (WOp.C (i.R t * i.J t - i.J t * i.r.spin)) t :=
      (WOp.singleL (m := SymIx) (n := Fin 2) 0).hasFDerivAt.comp_hasDerivAt _ dj
    rw [dot,dash,rate_read hθ hT lamp ht,view_read,
      diff,dr.deriv,col, show i.row 0 t = WOp.C (i.J t) from rfl,
      WOp.grading_C,zero_add,← WOp.C_mul,map_sub,sub_add_cancel]
    rfl
  | succ k =>
    have klt : k < N θ := hk
    rw [dot,dash,dite_eq_left klt,diff_succ hi.law ht klt,view_read]
    exact congrArg (· + _) ((field_prefix hθ hk).corr ⟨k,klt⟩ (Nat.lt_succ_self k)).eq

omit [AlignAPI] [Built] [LocatorAPI] in
theorem cd_diff (hi : i.Motion T) (ht : t ∈ T) (hk : k < N θ) :
    ContDiffAt ℝ 1 (diff i.r (i.row k)) t := by
  have l : 2 + D θ k ≤ buffer θ := by
    have p := depth_le hθ (show k+1 ≤ N θ from hk)
    have := depth_lt_buffer hθ
    change D θ k + 1 ≤ _ at p
    omega
  have r := cd_row hθ (hi.toFine.lens (n := D θ k) ht)
  have c := cd_col contDiffAt_fst r (fun _ => depth_row ..)
  have g := Input.cd_lens ((at_of hi.toBase ht).c l) (hi.qclass t ht)
  have dr := (r.of_le nat_infty).slotComp g rfl
  have dc := (c.of_le nat_infty).slotComp g rfl
  simp only [Input.view_lens] at dr dc
  exact (dr.derivWithin (by decide)).add (dc.of_le (by decide))

theorem second_read (hT : Span T) (hi : i.Motion T) (ht : t ∈ T) (hk : k < N θ) :
    second (velocity k) (read i (k+1) t) = diff i.r (diff i.r (i.row k)) t := by
  let a := read i k t
  let b := i.lens (D θ k + 1) t
  change fderiv ℝ (dot k) a (b.step (vel i k t)) + col i.r (dot k a) =
    deriv (diff i.r (i.row k)) t + _
  have fa : a.Fine := hi.toFine.lens ht
  refine congrArg₂ (·+·) ?_ (congrArg (col _) (dot_read hθ hT hi ht hk.le))
  have p := (Fiber.refl 0 k b).step (field_prefix (i := i) (t := t) hθ hk.le)
  rw [(mixFd hθ (triangular hθ k) (Fiber.refl _ _ _) fa p).eq]
  have l : D θ k+1 ≤ buffer θ :=
    (depth_le hθ (show k+1 ≤ _ from hk)).trans (depth_lt_buffer hθ).le
  have hd := (cd_dot hθ fa).slotHD (Input.hdr_lens ((at_of hi.toBase ht).c l)
    (hi.law t ht)) rfl
  exact hd_agree hT ht hd ((cd_diff hθ hi ht hk).differentiableAt (by decide)).hasDerivAt
    (fun _ hs => dot_read hθ hT hi hs hk.le)

theorem bill_read (hT : Span T) (hi : i.Motion T) (ht : t ∈ T) (hk : k < N θ) :
    bill k (read i (k+1) t) = Indicial.apply i.r (i.M t) (i.row k) t := by
  unfold bill debt Indicial.apply
  dsimp only
  rw [prev_read,symbol_read hθ hT (hi.lamp hθ) ht hk.le,
    view_read,second_read hθ hT hi ht hk, ← dot_read hθ hT hi ht hk.le]
  rfl

omit [TransportAPI] [Built] in
theorem usedM [SupportAPI] (hi : i.Motion T) (ht : t ∈ T) (j) :
    (i.M t j).On (Used θ 1) := by
  have h := AlignAPI.aligned hθ (hi.lamp hθ) ht
  exact SupportAPI.overtone hθ hi.bright.valid (by have := room hθ; omega) le_rfl
    (h.cd.of_le (by exact_mod_cast (show N θ ≤ 50 * N θ by omega))) h.pattern h.w_neg.ne _

theorem row [SupportAPI] (hT : Span T) (hi : i.Motion T) (ht : t ∈ T) (hk : k < N θ) :
    diff i.r (i.row (k+1)) t =
      WOp.C (i.R t) * i.row (k+1) t - Indicial.apply i.r (i.M t) (i.row k) t := by
  refine WOp.ext fun m => ?_
  by_cases hm : Used θ (k+1) m
  swap
  · have r (k t) : (i.row k t).On (Used θ k) := (i.view t).used_row k
    have g := ((r (k+1) t).C_mul (i.R t)).sub
      (used_apply (usedM hθ hi ht) (r k) i.r t)
    rw [(diff_on (r (k+1)) i.r t).eq_zero hm, g.eq_zero hm]
  let p : CorrKey θ := ⟨⟨k,hk⟩,m,(mem_allowed ..).mpr hm.1⟩
  have c (w : WaveSlots θ) :
      (w.correction ⟨k,hk⟩).coeff m = key p w := w.coeff_correction p.1 p.2 hm
  have g : (i.row (k+1) t).coeff m = key p (i.wave t) := by
    rw [Input.row,View.row,dite_eq_left hk,c]; rfl
  rw [diff_succ hi.law ht hk, col, WOp.coeff_add,WOp.coeff_add,WOp.coeff_grading,
    WOp.coeff_mul_C,WOp.coeff_sub,WOp.coeff_C_mul,g,c,field_key hθ,
    rate_read hθ hT (hi.lamp hθ) ht, ← bill_read hθ hT hi ht hk, diag]
  rw [sub_right_comm, sub_add_cancel]

omit hθ in
theorem rowAPI [SupportAPI] : RowAPI where
  row hθ _ hT _ hi _ ht _ hk := row hθ hT hi ht hk

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.SlotDesk.Lathe.rowAPI

end

/-! ### Variation of lift

Use through-slice variations by genuine (local) motions. Time
two-jets of the frame variation therefore give the correct aligned
coefficient variation, even at a slab endpoint. -/

private theorem deriv_eq {f g : ℝ → E} (h : EqJet 1 f g t) :
    deriv f t = deriv g t :=
  congrArg (fun L => L 1) (h.fderiv_eq le_rfl)

private theorem param {f : ℝ → ℝ → E}
    (h : ContDiffAt ℝ 2 (Function.uncurry f) (0,t)) :
    ∀ᶠ s in 𝓝 t, HasDerivAt (fun x => f x s) (deriv (fun x => f x s) 0) 0 := by
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
    (h.eventually (by decide))] with s hs
  have d := hs.slotComp (contDiffAt_id.prodMk contDiffAt_const) rfl
  exact (d.differentiableAt (by decide)).hasDerivAt

private theorem jetShot {a : ℕ} {f g : ℝ → Slot a} (h : EqJet 2 f g t) :
    Shot.ofPath f t = Shot.ofPath g t := by
  have d : EqJet 1 (deriv f) (deriv g) t := h.fderiv.clm_apply (.const 1)
  exact Prod.ext h.value (Prod.ext d.value (deriv_eq d))

private theorem hdShot {a : ℕ} {f : ℝ → ℝ → Slot a} {g : ℝ → Slot a}
    (h : ContDiffAt ℝ 3 (Function.uncurry f) (0,t))
    (u : ∀ᶠ s in 𝓝 t, HasDerivAt (fun x => f x s) (g s) 0) :
    HasDerivAt (fun x => Shot.ofPath (f x) t) (Shot.ofPath g t) 0 := by
  let F x := deriv (f x)
  have h₂ : ContDiffAt ℝ 2 (Function.uncurry f) (0,t) := h.of_le (by decide)
  have d : ∀ᶠ s in 𝓝 t, HasDerivAt (fun x => F x s) (deriv g s) 0 := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (h₂.eventually (by decide)),u.eventually_nhds] with s hs ds
    exact mixed_deriv hs ds 1
  have k : ContDiffAt ℝ 2 (Function.uncurry F) (0,t) := by
    have j : ContDiffAt ℝ 3 (Function.uncurry (fun p : ℝ × ℝ => f p.1)) ((0,t),t) :=
      h.slotComp (contDiffAt_fst.fst.prodMk contDiffAt_snd) rfl
    exact (j.fderiv contDiffAt_snd (by decide)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  exact u.self_of_nhds.prodMk (d.self_of_nhds.prodMk (mixed_deriv k d 1))

private theorem shrink [Engine] {U : Set ℝ} (hT : Span T) (ht : t ∈ T)
    (hU : U ∈ 𝓝 t) (h : i.Motion (T ∩ U)) :
    ∃ S, Span S ∧ t ∈ S ∧ i.Motion S := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hU
  let S := T ∩ Metric.ball t r
  have st : t ∈ S := ⟨ht,Metric.mem_ball_self hr⟩
  have e : S ⊆ T ∩ U := fun _ hx => ⟨hx.1,hs hx.2⟩
  refine ⟨S, ⟨hT.convex.inter (convex_ball ..), ?_⟩, st, h.toBase.mono e,
    fun _ h' => h.law _ (e h'), h.qclass.mono e⟩
  by_contra! he
  have u : UniqueDiffWithinAt ℝ S t := (hT.uniqueDiffOn _ ht).inter (Metric.ball_mem_nhds _ hr)
  exact one_ne_zero (u.eq_deriv _ (hasDerivAt_id' t).hasDerivWithinAt
    ((hasDerivAt_const t t).hasDerivWithinAt.congr (fun _ hx => he hx st) rfl))

/-- Differentiate a slice time derivative along a smooth family,
knowing the tangent jets. -/
private theorem through {g : ℝ × ℝ × E → F} {f : ℝ → ℝ → E} {u v : ℝ → E}
    (dg : ContDiffAt ℝ 2 g (0,t,u t))
    (df : ContDiffAt ℝ 2 (Function.uncurry f) (0,t))
    (e : EqJet 1 (f 0) u t)
    (d : EqJet 1 (fun s => deriv (fun x => f x s) 0) v t) {D : F}
    (h : HasDerivAt (fun x => deriv (fun s => g (x,s,f x s)) t) D 0) :
    HasDerivAt (fun s => fderiv ℝ g (0,s,u s) (1,0,v s)) D t := by
  rw [← e.value] at dg
  let w s := fderiv ℝ g (0,s,f 0 s) (1,0,deriv (fun x => f x s) 0)
  have j : EqJet 1 w (fun s => fderiv ℝ g (0,s,u s) (1,0,v s)) t :=
    (((EqJet.const 0).prodMk (EqJet.id.prodMk e)).post
      (dg.fderiv_right (by decide))).clm_apply ((EqJet.const 1).prodMk ((EqJet.const 0).prodMk d))
  have p := (continuousAt_const (y := (0:ℝ))).prodMk
    (continuousAt_id.prodMk e.left.continuousAt)
  have a : ∀ᶠ s in 𝓝 t, HasDerivAt (fun x => g (x,s,f x s)) (w s) 0 := by
    filter_upwards [param df,p.eventually (dg.eventually (by decide))] with s ds gs
    exact d_comp (gs.differentiableAt (by decide))
      ((hasDerivAt_id' _).prodMk ((hasDerivAt_const ..).prodMk ds)) rfl
  have cd : ContDiffAt ℝ 2 (Function.uncurry (fun x s => g (x,s,f x s))) (0,t) :=
    dg.slotComp (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk df)) rfl
  have dw : D = deriv w t := h.unique (mixed_deriv cd a 1)
  rw [dw,deriv_eq j]
  exact (j.right.differentiableAt (by decide)).hasDerivAt

/-- View at a supplied slot value on a variation. -/
private def point (i v : Input θ) (z : ℝ × ℝ × Slots θ) : View θ :=
  let l := line i v z.1
  (l.r,z.2.2,(l.g (z.2.2.frame.pt z.2.1)).2)

private def face (i v : Input θ) (z) := (point i v z).J

variable {v : Input θ}

private theorem pt_eq : point i v (0,t,i.q t) = i.view t := by
  unfold point
  dsimp only
  rw [line_zero]
  rfl

private theorem cd_pt (hθ : θ.Valid) (h : Pair i v t) :
    ContDiffAt ℝ 2 (point i v) (0,t,i.q t) := by
  have l : 2 ≤ buffer θ := by have := buffer_room hθ; omega
  have c := cd_line (h.toAt.c l) (h.c_v l)
  refine ContDiffAt.prodMk (contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)) ?_
  exact contDiffAt_snd.snd.prodMk (c.slotComp (contDiffAt_fst.prodMk
    (Slot.cd_pt contDiffAt_snd.snd.fst contDiffAt_snd.fst)) rfl).snd

private theorem nearPair (hθ : θ.Valid) (h : Pair i v t) (dc : ContDiffAt ℝ 2 i.q t) :
    ∀ᶠ s in 𝓝 t, Pair i v s := by
  have p : ContinuousAt i.tip t :=
    (Slot.cd_pt dc.fst contDiffAt_id).continuousAt
  have c := dc.continuousAt
  have cv : ContinuousAt i.view t :=
    continuousAt_const.prodMk (c.prodMk ((h.toAt.c (buffer_room hθ)).snd.continuousAt.comp p))
  filter_upwards [cv.eventually h.fine.eventually, p.eventually ((h.toAt.c le_rfl).eventually (by simp)),
    p.eventually (h.cd_v.eventually (by simp))] with s a b d
  exact ⟨⟨a,b⟩,d⟩

private theorem cd_face [TransportAPI] (hθ : θ.Valid) (h : Pair i v t) :
    ContDiffAt ℝ 2 (face i v) (0,t,i.q t) :=
  ((TransportAPI.smooth hθ h.fine).cd_J.of_le (by decide)).slotComp (cd_pt hθ h) pt_eq

private theorem hdJ [TransportAPI] (hθ : θ.Valid) (h : Pair i v t) :
    HasDerivAt (fun x => (line i v x).J t) (i.dJ v t) 0 :=
  (TransportAPI.smooth hθ h.fine).cd_J.slotHD (h.view_var hθ) (by rw [line_zero])

private theorem face_eq (i v : Input θ) (x t : ℝ) (f : ℝ → Slots θ) :
    face i v (x,t,f t) = ((line i v x).setQ f).J t := rfl

private theorem same_face (i v : Input θ) (x t : ℝ) :
    face i v (x,t,i.q t + x • v.q t) = (line i v x).J t :=
  face_eq i v x t (line i v x).q

private theorem fd_face [TransportAPI] (hθ : θ.Valid) (h : Pair i v t) :
    i.dJ v t = fderiv ℝ (face i v) (0,t,i.q t) (1,0,v.q t) := by
  have d := d_comp ((cd_face hθ h).differentiableAt (by decide))
    ((hasDerivAt_id' _).prodMk ((hasDerivAt_const _ t).prodMk (hd_line (i.q t) (v.q t)))) (by simp)
  simp only [same_face] at d
  exact (hdJ hθ h).unique d

private theorem LR_hd {l : ℝ → LC SymIx ℝ} {r : ℝ → Rates} {l0 r0 dl dr}
    (hl : HasDerivAt l dl 0) (hr : HasDerivAt r dr 0) (el : l 0 = l0) (er : r 0 = r0)
    (hw : l0.w < 0) :
    HasDerivAt (fun x => (l x).R (r x))
      (fderiv ℝ (Function.uncurry (fun (s : LC SymIx ℝ) r => s.R r)) (l0,r0) (dl,dr)) 0 := by
  have d : ContDiffAt ℝ ∞ (fun z : LC SymIx ℝ × Rates => z.1.R z.2) (l0,r0) :=
    cd_LR contDiffAt_fst contDiffAt_snd hw
  exact d.slotHD (hl.prodMk hr) (Prod.ext el er)

/-- Variation family from the flow argument. -/
private def family (i v : Input θ) (f : ℝ → ℝ → Slots θ) (x : ℝ) :=
  (line i v x).setQ (f x)

private theorem slate_set (i : Input θ) (f) (t s x) :
    slate (i.setQ f) t s x = slate i t s x := rfl

variable [Engine]

private structure Scene (i v : Input θ) (t : ℝ) (f : ℝ → ℝ → Slots θ) : Prop where
  cd : ContDiffAt ℝ 3 (Function.uncurry f) (0,t)
  jet : EqJet 2 (f 0) i.q t
  djet : EqJet 2 (fun s => deriv (fun x => f x s) 0) v.q t
  plays : ∀ᶠ x : ℝ in 𝓝 0, f x t = i.q t + x • v.q t ∧
    ∃ U, Span U ∧ t ∈ U ∧ (family i v f x).Motion U

private theorem scene [FlowAPI] (hθ : θ.Valid) (hT : Span T)
    (hi : i.Motion T) (hv : i.DMotion v T) (ht : t ∈ T) :
    ∃ f, Scene i v t f := by
  obtain ⟨f,d,e,j,p⟩ := FlowAPI.variations hθ hT hi hv ht
  refine ⟨f,d.of_le (by decide),e,j,?_⟩
  filter_upwards [p] with x hx
  obtain ⟨y,_,u,m⟩ := hx
  exact ⟨y,shrink hT ht u m⟩

variable {f : ℝ → ℝ → Slots θ}

private theorem shot0 (s : Scene i v t f) :
    (family i v f 0).shot t = i.shot t :=
  jetShot s.jet.fst

private theorem dshot (s : Scene i v t f) :
    HasDerivAt (fun x => (family i v f x).shot t) (v.shot t) 0 := by
  have p := param (s.cd.of_le (by decide))
  rw [Input.shot, ← jetShot s.djet.fst]
  exact hdShot (f := fun x s => (f x s).frame) s.cd.fst (p.mono (fun _ d => d.slotFst))

variable [AlignAPI] [LocatorAPI]
  (hθ : θ.Valid) (hT : Span T) (hi : i.Motion T) (hv : i.DMotion v T) (ht : t ∈ T)
include hθ hT hi hv ht

/- Compare the lens read to the true rate of a variation. -/

omit hT hi hv ht in
private theorem scene_rate (s : Scene i v t f) :
    ∀ᶠ x in 𝓝 0, (family i v f x).R t = ((line i v x).lens (θ.a+1) t).R := by
  filter_upwards [s.plays] with x hx
  obtain ⟨ex,_,u,k,m⟩ := hx
  have e : (family i v f x).lens (θ.a+1) t = (line i v x).lens (θ.a+1) t := by
    change (_,f x t,jar _ _ ((f x t).frame.pt t)) = _
    rw [ex]
    rfl
  rw [← e,(AlignAPI.sliceRead hθ u (m.lamp hθ) k).R]

omit [AlignAPI] [LocatorAPI] [Engine] hθ hT hi hv ht in
private theorem master_slate (x : ℝ) (s : Shot θ.a) :
    master i v t (x,s,0) = (slate (line i v x) t s 0).1 := rfl

omit hT in
private theorem lines (s : Scene i v t f) :
    HasDerivAt (fun x => (line i v x).R t) (i.dR v t) 0 ∧
    HasDerivAt (fun x => ((line i v x).lens (θ.a+1) t).R) (i.dR v t) 0 := by
  have h := pair_of hi.toBase hv.reg ht
  have m := hi.lamp hθ
  have hw := (AlignAPI.aligned hθ m ht).w_neg
  have d := (h.cd_master (n := 1)
    (by have := buffer_room hθ; have := room hθ; omega)).differentiableAt (by decide)
  have c : ContDiffAt ℝ 2 i.frame t := m.fclass t ht
  have dr : HasDerivAt (fun x => (line i v x).r) v.r 0 := hd_line ..
  have dz := LR_hd (h.alc_hd hθ c (hv.qclass _ ht).fst d) dr
    (by rw [line_zero]) (r0 := i.r) (by rw [line_zero]) hw
  change HasDerivAt (fun x => (line i v x).R t) _ _ at dz
  rw [show i.dR v t = _ from dz.deriv]
  refine ⟨dz, ?_⟩
  have z : master i v t (0,(family i v f 0).shot t,0) = i.alc (tx t 0) := by
    rw [shot0 s]
    rw [master_slate,line_zero]
    exact congrArg Prod.fst (slate_eq h.toAt.ok c 0)
  have u := master_hd (s := fun x => (family i v f x).shot t) (shot0 s) (dshot s) d
  apply (LR_hd u dr z (by rw [line_zero]) hw).congr_of_eventuallyEq
  filter_upwards [s.plays,scene_rate hθ s] with x hx e
  obtain ⟨_,_,_,k,o⟩ := hx
  have sl : master i v t (x,(family i v f x).shot t,0) = (family i v f x).alc (tx t 0) := by
    have b := congrArg Prod.fst (slate_eq (at_of o.toBase k).ok (o.qclass _ k).fst 0)
    rw [master_slate,← slate_set _ (f x)]
    exact b
  rw [sl,← e, Input.R]
  rw [show (family i v f x).r = (line i v x).r from rfl]

variable [FlowAPI]

theorem dRate :
    HasDerivAt (fun c : ℝ => (i + c • v).R t) (i.dR v t) 0 ∧
    i.dR v t = fderiv ℝ Lens.R (i.lens (θ.a+1) t) (i.dlens v (θ.a+1) t) := by
  obtain ⟨_,s⟩ := scene hθ hT hi hv ht
  obtain ⟨a,b⟩ := lines hθ hi hv ht s
  have p := pair_of hi.toBase hv.reg ht
  exact ⟨a,b.unique ((AlignAPI.cd_R hθ p.toAt.lens).1.slotHD
    (p.lens_var (buffer_room hθ)) (by rw [line_zero]))⟩

variable [Built] [TransportAPI]

theorem dlift :
    HasDerivAt (i.dJ v)
      (i.R t * i.dJ v t + i.dR v t * i.J t - i.dJ v t * i.r.spin - i.J t * v.r.spin) t := by
  obtain ⟨f,s⟩ := scene hθ hT hi hv ht
  have p := pair_of hi.toBase hv.reg ht
  refine (through (cd_face hθ p) (s.cd.of_le (by decide))
    (s.jet.of_le (by decide)) (s.djet.of_le (by decide)) ?_).congr_of_eventuallyEq
    ((nearPair hθ p (hi.qclass t ht)).mono (fun _ b => fd_face hθ b))
  have dw : HasDerivAt (fun x => (line i v x).r.ω) v.r.ω 0 := hd_line ..
  have ds : HasDerivAt (fun x => (line i v x).r.spin) v.r.spin 0 :=
    (dw.const_mul 2).smul_const _
  have j := hdJ hθ p
  have m := (((lines hθ hi hv ht s).2).matrix_mul j).sub (j.matrix_mul ds)
  rw [line_zero,(AlignAPI.sliceRead hθ hT (hi.lamp hθ) ht).R,
    add_comm (i.dR v t * i.J t), ← sub_sub] at m
  apply m.congr_of_eventuallyEq
  filter_upwards [s.plays,scene_rate hθ s] with x hx e
  obtain ⟨ex,_,u,k,o⟩ := hx
  have a (t) : face i v (x,t,f x t) = (family i v f x).J t := face_eq ..
  have l := lift hθ u (o.lamp hθ) o.law t k
  simp_rw [a]
  rw [l.deriv,e,← a t,ex,same_face]
  rfl

omit hθ hT hi hv ht in
theorem liftAPI : LiftAPI where
  lift hθ _ hT _ hi := lift hθ hT (hi.lamp hθ) hi.law
  dR hθ _ hT _ _ hi hv _ ht := dRate hθ hT hi hv ht
  dlift hθ _ hT _ _ hi hv _ ht := dlift hθ hT hi hv ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.SlotDesk.Lathe.liftAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk.Lathe
