module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorGSlabBillTrack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The passage Hamiltonian

Use the ADM variables in uncompactified physical coordinates (hole units).
We work first at the level of single-jet operations, also for use in estimates
near the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Calculator TensorRing.Gen
open Filter Topology
open Cal (SmoothNear)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section Calculus

variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem step_congr {f g : E → F} {x v : E} (h : f =ᶠ[𝓝 x] g) :
    step f x v = step g x v := by
  rw [step, step, h.fderiv_eq]

theorem Track.congr {f g : E → F} {x v y d} (hf : Track f x v y d) (h : f =ᶠ[𝓝 x] g) :
    Track g x v y d :=
  ⟨hf.smooth.congr h, h.self_of_nhds.symm.trans hf.val, (step_congr h).symm.trans hf.slope⟩

/-- Affine test variation. -/
def path (x v : E) (t : ℝ) : E := x + t • v

@[simp] theorem path_zero (x v : E) : path x v 0 = x := by simp [path]

theorem track_path (x v : E) : Track (path x v) 0 1 x v := by
  unfold path
  bill_track <;> simp

@[bill_rule]
theorem smooth_path (x v : E) (t : ℝ) : SmoothNear (path x v) t := by
  unfold path
  bill_track

-- Prefer tracked output at time zero.

attribute [bill_rule] track_path

theorem along_path {x : E} {P : E → Prop} (h : ∀ᶠ y in 𝓝 x, P y) (v : E) :
    ∀ᶠ t in 𝓝 (0 : ℝ), P (path x v t) :=
  (smooth_path x v 0).continuousAt.eventually (by simpa)

theorem hess_symm {f : E → F} {x} (h : SmoothNear f x) (v w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  h.contDiffAt.isSymmSndFDerivAt (by simp) v w

variable {I : Type} [Fintype I]

@[bill_rule]
theorem track_mul_matrix {a b : E → Matrix I I ℝ} {x v A B m n}
    (ha : Track a x v A m) (hb : Track b x v B n) :
    Track (fun t => a t * b t) x v (A * B) (m * B + A * n) := by
  change Track (fun t => Matrix.of fun i j => ∑ k, a t i k * b t k j) _ _ _ _
  bill_track
  · rfl
  ext
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

@[bill_rule]
theorem track_pair {a b : E → Matrix I I ℝ} {x v A B m n}
    (ha : Track a x v A m) (hb : Track b x v B n) :
    Track (fun t => EE.pair (a t) (b t)) x v (EE.pair A B)
      (EE.pair m B + EE.pair A n) := by
  unfold EE.pair
  bill_track
  simp only [Finset.sum_add_distrib]

variable [DecidableEq I]

theorem det_ne_near {a : Matrix I I ℝ} (ne : a.det ≠ 0) :
    ∀ᶠ b in 𝓝 a, b.det ≠ 0 :=
  (differentiable_det a).continuousAt.eventually_ne ne

theorem mul_inv {a : Matrix I I ℝ} (ne : a.det ≠ 0) (i j : I) :
    ∑ k, a i k * a⁻¹ k j = if i = j then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ne),
    Matrix.one_apply]

@[bill_rule]
theorem track_inv {a : Matrix I I ℝ} (ne : a.det ≠ 0) (b) :
    Track (fun m => m⁻¹) a b a⁻¹ (-(a⁻¹ * b * a⁻¹)) :=
  ⟨(det_ne_near ne).mono fun _ h => contDiffAt_matrix_inv h,
   rfl, fderiv_matrix_inv ne b⟩

/-- Volume factor for a spatial or spacetime metric. -/
def vol (a : Matrix I I ℝ) : ℝ := Real.sqrt |a.det|

theorem vol_pos {a : Matrix I I ℝ} (ne : a.det ≠ 0) : 0 < vol a :=
  Real.sqrt_pos.mpr (abs_pos.mpr ne)

private theorem track_root (x v : ℝ) (ne : x ≠ 0) :
    Track (fun y => Real.sqrt |y|) x (x*v) (Real.sqrt |x|) (Real.sqrt |x| * v/2) := by
  have p := abs_pos.mpr ne
  have h := Real.sq_sqrt p.le
  have a : Track (fun y => |y|) x (x*v) |x| (|x| *v) := by
    rcases ne.lt_or_gt with l|l
    · rw [abs_of_neg l, neg_mul]
      exact Track.id.neg.congr ((eventually_lt_nhds l).mono fun _ t => (abs_of_neg t).symm)
    · rw [abs_of_pos l]
      exact Track.id.congr ((eventually_gt_nhds l).mono fun _ t => (abs_of_pos t).symm)
  refine (a.sqrt p.ne').change rfl ?_
  tensor_ring [show |x| * (2*Real.sqrt |x|)⁻¹ = Real.sqrt |x|/2 by
    have n := Real.sqrt_pos.mpr p
    field_simp
    exact h.symm]

@[bill_rule]
theorem track_vol {a : Matrix I I ℝ} (ne : a.det ≠ 0) (b) :
    Track vol a b (vol a) (vol a * (a⁻¹ * b).trace / 2) :=
  (show Track Matrix.det _ _ _ _ from
    ⟨.of_contDiff contDiff_det,rfl,fderiv_det_apply_of_ne_zero ne b⟩).thenApply
    (track_root _ _ ne)

omit [DecidableEq I] in
theorem step_symm {f : E → Matrix I I ℝ} {x} (s : SmoothNear f x)
    (h : ∀ᶠ y in 𝓝 x, (f y).IsSymm) (v : E) : (step f x v).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simpa only [step,s.fderiv_matrix] using
    step_congr (v := v) (f := fun y => f y j i) (g := fun y => f y i j)
      (h.mono fun _ e => e.apply _ _)

@[bill_rule]
theorem track_tx {n : ℕ} {f : E → ℝ} {g : E → Fin n → ℝ} {x v a b y d}
    (hf : Track f x v a b) (hg : Track g x v y d) :
    Track (fun t => tx (f t) (g t)) x v (tx a y) (tx b d) :=
  (hf.pair hg).clm (txCLE n).toContinuousLinearMap

end Calculus

abbrev I4 := Fin 4

/-- Split a spacetime sum. -/
theorem sum4 (f : I4 → ℝ) : ∑ i, f i = f 0 + ∑ j : I3, f j.succ :=
  Fin.sum_univ_succ _

def blocks (a : ℝ) (b c : X3) (d : M3) : M4 :=
  Matrix.of (Fin.cons (tx a b) fun i => tx (c i) (d i))

@[simp] theorem blocks_tt (a b c d) : blocks a b c d 0 0 = a := rfl
@[simp] theorem blocks_tx (a b c d) (i : I3) : blocks a b c d 0 i.succ = b i := by simp [blocks]
@[simp] theorem blocks_xt (a b c d) (i : I3) : blocks a b c d i.succ 0 = c i := by simp [blocks]
@[simp] theorem blocks_xx (a b c d) (i j : I3) :
    blocks a b c d i.succ j.succ = d i j := by simp [blocks]

@[bill_rule]
theorem track_blocks {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g h : E → X3} {k : E → M3} {x v a b c d e i j m}
    (hf : Track f x v a e) (hg : Track g x v b i) (hh : Track h x v c j)
    (hk : Track k x v d m) :
    Track (fun t => blocks (f t) (g t) (h t) (k t)) x v (blocks a b c d) (blocks e i j m) := by
  unfold blocks
  apply Track.mat
  apply Track.pi
  intro r
  cases r using Fin.cases <;>
    simp only [Fin.cons_zero, Fin.cons_succ] <;> bill_track

/-! ## Lapse–shift chart -/

abbrev State := M3 × Smear

/-- ADM metric; for symmetric spatial block. -/
def metric (b : State) : M4 :=
  let Y := fun i => ∑ j, b.1 i j * b.2.2 j
  blocks (-(b.2.1)^2 + ∑ i, Y i * b.2.2 i) Y Y b.1

@[bill_rule]
theorem smooth_metric (b : State) : SmoothNear metric b := by
  unfold metric
  bill_track

theorem metric_symm {b : State} (h : b.1.IsSymm) : (metric b).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [metric]
  exact h.apply _ _

/-- Normalize common component formulas before tensor_ring. -/
scoped syntax "bill_entries" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
open Lean Elab Tactic in
elab_rules : tactic
| `(tactic| bill_entries $[[$more,*]]?) => withMainContext do
  let args := more.getD ⟨#[]⟩
  let stx ← `(tactic| simp -dsimp -failIfUnchanged only [
    blocks_tt, blocks_tx, blocks_xt, blocks_xx, tx_zero, tx_succ,
    Matrix.trace, Matrix.diag_apply, Matrix.transpose_apply,
    Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero,
    smul_eq_mul, add_zero, zero_add, neg_zero, sub_zero, zero_mul, mul_zero,
    $args,*])
  -- No special contextual congruence rules, in particular for sums.
  let {ctx, simprocs, ..} ← mkSimpContext stx (eraseLocal := false)
  let ctx ← Meta.Simp.mkContext ctx.config ctx.simpTheorems {} ctx.userConfig
  discard <| simpLocation ctx simprocs none (.targets #[] true)

def coframe (b : State) : M4 :=
  blocks b.2.1 0 b.2.2 1

theorem coframe_metric {b : State} (h : b.1.IsSymm) :
    metric b = (coframe b).transpose * blocks (-1) 0 0 b.1 * coframe b := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    bill_entries [sum4, metric, coframe] <;> tensor_ring! [h.apply]

private theorem blocks_det (a : ℝ) (c : X3) (d : M3) :
    (blocks a 0 c d).det = a * d.det := by
  rw [Matrix.det_succ_row_zero, sum4]
  have e : (blocks a 0 c d).submatrix Fin.succ Fin.succ = d := by ext; simp
  simp [e]

theorem metric_det {b : State} (h : b.1.IsSymm) :
    (metric b).det = -(b.2.1)^2 * b.1.det := by
  rw [coframe_metric h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    coframe, blocks_det, blocks_det, Matrix.det_one]
  tensor_ring

structure Proper (b : State) : Prop where
  ne : b.1.det ≠ 0
  pos : 0 < b.2.1

structure Good (b : State) : Prop extends Proper b where
  sym : b.1.IsSymm

theorem Proper.near {b : State} (h : Proper b) : ∀ᶠ c in 𝓝 b, Proper c :=
  ((continuousAt_fst.eventually (det_ne_near h.ne)).and
    (continuousAt_snd.fst.eventually (eventually_gt_nhds h.pos))).mono fun _ e =>
    ⟨e.1,e.2⟩

theorem Good.metric_ne {b : State} (h : Good b) : (metric b).det ≠ 0 := by
  rw [metric_det h.sym]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h.pos.ne')) h.ne

theorem Good.vol_metric {b : State} (h : Good b) :
    vol (metric b) = b.2.1 * vol b.1 := by
  rw [vol, metric_det h.sym, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.pos.le]
  rfl

theorem sym_path {b v : State} (h : b.1.IsSymm) (k : v.1.IsSymm) (t) :
    (path b v t).1.IsSymm := h.add (k.smul _)

theorem Good.along {b v : State} (h : Good b) (k : v.1.IsSymm) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Good (path b v t) :=
  (along_path h.near v).mono fun _ e => ⟨e,sym_path h.sym k _⟩

def space (g : M4) : M3 := Matrix.of fun i j => g i.succ j.succ

def shift (g : M4) : X3 :=
  fun i => ∑ j, (space g)⁻¹ i j * g (Fin.succ j) 0

def lapseSq (g : M4) : ℝ :=
  -g 0 0 + ∑ i : I3, g i.succ 0 * shift g i

def readADM (g : M4) : State :=
  (space g, Real.sqrt (lapseSq g), shift g)

structure Chart (g : M4) : Prop where
  ne : (space g).det ≠ 0
  pos : 0 < lapseSq g

@[bill_rule]
theorem smooth_space (g : M4) : SmoothNear space g := by
  unfold space
  bill_track

@[bill_rule]
theorem smooth_shift {g : M4} (h : (space g).det ≠ 0) : SmoothNear shift g := by
  unfold shift
  bill_track
  exact h

@[bill_rule]
theorem smooth_lapseSq {g : M4} (h : (space g).det ≠ 0) : SmoothNear lapseSq g := by
  unfold lapseSq
  bill_track
  exact h

@[bill_rule]
theorem smooth_readADM {g : M4} (h : Chart g) : SmoothNear readADM g := by
  unfold readADM
  bill_track <;> first | exact h.ne | exact h.pos.ne'

theorem Chart.near {g} (h : Chart g) : ∀ᶠ k in 𝓝 g, Chart k :=
  (((smooth_space g).continuousAt.eventually (det_ne_near h.ne)).and
    ((smooth_lapseSq h.ne).continuousAt.eventually (eventually_gt_nhds h.pos))).mono fun _ e =>
    ⟨e.1,e.2⟩

theorem Chart.proper {g} (h : Chart g) : Proper (readADM g) :=
  ⟨h.ne, Real.sqrt_pos.mpr h.pos⟩

theorem Chart.good {g} (h : Chart g) (k : g.IsSymm) : Good (readADM g) :=
  ⟨h.proper, Matrix.IsSymm.ext fun _ _ => k.apply _ _⟩

theorem Chart.recover {g} (h : Chart g) (k : g.IsSymm) : metric (readADM g) = g := by
  have id (i : I3) : ∑ j, space g i j * shift g j = g i.succ 0 := by
    unfold shift
    tensor_ring! [mul_inv h.ne]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    bill_entries [metric, readADM, Real.sq_sqrt h.pos.le, id]
  · unfold lapseSq
    ring
  · exact k.apply _ _
  · rfl

@[simp] theorem space_metric (b) : space (metric b) = b.1 := by
  ext; simp [space,metric]

theorem inv_mul {I : Type} [Fintype I] [DecidableEq I] {a : Matrix I I ℝ}
    (ne : a.det ≠ 0) (i j : I) :
    ∑ k, a⁻¹ i k * a k j = if i = j then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ne),
    Matrix.one_apply]

theorem Proper.shift {b} (h : Proper b) : shift (metric b) = b.2.2 := by
  funext i
  rw [Bill.shift]
  simp only [space_metric]
  bill_entries [metric]
  tensor_ring! [inv_mul h.ne]

theorem Proper.lapseSq {b} (h : Proper b) : lapseSq (metric b) = (b.2.1)^2 := by
  rw [Bill.lapseSq, h.shift]
  bill_entries [metric]
  tensor_ring!

theorem Proper.chart {b} (h : Proper b) : Chart (metric b) :=
  ⟨by rw [space_metric]; exact h.ne, by rw [h.lapseSq]; exact pow_pos h.pos _⟩

theorem Proper.recover {b} (h : Proper b) : readADM (metric b) = b := by
  rw [readADM, h.shift, h.lapseSq, Real.sqrt_sq h.pos.le, space_metric]

theorem Proper.recover_d {b} (h : Proper b) (v : State) :
    fderiv ℝ readADM (metric b) (fderiv ℝ metric b v) = v := by
  have e (p : Proper b) :
      Track (fun y => readADM (metric y)) b v (readADM (metric b))
        (fderiv ℝ readADM (metric b) (fderiv ℝ metric b v)) := by
    bill_track
    exact p.chart
  exact (e h).slope.symm.trans
    ((step_congr (g := fun y => y) (h.near.mono fun _ hy => hy.recover)).trans Track.id.slope)

theorem Chart.recover_d {g} (h : Chart g) (hg : g.IsSymm) {k : M4} (hk : k.IsSymm) :
    fderiv ℝ metric (readADM g) (fderiv ℝ readADM g k) = k := by
  have e := ((track_path g k).thenApply ((smooth_readADM h).track k)).thenApply
    ((smooth_metric _).track _)
  refine e.slope.symm.trans ((step_congr ?_).trans (track_path g k).slope)
  exact (along_path h.near k).mono fun _ p => p.recover (hg.add (hk.smul _))

theorem metric_symm_d {b v : State} (h : b.1.IsSymm) (k : v.1.IsSymm) :
    (fderiv ℝ metric b v).IsSymm := by
  have e := (track_path b v).thenApply ((smooth_metric _).track _)
  rw [← e.slope]
  exact step_symm e.smooth (.of_forall fun t => metric_symm (sym_path h k t)) _

theorem space_read_d {g} (h : Chart g) (k : M4) :
    (fderiv ℝ readADM g k).1 = space k := by
  have a : Track space g k (space g) (space k) := by unfold space; bill_track
  exact ((smooth_readADM h).track k).fst.slope.symm.trans a.slope

theorem metric_d (b v : State) :
    fderiv ℝ metric b v =
      let Y := fun i => ∑ j, b.1 i j * b.2.2 j
      let Z := fun i => ∑ j, (v.1 i j * b.2.2 j + b.1 i j * v.2.2 j)
      blocks (-2*b.2.1*v.2.1 + ∑ i, (Z i*b.2.2 i + Y i*v.2.2 i)) Z Z v.1 := by
  change step metric b v = _
  unfold metric
  bill_diff
  push_cast
  congr 2
  ring

/-! ## First-order potentials -/

section
variable {I : Type} [Fintype I]

abbrev Conn (I : Type) := I → I → I → ℝ

def quad (q : Matrix I I ℝ) (Γ Δ : Conn I) : ℝ :=
  ∑ i, ∑ j, q i j * ∑ k, ∑ l, (Γ k j l * Δ l k i - Γ k k l * Δ l j i)

def surface (q : Matrix I I ℝ) (Γ : Conn I) : I → ℝ :=
  fun k => ∑ i, ∑ j, (q i j * Γ k j i - q i k * Γ j j i)

theorem half : (EE.half : ℝ) = 1/2 := by simp [EE.half]

theorem torsion (u : Matrix I I ℝ) {dg : I → Matrix I I ℝ} (h : ∀ i, (dg i).IsSymm)
    (i j k) : EE.christ u dg i j k = EE.christ u dg i k j := by
  unfold EE.christ
  tensor_ring [fun i => (h i).apply]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Matrix I I ℝ} {x v : E} {q m : Matrix I I ℝ} {g h : E → Conn I} {Γ Δ A C : Conn I}

@[bill_rule]
theorem track_quad (a : Track f x v q m) (b : Track g x v Γ A) (c : Track h x v Δ C) :
    Track (fun t => quad (f t) (g t) (h t)) x v (quad q Γ Δ)
      (quad m Γ Δ + quad q A Δ + quad q Γ C) := by
  unfold quad
  bill_track
  tensor_ring

@[bill_rule]
theorem track_surface (a : Track f x v q m) (b : Track g x v Γ A) :
    Track (fun t => surface (f t) (g t)) x v (surface q Γ)
      (surface m Γ + surface q A) := by
  unfold surface
  bill_track
  funext
  rw [Pi.add_apply]
  tensor_ring

@[bill_rule]
theorem track_christ {g : E → I → Matrix I I ℝ} {d D}
    (a : Track f x v q m) (b : Track g x v d D) :
    Track (fun t => EE.christ (f t) (g t)) x v (EE.christ q d)
      (EE.christ q D + EE.christ m d) := by
  unfold EE.christ
  bill_track
  funext i j k
  simp only [Pi.add_apply]
  tensor_ring

end

abbrev Net := YVal × HVal

def seat (w : Net) : State := (w.1.1, w.2.1)
def mom (w : Net) : M3 := w.1.2.2

def lie (w : Net) : M3 := Matrix.of fun i j =>
  ∑ k, (w.2.1.2 k * w.1.2.1 k i j + w.1.1 i k * (w.2.2 j).2 k + w.1.1 j k * (w.2.2 i).2 k)

def potential (Λ : ℝ) (w : Net) : ℝ :=
  let γ := w.1.1
  let Γ := EE.christ γ⁻¹ w.1.2.1
  vol γ * (w.2.1.1 * (2 * Λ - quad γ⁻¹ Γ Γ) +
    ∑ i, (w.2.2 i).1 * surface γ⁻¹ Γ i)

def lower (γ p : M3) : M3 :=
  γ * p * γ - (EE.pair γ p / 2) • γ

def kinetic (w : Net) : ℝ :=
  w.2.1.1 / vol w.1.1 * EE.pair (mom w) (lower w.1.1 (mom w))

/-- Gravitational Hamiltonian; density using the ΓΓ expression after dropping
a spatial divergence. -/
def ham (Λ : ℝ) (w : Net) : ℝ :=
  potential Λ w + kinetic w + EE.pair (mom w) (lie w)

@[bill_rule]
theorem track_seat (w v) : Track seat w v (seat w) (seat v) := by
  unfold seat; bill_track

@[bill_rule]
theorem track_mom (w v) : Track mom w v (mom w) (mom v) := by
  unfold mom; bill_track

@[bill_rule]
theorem smooth_lie (w) : SmoothNear lie w := by
  unfold lie; bill_track

@[bill_rule]
theorem smooth_kinetic {w : Net} (h : w.1.1.det ≠ 0) : SmoothNear kinetic w := by
  unfold kinetic lower
  bill_track
  · exact h
  · exact (vol_pos h).ne'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {Λ : E → ℝ} {f : E → Net}

theorem smooth_potential (a : SmoothNear Λ x) (b : SmoothNear f x) (h : (f x).1.1.det ≠ 0) :
    SmoothNear (fun y => potential (Λ y) (f y)) x := by
  unfold potential
  bill_track <;> exact h

theorem smooth_ham_joint (a : SmoothNear Λ x) (b : SmoothNear f x) (h : (f x).1.1.det ≠ 0) :
    SmoothNear (fun y => ham (Λ y) (f y)) x := by
  unfold ham
  bill_track [smooth_potential] <;> exact h

@[bill_rule]
theorem smooth_ham (Λ : ℝ) {w : Net} (h : w.1.1.det ≠ 0) : SmoothNear (ham Λ) w := by
  bill_track [smooth_ham_joint]
  exact h

/-! ## Canonical momentum -/

abbrev Jet (F : Type) := F × (I4 → F)
abbrev ADM := Jet State

def prolong {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (j : Jet E) : Jet F :=
  (g j.1, fun i => fderiv ℝ g j.1 (j.2 i))

@[bill_rule]
theorem smooth_prolong {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {j : Jet E} (h : SmoothNear g j.1) : SmoothNear (prolong g) j := by
  unfold prolong; bill_track

def setup (j : ADM) (p : M3) : Net :=
  ((j.1.1, (fun i => (j.2 i.succ).1), p), (j.1.2, fun i => (j.2 i.succ).2))

def extrinsic (j : ADM) : M3 :=
  (2 * j.1.2.1)⁻¹ • ((j.2 0).1 - lie (setup j 0))

def raise (γ k : M3) : M3 :=
  let u := γ⁻¹
  u * k * u - EE.pair u k • u

def momentum (j : ADM) : M3 :=
  vol j.1.1 • raise j.1.1 (extrinsic j)

/-- On shell for the momentum variation (an algebraic identity for every metric). -/
def canon (j : ADM) : Net := setup j (momentum j)

@[bill_rule]
theorem track_setup {f : E → ADM} {g : E → M3} {v j k p q}
    (a : Track f x v j k) (b : Track g x v p q) :
    Track (fun t => setup (f t) (g t)) x v (setup j p) (setup k q) := by
  unfold setup
  bill_track

@[bill_rule]
theorem smooth_extrinsic {j : ADM} (h : Proper j.1) : SmoothNear extrinsic j := by
  unfold extrinsic; bill_track
  exact mul_ne_zero two_ne_zero h.pos.ne'

@[bill_rule]
theorem smooth_momentum {j : ADM} (h : Proper j.1) : SmoothNear momentum j := by
  unfold momentum raise
  bill_track <;> first | exact h | exact h.ne

@[bill_rule]
theorem smooth_canon {j : ADM} (h : Proper j.1) : SmoothNear canon j := by
  unfold canon; bill_track; exact h

structure Sym (v : ADM) : Prop where
  base : v.1.1.IsSymm
  diff (i) : (v.2 i).1.IsSymm

structure Sound (j : ADM) : Prop extends Good j.1 where
  diff (i) : (j.2 i).1.IsSymm

theorem Sound.along {j v} (h : Sound j) (k : Sym v) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Sound (path j v t) :=
  (h.toGood.along k.base).mono fun _ e =>
    ⟨e,fun i => (h.diff i).add ((k.diff i).smul _)⟩

theorem Sound.symK {j} (h : Sound j) : (extrinsic j).IsSymm := by
  rw [extrinsic]
  refine ((h.diff 0).sub (Matrix.IsSymm.ext fun i k => ?_)).smul _
  bill_entries [lie, setup]
  tensor_ring! [fun i => (h.diff i).apply]

theorem Sound.symP {j} (h : Sound j) : (momentum j).IsSymm := by
  rw [momentum]
  refine (Matrix.IsSymm.ext fun i k => ?_).smul _
  -- transpose triple product; trace term symmetric directly
  rw [raise]
  bill_entries
  tensor_ring! [h.sym.inv.apply, h.symK.apply]

theorem pair_inv {γ : M3} (ne : γ.det ≠ 0) (h : γ.IsSymm) :
    EE.pair γ γ⁻¹ = 3 := by
  unfold EE.pair
  tensor_ring! [mul_inv ne, h.apply]

theorem trace_raise {γ : M3} (ne : γ.det ≠ 0) (h : γ.IsSymm) (k : M3) :
    EE.pair γ (raise γ k) = -2 * EE.pair γ⁻¹ k := by
  bill_entries [raise, EE.pair]
  tensor_ring! [mul_inv ne, h.apply, h.inv.apply]

theorem lower_raise {γ : M3} (ne : γ.det ≠ 0) (h : γ.IsSymm) (k : M3) :
    lower γ (raise γ k) = k := by
  rw [lower, trace_raise ne h]
  ext
  bill_entries [raise]
  tensor_ring! [mul_inv ne, inv_mul ne]

theorem lower_affine (γ p q : M3) (a : ℝ) :
    lower γ (p - a • q) = lower γ p - a • lower γ q := by
  ext
  bill_entries [lower, EE.pair]
  tensor_ring

theorem lower_symm {γ : M3} (h : γ.IsSymm) (p q : M3) :
    EE.pair p (lower γ q) = EE.pair q (lower γ p) := by
  bill_entries [lower, EE.pair]
  tensor_ring! [h.apply]

theorem extrinsic_eq {j : ADM} (h : Proper j.1) (p : M3) :
    (j.2 0).1 = (2*j.1.2.1) • extrinsic j + lie (setup j p) := by
  have n := mul_ne_zero two_ne_zero h.pos.ne'
  change _ = _ + lie (setup j 0)
  rw [extrinsic, smul_smul, mul_inv_cancel₀ n, one_smul, sub_add_cancel]

def error (j : ADM) (p : M3) : ℝ :=
  let y := p - momentum j
  j.1.2.1 / vol j.1.1 * EE.pair y (lower j.1.1 y)

@[bill_rule]
theorem track_error {f : E → ADM} {g : E → M3} {v j k q}
    (a : Track f x v j k) (h : Proper j.1) (b : Track g x v (momentum j) q) :
    Track (fun t => error (f t) (g t)) x v 0 0 := by
  unfold error lower
  bill_track
  · exact h.ne
  · exact (vol_pos h.ne).ne'
  · exact h
  all_goals simp [EE.pair]

theorem ham_action (Λ : ℝ) {j : ADM} (h : Good j.1) (p : M3) :
    ham Λ (setup j p) - EE.pair p (j.2 0).1 =
    potential Λ (setup j p) + error j p -
      j.1.2.1 * vol j.1.1 * EE.pair (raise j.1.1 (extrinsic j)) (extrinsic j) := by
  have e := (lower_symm h.sym (raise j.1.1 (extrinsic j)) p)
  rw [lower_raise h.ne h.sym] at e
  unfold EE.pair at e
  rw [extrinsic_eq h.toProper p, ham, kinetic]
  unfold error momentum
  dsimp only [mom, setup]
  rw [lower_affine, lower_raise h.ne h.sym]
  bill_entries [EE.pair]
  tensor_ring! [e, mul_inv_cancel₀ (vol_pos h.ne).ne']

/-! ## Spacetime splitting

This is applied algebraically at a point; thus can take constant frame
change matching the ADM frame at that point. -/

def connection (j : Jet M4) : Conn I4 := EE.christ j.1⁻¹ j.2

def spacetime (j : Jet M4) : ℝ :=
  quad j.1⁻¹ (connection j) (connection j)

/-- The null Lagrangian from a second minor. -/
def minor (a b : I4 → X4) : ℝ :=
  ∑ i, ∑ j, (a i i * b j j - a i j * b j i)

def nullY (b : State) : X4 :=
  (vol b.1 / b.2.1) • tx (-1) b.2.2

def nullX (b : State) : X4 := tx 0 b.2.2

def jac (j : ADM) : ℝ :=
  minor (prolong nullY j).2 (prolong nullX j).2

@[bill_rule]
theorem smooth_nullY {b} (h : Proper b) : SmoothNear nullY b := by
  unfold nullY
  bill_track
  · exact h.ne
  · exact h.pos.ne'

@[bill_rule]
theorem smooth_nullX (b) : SmoothNear nullX b := by unfold nullX; bill_track

namespace Split

private def frame (b : State) : M4 :=
  blocks b.2.1⁻¹ 0 (fun i => -b.2.2 i / b.2.1) 1

private theorem inverse {b} (h : Proper b) : coframe b * frame b = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    bill_entries [frame, coframe, sum4, Fin.succ_ne_zero, Fin.zero_ne_one,
      Ne.symm (Fin.succ_ne_zero _), Fin.succ_inj, ↓reduceIte] <;>
      tensor_ring! [mul_inv_cancel₀ h.pos.ne']

private def upper (b : State) := blocks (-1) 0 0 b.1⁻¹

private theorem upper_spec {b} (h : Good b) :
    (metric b)⁻¹ = frame b * upper b * (frame b).transpose := by
  have eu : blocks (-1) 0 0 b.1 * upper b = 1 := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      bill_entries [upper, sum4, Fin.succ_ne_zero,
        Ne.symm (Fin.succ_ne_zero _), Fin.succ_inj, ↓reduceIte] <;>
        tensor_ring! [mul_inv h.ne]
  apply Matrix.inv_eq_right_inv
  rw [coframe_metric h.sym, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (frame _),
    inverse h.toProper, mul_one, mul_assoc _ _ (upper _), eu, mul_one, ← Matrix.transpose_mul,
    mul_eq_one_comm.mp (inverse h.toProper), Matrix.transpose_one]

private theorem contraction {b} (h : Proper b) (i j) :
    ∑ k, frame b i k * coframe b k j = if i = j then 1 else 0 := by
  rw [← Matrix.mul_apply, mul_eq_one_comm.mp (inverse h), Matrix.one_apply]

private def dir (j : ADM) (i : I4) : State := ∑ a, frame j.1 a i • j.2 a

private def derivs (j : ADM) (i : I4) : M4 :=
  (frame j.1).transpose * fderiv ℝ metric j.1 (dir j i) * frame j.1

private def conn (j : ADM) : Conn I4 := EE.christ (upper j.1) (derivs j)

private theorem pull {j : ADM} (h : Good j.1) (i k l) :
    conn j i k l =
      ∑ a, ∑ b, ∑ c, coframe j.1 i a * frame j.1 b k * frame j.1 c l *
        connection (prolong metric j) a b c := by
  have e (u v) : ∑ w, coframe j.1 u w * frame j.1 w v = if u = v then 1 else 0 := by
    rw [← Matrix.mul_apply, inverse h.toProper, Matrix.one_apply]
  bill_entries [conn, EE.christ, connection, prolong, derivs, dir, map_sum,
    map_smul, Matrix.sum_apply, upper_spec h]
  tensor_ring! [e]

private theorem pull_quad {j : ADM} (h : Good j.1) :
    spacetime (prolong metric j) = quad (upper j.1) (conn j) (conn j) := by
  change quad (metric j.1)⁻¹ _ _ = _
  bill_entries [quad, pull h, upper_spec h]
  tensor_ring! [contraction h.toProper]

private def acc (j : ADM) (i : I4) : ℝ := (dir j i).2.1 / j.1.2.1
private def rot (j : ADM) (i : I4) (a : I3) : ℝ := (dir j i).2.2 a / j.1.2.1

private theorem dir_sym {j} (h : Sound j) (i) : (dir j i).1.IsSymm := by
  refine Matrix.IsSymm.ext fun k l => ?_
  bill_entries [dir, Prod.fst_sum, Matrix.sum_apply]
  tensor_ring! [fun a => (h.diff a).apply]

private theorem dir_space (j : ADM) (i : I3) : dir j i.succ = j.2 i.succ := by
  rw [dir, Fin.sum_univ_succ]
  simp [frame, Matrix.one_apply, ite_smul]

private theorem derivs_blocks {j} (h : Sound j) (i) :
    derivs j i =
      let A : X3 := fun a => ∑ k, j.1.1 a k * rot j i k
      blocks (-2 * acc j i) A A (dir j i).1 := by
  rw [derivs, metric_d]
  ext k l
  cases k using Fin.cases <;> cases l using Fin.cases <;>
    bill_entries [sum4, frame, acc, rot] <;>
    tensor_ring! [h.sym.apply, (dir_sym h i).apply, mul_inv_cancel₀ h.pos.ne']

private theorem dir_time {j : ADM} (h : Proper j.1) (k l) :
    (dir j 0).1 k l = 2 * extrinsic j k l + ∑ a,
      (j.1.1 k a * rot j l.succ a + j.1.1 l a * rot j k.succ a) := by
  simp only [rot, dir_space]
  bill_entries [dir, Prod.fst_sum, Matrix.sum_apply, Prod.smul_fst, frame,
    sum4, extrinsic_eq h 0, lie, setup]
  tensor_ring! [mul_inv_cancel₀ h.pos.ne']

private def spatial (j : ADM) : Conn I3 :=
  EE.christ j.1.1⁻¹ (fun a => (j.2 a.succ).1)

private def adapted (j : ADM) : I4 → M4 :=
  let b : X3 := fun k => acc j k.succ
  Fin.cons (blocks (acc j 0) b b (extrinsic j)) fun i =>
    let c : X3 := fun k =>
      rot j k.succ i + ∑ a, j.1.1⁻¹ i a * extrinsic j a k
    blocks (rot j 0 i + ∑ k, j.1.1⁻¹ i k * b k) c c (Matrix.of (spatial j i))

private theorem case4 {P : I4 → Prop} (a : P 0) (b : ∀ i : I3, P i.succ) (i) : P i :=
  Fin.cases a b i
private theorem conn_blocks {j} (h : Sound j) (i k l) :
    conn j i k l = adapted j i k l := by
  cases i using case4 <;> cases k using case4 <;> cases l using case4 <;>
    bill_entries [adapted, Fin.cons_zero, Fin.cons_succ, spatial, conn, EE.christ, half,
      sum4, upper, derivs_blocks h, dir_space, dir_time h.toProper] <;>
    tensor_ring! [h.sym.apply, h.symK.apply, fun a => (h.diff a).apply, inv_mul h.ne]

private def remainder (j : ADM) : ℝ :=
  (acc j 0 - EE.pair j.1.1⁻¹ (extrinsic j)) * (∑ i : I3, rot j i.succ i)
  - (∑ i : I3, ∑ k : I3, rot j i.succ k * rot j k.succ i)
  + ∑ i : I3, ((∑ k, spatial j k k i) - acc j i.succ) * rot j 0 i

private theorem decompose {j} (h : Sound j) :
    spacetime (prolong metric j) =
      quad j.1.1⁻¹ (spatial j) (spatial j) +
        EE.pair (raise j.1.1 (extrinsic j)) (extrinsic j) -
        (∑ i : I3, acc j i.succ * surface j.1.1⁻¹ (spatial j) i) + remainder j := by
  rw [pull_quad h.toGood]
  bill_entries [quad, conn_blocks h, sum4, upper, adapted,
    Fin.cons_zero, Fin.cons_succ, raise, EE.pair, surface, remainder]
  tensor_ring! [h.sym.inv.apply, h.symK.apply]

private def changed (f : State → X4) (j : ADM) (i : I4) : X4 :=
  fun k => ∑ a, coframe j.1 k a * step f j.1 (dir j i) a

private theorem jac_changed {j : ADM} (h : Proper j.1) :
    jac j = minor (changed nullY j) (changed nullX j) := by
  bill_entries [jac, minor, prolong, changed, step, dir, map_sum, map_smul, Finset.sum_apply]
  tensor_ring! [contraction h]

private theorem changed_X {j : ADM} (h : Proper j.1) (i) :
    changed nullX j i = j.1.2.1 • tx 0 (rot j i) := by
  funext k
  unfold changed nullX
  bill_diff
  cases k using case4 <;> bill_entries [sum4, coframe, rot] <;>
    tensor_ring! [mul_inv_cancel₀ h.pos.ne']

private def tau (j : ADM) (i) := (j.1.1⁻¹ * (dir j i).1).trace / 2

private theorem changed_Y {j : ADM} (h : Proper j.1) (i) :
    changed nullY j i = vol j.1.1 • tx (acc j i - tau j i) (rot j i) := by
  funext k
  unfold changed nullY
  bill_diff
  · cases k using case4 <;> bill_entries [sum4, coframe, rot, tau, acc] <;>
      tensor_ring! [mul_inv_cancel₀ h.pos.ne']
  · exact h.ne
  · exact h.pos.ne'

private theorem jac_value {j} (h : Sound j) :
    jac j = j.1.2.1 * vol j.1.1 * remainder j := by
  have time : tau j 0 = EE.pair j.1.1⁻¹ (extrinsic j) + ∑ i : I3, rot j i.succ i := by
    bill_entries [tau, dir_time h.toProper, EE.pair]
    tensor_ring! [h.sym.inv.apply, inv_mul h.ne]
  have space (i : I3) : tau j i.succ = ∑ k, spatial j k k i := by
    bill_entries [tau, dir_space, spatial, EE.christ, half]
    tensor_ring! [h.sym.inv.apply, fun a => (h.diff a).apply]
  bill_entries [jac_changed h.toProper, minor, changed_Y h.toProper, changed_X h.toProper,
    time, space, sum4, remainder]
  tensor_ring!

end Split

open Split in
/-- Expansion of the spacetime ΓΓ Lagrangian in ADM variables. `jac` on
the right is a null Lagrangian; `error` vanishes quadratically in the
momentum mismatch. -/
theorem split (Λ : ℝ) {j} (h : Sound j) (p : M3) :
    ham Λ (setup j p) - EE.pair p (j.2 0).1 =
      vol (metric j.1) * (2 * Λ - spacetime (prolong metric j)) + jac j + error j p := by
  rw [ham_action Λ h.toGood, decompose h, jac_value h, h.vol_metric]
  dsimp only [potential, setup]
  simp only [spatial, acc, dir_space]
  tensor_ring! [mul_inv_cancel₀ h.pos.ne']

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
