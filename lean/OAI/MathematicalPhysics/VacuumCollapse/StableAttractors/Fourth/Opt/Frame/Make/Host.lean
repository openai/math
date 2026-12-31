module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.FrameMasks
import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box.OptInverseLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Choosing the optical frame; low host bounds

Exact layer and low host calculus of EOpt.4.
We use the symmetric orthonormalization also for the host frame.
In the host bracket and frame estimates it's important to track the
label budget carefully.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.Make

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
open scoped TensRing

section

open Axial Rough ER Filter Topology

/-! ## Two-by-two symmetric orthonormalization

`root M` is the symmetric positive inverse square root. (We only
use the orthonormality and symmetry identities.)
-/

def diag (A : Mat 2) := A 0 0 + A 1 1
def delta (A : Mat 2) := Real.sqrt A.det
def tau (A : Mat 2) := diag A + 2 * delta A
def root (A : Mat 2) : Mat 2 := fun i j =>
  (delta A)⁻¹ * (Real.sqrt (tau A))⁻¹ *
    ((diag A + delta A) * Mat.one 2 i j - A i j)

structure SPD (A : Mat 2) : Prop where
  symm : A.Symm
  det : 0 < A.det
  positive : 0 < tau A

lemma det2 (A : Mat 2) : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
  Matrix.det_fin_two A.toMatrix

variable {A : Mat 2}

lemma diag_root (h : SPD A) : diag (root A) = Real.sqrt (tau A) * (delta A)⁻¹ := by
  have hs := Real.sq_sqrt h.positive.le
  have hs' := Real.sqrt_pos_of_pos h.positive
  simp only [root, Mat.one, ite_true, mul_one, diag]
  field_simp
  unfold tau diag at hs ⊢
  linear_combination -(delta A)⁻¹ * hs

lemma root_one : root (Mat.one 2) = Mat.one 2 := by
  funext i j
  simp only [root, delta, tau, diag, Mat.det_one, Real.sqrt_one, inv_one, mul_one, one_mul]
  norm_num [Mat.one]
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  split <;> norm_num

lemma SPD.delta_pos (h : SPD A) : 0 < delta A := Real.sqrt_pos_of_pos h.det

lemma SPD.root_symm (h : SPD A) : (root A).Symm := by
  intro i j
  simp only [root, Mat.one, eq_comm (a := i), h.symm i j]

lemma SPD.ortho (h : SPD A) : ((root A).mm A).mm (root A).tp = Mat.one 2 := by
  have cay (i j) : ∑ k, A i k * A k j =
      diag A * A i j - delta A ^ 2 * (if i = j then 1 else 0) := by
    rw [delta, Real.sq_sqrt h.det.le, det2]
    fin_cases i <;> fin_cases j <;> simp [diag, Fin.sum_univ_two] <;> ring
  have d := inv_mul_cancel₀ h.delta_pos.ne'
  have t : (Real.sqrt (tau A))⁻¹ ^2 * (diag A + 2 * delta A) = 1 := by
    rw [inv_pow, Real.sq_sqrt h.positive.le, ← tau, inv_mul_cancel₀ h.positive.ne']
  rw [h.root_symm.tp_eq]
  funext i j
  unfold Mat.mm root Mat.one
  tens_ring [cay, d, t]

/-! ## Definition of the frame -/

@[elab_as_elim] lemma cases4 {M : Fin 4 → Prop} (i) (zero : M 0) (one : M 1)
    (cut : ∀ a, M (screen a)) : M i := by
  fin_cases i
  exact zero
  exact one
  exact cut 0
  exact cut 1

lemma sum4 (f : Fin 4 → ℝ) :
    ∑ i, f i = f 0 + f 1 + ∑ a, f (screen a) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_two, add_assoc (_ + _)]
  rfl

variable {Z : Type}

def four (u t : Z) (s : Fin 2 → Z) : Fin 4 → Z :=
  Fin.cons u (Fin.cons t s)

lemma four0 (u t : Z) (s) : four u t s 0 = u := rfl
lemma four1 (u t : Z) (s) : four u t s 1 = t := rfl
lemma fourE (u t : Z) (s a) : four u t s (screen a) = s a := by fin_cases a <;> rfl

lemma unit0 (p) (x) : unit p 0 x = 1 := rfl
lemma unit1 (p) (x) : unit p 1 x = 1 := rfl
lemma unitE (p) (x) (a) : unit p (screen a) x = p.T (x 1) a := by fin_cases a <;> rfl

/-- A pair of scalar fields (evaluate on host and actual). -/
abbrev Field := Pack → CF

def F₀ (p : Pack) (x : X 4) : Mat 2 :=
  root (cut p p.host x)

section

variable (p : Pack) (B : Box) (x : X 4)

/-- Gram in host cut frame. -/
def gram := ((F₀ p x).mm (cut p B x)).mm (F₀ p x).tp

def rect := root (gram p B x)

/-- Cut frame matrix and its inverse, normalized by screen units. -/
def F := (rect p B x).mm (F₀ p x)

def Fi := (cut p B x).mm (F p B x).tp

end

def β (a : Fin 2) : Field := fun p B x =>
  -∑ j, (cut p B x).inv a j * m p B 1 (screen j) x

def shift (a : Fin 2) : Field := fun p B x =>
  -∑ j, (cut p B x).inv a j * m p B 0 (screen j) x

def lapse : Field := fun p B x =>
  -(m p B 0 1 x + ∑ j, β j p B x * m p B 0 (screen j) x)

/-- Regular correction in v-numerator. -/
def correction : Field := fun p B x =>
  ∑ j, shift j p B x * m p B 0 (screen j) x

def v : Field := fun p B x =>
  ((lapse p B x)⁻¹ * 2⁻¹) * (m p B 0 0 x + correction p B x)

/-- Frame vectors in box units; first index selects the vector. -/
def row : Fin 4 → Fin 4 → Field := four
  (four 0 1 β)
  (four lapse⁻¹ (lapse⁻¹ * v) (fun a => lapse⁻¹ * (shift a + β a * v)))
  (fun a => four 0 0 (fun j p B x => F p B x a j))

/-- Inverse of the matrix of `row`s. -/
def col : Fin 4 → Fin 4 → Field := four
  (four (-v) lapse (fun a p B x => -∑ j, shift j p B x * Fi p B x j a))
  (four 1 0 (fun a p B x => -∑ j, β j p B x * Fi p B x j a))
  (fun j => four 0 0 (fun a p B x => Fi p B x j a))

/-- Set the frame of a box from the formulas (ignore any existing frame). -/
def install (p : Pack) (B : Box) : Box :=
  { B with fr := fun i x j => row i j p B x * unit p j x }

/-- Interpret a coefficient recipe via this installation. -/
def cf (f : CF) : Field := fun p B => f (install p B)

/-- Scaled partial. -/
def partialUnit (i : Fin 4) (f : Field) : Field :=
  fun p B x => unit p i x * pd i (f p B) x

def der (a : Fin 4) (f : Field) : Field :=
  fun p B => (install p B).der a (f p B)

lemma der_eq (a : Fin 4) (f : Field) :
    der a f = fun p B x => ∑ i, row a i p B x * partialUnit i f p B x := by
  funext p B x
  simp only [der, Box.der, install, partialUnit, smul_eq_mul, mul_assoc]

lemma cf_fr (a i : Fin 4) :
    cf (CF.fr a i) = fun p B x => ∑ j, row a j p B x * J p B i j x := by
  funext p B x
  simp only [cf, CF.fr, Box.J, install, J, Mat.mv]
  tens_ring

/-! ## Exact identities -/

/-- Assumptions for the exact frame identities on a single box.
They include nondegeneracies; they'll follow on host now, on actual
later via estimates. -/
structure Ready (p : Pack) (B : Box) : Prop where
  base : Base p
  bare : Bare B
  same : B.dom = p.dom
  cutdet : ∀ x ∈ p.dom, (cut p B x).det ≠ 0
  spd : ∀ x ∈ p.dom, SPD (gram p B x)
  lap : ∀ x ∈ p.dom, 0 < lapse p B x
  future : ∀ x ∈ p.dom, 0 < cf (CF.fr 0 0) p B x
  opt : ∀ x ∈ p.dom, m p B 1 1 x = (cut p B x).inv.bil
    (fun i => m p B 1 (screen i) x) (fun i => m p B 1 (screen i) x)

lemma m_symm (p : Pack) (B : Box) (x : X 4) (i j) : m p B i j x = m p B j i x := by
  have h : (B.metric x).Symm := (Mat.Symm.pull (unpack_swap _) _).smul _
  unfold m
  rw [h i j]
  ring

lemma cut_symm (p : Pack) (B : Box) (x : X 4) : (cut p B x).Symm :=
  fun _ _ => m_symm _ _ _ _ _

lemma gram_symm (p : Pack) (B : Box) (x : X 4) : (gram p B x).Symm := by
  rw [gram, Mat.symm_iff_tp, Mat.tp_mm, Mat.tp_mm, (cut_symm _ _ _).tp_eq, Mat.tp_tp, Mat.mm_assoc]

variable {p : Pack} {B : Box} {x : X 4}

section

variable (hp : Base p) (hx : x ∈ p.dom)
include hp hx

lemma unit_pos (i) : 0 < unit p i x := by
  cases i using cases4
  · rw [unit0]; exact one_pos
  · rw [unit1]; exact one_pos
  · rw [unitE]; exact (hp.scales _ hx).2.1 _

lemma diag_host : 0 < diag (cut p p.host x) := by
  obtain ⟨_, _, a, d, _⟩ := hp.flat x hx
  rw [det2, cut_symm p p.host x 1 0] at d
  apply add_pos a
  exact pos_of_mul_pos_right ((mul_self_nonneg _).trans_lt (sub_pos.mp d)) a.le

lemma spd_host : SPD (cut p p.host x) :=
  ⟨cut_symm _ _ _, (hp.flat x hx).2.2.2.1, add_pos_of_pos_of_nonneg (diag_host hp hx)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))⟩

lemma gram_host : gram p p.host x = Mat.one 2 := (spd_host hp hx).ortho

lemma F_host : F p p.host x = F₀ p x := by
  simp [F, rect, gram_host hp hx, root_one]

lemma m1_host (i) : m p p.host 1 (screen i) x = 0 := by
  rw [screen.eq_succ]
  exact (hp.flat x hx).2.1 _

lemma β_host (i) : β i p p.host x = 0 := by simp [β, m1_host hp hx]
lemma lapse_host : lapse p p.host x = -m p p.host 0 1 x := by simp [lapse, β_host hp hx]

lemma cf_fr_D (i) : cf (CF.fr 0 i) p p.host x = J p p.host i 1 x := by
  simp [cf_fr, sum4, row, four0, four1, fourE, β_host hp hx]

lemma straight : (install p p.host).D x = axis (X 4) 1 := by
  funext i
  cases i using cases4
  · simp [Box.D, install, row, four0]
  · simp [Box.D, install, row, four0, four1, unit1]
  · simp [Box.D, install, row, four0, fourE, β_host hp hx, screen.ne_one]

omit hx in
lemma ready_host : Ready p p.host where
  base := hp
  bare := hp.host
  same := hp.same
  cutdet x hx := (spd_host hp hx).det.ne'
  spd x hx := by rw [gram_host hp hx]; constructor <;> norm_num [tau, diag, delta, Mat.one]
  lap x hx := by rw [lapse_host hp hx]; exact neg_pos.mpr (hp.flat x hx).1
  future x hx := by rw [cf_fr_D hp hx, J, unit1, mul_one]; exact (hp.flat x hx).2.2.2.2
  opt x hx := by
    simp only [Mat.bil, m1_host hp hx, mul_zero, Finset.sum_const_zero]
    exact (hp.flat x hx).2.1 0

end

/-- Normalized frame and its inverse. -/
def rows (p : Pack) (B : Box) (x : X 4) : Mat 4 := fun i j => row i j p B x
def cols (p : Pack) (B : Box) (x : X 4) : Mat 4 := fun i j => col i j p B x

namespace Ready

variable (h : Ready p B) (hx : x ∈ p.dom)
include h

lemma nhds (hx : x ∈ p.dom) : ∀ᶠ y in 𝓝 x, y ∈ p.dom :=
  h.base.act.open_dom.eventually_mem hx

include hx

lemma mem : x ∈ B.dom := by rwa [h.same]

lemma ortho : ((F p B x).mm (cut p B x)).mm (F p B x).tp = Mat.one 2 := by
  simpa only [F, rect, gram, Mat.tp_mm, Mat.mm_assoc] using (h.spd _ hx).ortho

lemma F_Fi : (F p B x).mm (Fi p B x) = Mat.one 2 := by
  rw [Fi, ← Mat.mm_assoc, h.ortho hx]

lemma row_col (i j) :
    ∑ k, row i k p B x * col k j p B x = if i = j then 1 else 0 := by
  have ff : ∀ a b, ∑ c, F p B x a c * Fi p B x c b = if a = b then 1 else 0 :=
    fun a b => congrFun (congrFun (h.F_Fi hx) a) b
  rw [sum4]
  cases i using cases4 <;> cases j using cases4 <;>
    simp only [row, col, four0, four1, fourE, Pi.zero_apply, Pi.one_apply, Pi.inv_apply,
      Pi.mul_apply, Pi.add_apply, Pi.neg_apply, screen.inj_iff, screen.ne_zero, screen.ne_one,
      Ne.symm (screen.ne_zero _), Ne.symm (screen.ne_one _), one_ne_zero, zero_ne_one,
      ite_true, ite_false] <;>
    tens_ring [ff, inv_mul_cancel₀ (h.lap x hx).ne']

/-- Lowering an index on the frame. This one calculation is where we use
all the shift and lapse formulas and the optical constraint. -/
lemma metric_row (i j) :
    ∑ k, m p B j k x * row i k p B x =
      ∑ k, Box.η i k * col j k p B x := by
  have mi : ∀ a b, ∑ c, m p B (screen a) (screen c) x * (cut p B x).inv c b
      = if a = b then 1 else 0 := Mat.mm_inv_sum (h.cutdet x hx)
  have o := h.opt _ hx
  unfold Mat.bil at o
  have lap : m p B 0 1 x = -lapse p B x - ∑ a, β a p B x * m p B 0 (screen a) x := by
    unfold lapse; ring
  have vel : m p B 0 0 x = v p B x * lapse p B x * 2 - correction p B x := by
    unfold v; field_simp [(h.lap x hx).ne']; ring
  unfold correction shift at vel
  unfold β at lap
  have cut_apply (a b) : cut p B x a b = m p B (screen a) (screen b) x := rfl
  rw [sum4]
  cases i using cases4 <;>
    simp only [Box.η, one_ne_zero, screen.ne_zero, screen.ne_one, ite_true, ite_false,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ] <;>
    cases j using cases4 <;>
    simp only [row, col, four0, four1, fourE, Pi.zero_apply, Pi.one_apply,
      Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Pi.inv_apply, shift, β, Fi,
        Mat.mm, Mat.tp, cut_apply] <;>
    tens_ring [m_symm p B x, (cut_symm p B x).inv, vel, lap, o, mi,
      inv_mul_cancel₀ (h.lap x hx).ne']

lemma norm_fr (i j) :
    (B.metric x).bil ((install p B).fr i x) ((install p B).fr j x) = Box.η i j := by
  have η (a b) : Box.η a b = Box.η b a := by fin_cases a <;> fin_cases b <;> rfl
  have mr := h.metric_row hx
  unfold m at mr
  simp only [Mat.bil, install]
  tens_ring [mr, h.row_col hx, η]

lemma det_pair : (rows p B x).det * (cols p B x).det = 1 := by
  have e : (rows p B x).mm (cols p B x) = Mat.one 4 := by funext i j; exact h.row_col hx i j
  rw [← Mat.det_mm, e, Mat.det_one]

omit h hx in
lemma det_fr_eq : ((install p B).frame x).det = (rows p B x).det * ∏ i, unit p i x := by
  have e : (install p B).frame x = fun i j => unit p j x * row i j p B x := by
    funext i j; exact mul_comm _ _
  rw [e, mul_comm]
  exact Matrix.det_mul_row (fun j => unit p j x) (rows p B x).toMatrix

lemma det_fr : ((install p B).frame x).det ≠ 0 := by
  rw [det_fr_eq]
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one (h.det_pair hx))
    (Finset.prod_ne_zero_iff.mpr fun i _ => (unit_pos h.base hx i).ne')

lemma inv_fr :
    ((install p B).frame x).inv = fun i j => col i j p B x * (unit p i x)⁻¹ := by
  apply Mat.inv_eq_right_inv
  funext i j
  simp only [Mat.mm, Box.frame, install, Mat.one]
  tens_ring [fun i => inv_mul_cancel₀ (unit_pos h.base hx i).ne', h.row_col hx]

end Ready

/-! ## Smoothness -/

lemma smooth_unit (hp : Base p) (hx : x ∈ p.dom) (i) : CAt ⊤ (unit p i) x := by
  cases i using cases4
  · exact contDiffAt_const
  · exact contDiffAt_const
  · rename_i a
    simp only [show unit p (screen a) = _ from funext (fun y => unitE p y a)]
    exact (CAt.pi_iff.mp (hp.scales _ hx).1 a).comp x ((contDiff_apply ℝ ℝ 1).contDiffAt)

namespace Ready

variable (h : Ready p B) (hx : x ∈ p.dom)
include h hx

lemma smooth_depth : CAt ⊤ B.depth x := h.bare.smooth_depth _ (h.mem hx)
lemma depth_pos : 0 < B.depth x := h.bare.depth_pos _ (h.mem hx)

lemma smooth_y : CAt ⊤ B.y x := h.bare.smooth_y _ (h.mem hx)
lemma patch : B.y x ∈ B.patch := ⟨x, h.mem hx, rfl⟩
lemma smooth_g : CAt ⊤ B.g (B.y x) := h.bare.smooth_g _ (h.patch hx)
lemma smooth_a : CAt ⊤ B.a (B.y x) := h.bare.smooth_a _ (h.patch hx)

lemma smooth_J : CAt ⊤ B.J x :=
  CAt.mat_iff.mpr fun i j => CAt.pi_iff.mp ((h.smooth_y hx).pd j le_top) i

lemma smooth_J_unit (i j) : CAt ⊤ (J p B i j) x :=
  ((h.smooth_J hx).entry i j).mul (smooth_unit h.base hx j)

lemma smooth_metric : CAt ⊤ B.metric x := by
  have g : CAt ⊤ (fun y => tensor B.g (B.y y)) x :=
    CAt.mat_iff.mpr fun _ _ => CAt.pi_iff.mp ((h.smooth_g hx).comp x (h.smooth_y hx)) _
  exact ((h.smooth_depth hx).inv (h.depth_pos hx).ne').smul (g.pull (h.smooth_J hx))

lemma smooth_m (i j) : CAt ⊤ (m p B i j) x :=
  (((h.smooth_metric hx).entry i j).mul (smooth_unit h.base hx i)).mul (smooth_unit h.base hx j)

lemma smooth_cut : CAt ⊤ (cut p B) x :=
  CAt.mat_iff.mpr fun i j => h.smooth_m hx (screen i) (screen j)

omit h hx in
lemma smooth_root {f : X 4 → Mat 2} (hf : CAt ⊤ f x) (hs : SPD (f x)) :
    CAt ⊤ (fun y => root (f y)) x := by
  have d := hf.det.sqrt hs.det.ne'
  have s := (hf.entry 0 0).add (hf.entry 1 1)
  have t : CAt ⊤ (fun y => tau (f y)) x := s.add ((CAt.const 2).mul d)
  exact CAt.mat_iff.mpr fun i j =>
    ((d.inv hs.delta_pos.ne').mul
      ((t.sqrt hs.positive.ne').inv (Real.sqrt_pos_of_pos hs.positive).ne')).mul
      (((s.add d).mul (CAt.const (Mat.one 2 i j))).sub (hf.entry i j))

lemma smooth_F₀ : CAt ⊤ (F₀ p) x :=
  smooth_root ((ready_host h.base).smooth_cut hx) (spd_host h.base hx)

lemma smooth_rect : CAt ⊤ (rect p B) x :=
  smooth_root (((h.smooth_F₀ hx).mm (h.smooth_cut hx)).mm (h.smooth_F₀ hx).tp) (h.spd _ hx)

lemma smooth_F : CAt ⊤ (F p B) x := (h.smooth_rect hx).mm (h.smooth_F₀ hx)

lemma smooth_Fi : CAt ⊤ (Fi p B) x := (h.smooth_cut hx).mm (h.smooth_F hx).tp

lemma smooth_β (a) : CAt ⊤ (β a p B) x :=
  .neg (.sum fun j _ => (((h.smooth_cut hx).matInv (h.cutdet _ hx)).entry a j).mul
    (h.smooth_m hx 1 (screen j)))

lemma smooth_shift (a) : CAt ⊤ (shift a p B) x :=
  .neg (.sum fun j _ => (((h.smooth_cut hx).matInv (h.cutdet _ hx)).entry a j).mul
    (h.smooth_m hx 0 (screen j)))

lemma smooth_lapse : CAt ⊤ (lapse p B) x :=
  .neg ((h.smooth_m hx 0 1).add (.sum fun j _ =>
    (h.smooth_β hx j).mul (h.smooth_m hx 0 (screen j))))

lemma smooth_lapse_inv : CAt ⊤ (lapse p B)⁻¹ x :=
  (h.smooth_lapse hx).inv (h.lap _ hx).ne'

lemma smooth_correction : CAt ⊤ (correction p B) x :=
  .sum fun j _ => (h.smooth_shift hx j).mul (h.smooth_m hx 0 (screen j))

lemma smooth_v : CAt ⊤ (v p B) x :=
  ((h.smooth_lapse_inv hx).mul (CAt.const 2⁻¹)).mul
    ((h.smooth_m hx 0 0).add (h.smooth_correction hx))

lemma smooth_row (i j) : CAt ⊤ (row i j p B) x := by
  cases i using cases4 <;> cases j using cases4 <;>
    simp only [row, four0, four1, fourE] <;> try exact contDiffAt_const
  · exact h.smooth_β hx _
  · exact h.smooth_lapse_inv hx
  · exact (h.smooth_lapse_inv hx).mul (h.smooth_v hx)
  · exact (h.smooth_lapse_inv hx).mul
      ((h.smooth_shift hx _).add ((h.smooth_β hx _).mul (h.smooth_v hx)))
  · exact (h.smooth_F hx).entry _ _

omit hx in
lemma valid : (install p B).Valid := by
  have dom : ∀ {z}, z ∈ (install p B).dom → z ∈ p.dom := by rw [← h.same]; exact fun h => h
  exact { h.bare with
    smooth_fr := fun i z hz => CAt.pi_iff.mpr fun j =>
      (h.smooth_row (dom hz) i j).mul (smooth_unit h.base (dom hz) j)
    norm_fr := fun i j _ hz => h.norm_fr (dom hz) i j
    det_fr := fun _ hz => h.det_fr (dom hz)
    D_U := fun _ _ => zero_mul _
    D_t := fun _ _ => one_mul (1 : ℝ)
    E_U := by intro i x _; fin_cases i <;> exact zero_mul _
    E_t := by intro i x _; fin_cases i <;> exact zero_mul _
    L_U := fun _ hz => mul_pos (inv_pos.mpr (h.lap _ (dom hz))) one_pos
    future := fun _ hz => h.future _ (dom hz) }

lemma cf_dg (μ i) :
    cf (CF.reg μ (CF.g i)) p B x = Frame.dg μ i B x := by
  change (install p B).reg _ ((fun y => B.g y i) ∘ (install p B).y) _ = _
  rw [reg_pull h.valid (h.mem hx) _ ((CAt.pi_iff.mp (h.smooth_g hx) i).diff le_top),
    show (install p B).y = B.y by rfl, pd_apply _ ((h.smooth_g hx).diff le_top)]
  rfl

lemma cf_daux (μ i) :
    cf (CF.reg μ (CF.aux i)) p B x = Frame.daux μ i B x := by
  change (install p B).reg _ ((fun y => B.a y i) ∘ (install p B).y) _ = _
  rw [reg_pull h.valid (h.mem hx) _ ((CAt.pi_iff.mp (h.smooth_a hx) i).diff le_top),
    show (install p B).y = B.y by rfl, pd_apply _ ((h.smooth_a hx).diff le_top)]
  rfl

/-! ## Identities with regular components -/

/-- Regular-coordinate frame components, as a matrix. -/
def vectors (p : Pack) (B : Box) (x : X 4) : Mat 4 :=
  fun a i => cf (CF.fr a i) p B x

/-- Inverse metric resolution, moved from box to regular coordinates. -/
lemma dual :
    Box.η.pull (vectors p B x) = B.depth x • (tensor B.g (B.y x)).inv := by
  have v : vectors p B x = ((install p B).frame x).mm (B.J x).tp := by
    rw [← Mat.tp_tp (((install p B).frame x).mm _), Mat.tp_mm, Mat.tp_tp]; rfl
  rw [v, Mat.pull_mm, ← Box.raised h.valid (h.mem hx)]
  change (B.metric x).inv.pull _ = _
  rw [Box.metric, Mat.inv_smul, inv_inv, Mat.inv_pull, Mat.smul_pull, Mat.tp_inv,
    Mat.inv_pull_cancel _ (by rw [Mat.det_tp]; exact h.bare.det_J _ (h.mem hx))]

lemma J_inv (i j) :
    (B.J x).inv i j = (B.depth x)⁻¹ * unit p i x *
      ∑ a, ∑ b, ∑ k,
        row a i p B x * Box.η a b * cf (CF.fr b k) p B x * tensor B.g (B.y x) k j := by
  let V := vectors p B x
  let F := ((install p B).frame x).tp
  have v : (B.J x).mm F = V.tp := rfl
  have n := h.dual hx
  unfold Mat.pull at n
  have e : (B.J x).inv = (B.depth x)⁻¹ • ((F.mm (Box.η.mm V)).mm (tensor B.g (B.y x))) := by
    apply Mat.inv_eq_right_inv
    rw [Mat.mm_smul, ← Mat.mm_assoc, ← Mat.mm_assoc, v, n,
      Mat.smul_mm, Mat.inv_mm_self (h.bare.det_g _ ⟨x, h.mem hx, rfl⟩),
      smul_smul, inv_mul_cancel₀ (h.bare.depth_pos _ (h.mem hx)).ne', one_smul]
  rw [e]
  simp only [F, V, Mat.mm, Mat.tp, Box.frame, install, vectors, Pi.smul_apply, smul_eq_mul]
  tens_ring

def outgoing (i : Fin 4) : Field := fun p B x =>
  (∑ a, cf (CF.fr (screen a) 0) p B x * cf (CF.fr (screen a) i) p B x) -
    B.depth x * CF.u 0 i B x

/-- Solve for regular components of L from D, E, without exposing
a label Jacobian. -/
lemma cf_fr_L (i) :
    cf (CF.fr 1 i) p B x = (cf (CF.fr 0 0) p B x)⁻¹ *
      (outgoing i p B x - (2⁻¹ * (cf (CF.fr 0 0) p B x)⁻¹ * outgoing 0 p B x) *
        cf (CF.fr 0 i) p B x) := by
  have e j : outgoing j p B x =
      cf (CF.fr 0 0) p B x * cf (CF.fr 1 j) p B x +
      cf (CF.fr 1 0) p B x * cf (CF.fr 0 j) p B x := by
    unfold outgoing CF.u
    rw [← show _ = B.depth x * (tensor B.g (B.y x)).inv 0 j from
      congrFun (congrFun (h.dual hx) 0) j,
      ← Mat.bil_axis_axis (Box.η.pull _), Mat.pull_bil, Box.eta_bil,
      Fin.sum_univ_two, show screen 0 = 2 from rfl, show screen 1 = 3 from rfl]
    simp only [Mat.mv_axis_apply, vectors]
    ring
  rw [e, e]
  field_simp [(h.future _ hx).ne']
  ring

end Ready

/-! ## The normalized commutator -/

def length (i : Fin 4) : Field := fun p _ => unit p i

/-- Correction due to varying units. -/
def zoom (a i) := der a (length i) * (length i)⁻¹

/-- Differentiate the frame, in box units. -/
def changeRow (a b i) := der a (row b i) + zoom a i * row b i

/-- Commutator (in the coordinate basis rescaled to box units). -/
def comm (a b i) := changeRow a b i - changeRow b a i

lemma Ready.changeRow_eq (h : Ready p B) (hx : x ∈ p.dom) (a b i) :
    (install p B).der a (fun y => (install p B).fr b y i) x =
      changeRow a b i p B x * unit p i x := by
  simp only [Box.der, install, pd_mul _ ((h.smooth_row hx b i).diff le_top)
    ((smooth_unit h.base hx i).diff le_top),
    changeRow, zoom, length, der, Pi.add_apply, Pi.mul_apply, Pi.inv_apply, smul_eq_mul]
  tens_ring [inv_mul_cancel₀ (unit_pos h.base hx i).ne']

lemma Ready.br (h : Ready p B) (hx : x ∈ p.dom) (a b c) :
    cf (CF.br a b c) p B x = ∑ i, col i c p B x * comm a b i p B x := by
  simp only [cf, CF.br, h.inv_fr hx, h.changeRow_eq hx, comm, Pi.sub_apply]
  tens_ring [fun i => inv_mul_cancel₀ (unit_pos h.base hx i).ne']

lemma der_D (f) :
    der 0 f = fun p B x => partialUnit 1 f p B x +
      ∑ i, β i p B x * partialUnit (screen i) f p B x := by
  rw [der_eq]
  simp [sum4, row, four0, four1, fourE]

lemma der_E (a f) :
    der (screen a) f = fun p B x =>
      ∑ i, F p B x a i * partialUnit (screen i) f p B x := by
  rw [der_eq]
  simp only [sum4, row, fourE, four0, four1, Pi.zero_apply, zero_mul, zero_add]

lemma der_host (hp : Base p) (hx : x ∈ p.dom) (f) :
    der 0 f p p.host x = pd 1 (f p p.host) x := by
  simp [der_D, partialUnit, unit1, β_host hp hx]

lemma der_zero (a) : der a 0 = 0 := by
  funext p B x; simp [der, Box.der, show (0 : X 4 → ℝ) = fun _ => 0 by rfl, pd_const]

lemma der_one (a) : der a 1 = 0 := by
  funext p B x; simp [der, Box.der, show (1 : X 4 → ℝ) = fun _ => 1 by rfl, pd_const]

lemma change0 (a b) : changeRow a b 0 = der a (row b 0) := by
  simp [changeRow, zoom, show length 0 = 1 from rfl, der_one]

lemma change1 (a b) : changeRow a b 1 = der a (row b 1) := by
  simp [changeRow, zoom, show length 1 = 1 from rfl, der_one]

lemma Ready.br_DE (h : Ready p B) (hx : x ∈ p.dom) (a b) :
    cf (CF.br 0 (screen a) (screen b)) p B x =
      ∑ i, Fi p B x i b * comm 0 (screen a) (screen i) p B x := by
  rw [h.br hx, sum4]
  simp only [comm, col, change0, change1, row, four0, four1, fourE, der_zero, der_one,
    sub_self, Pi.zero_apply, mul_zero, zero_add]

lemma Ready.br_L (h : Ready p B) (hx : x ∈ p.dom) (a b) :
    cf (CF.br a b 1) p B x = lapse p B x * comm a b 0 p B x := by
  rw [h.br hx, sum4]
  simp [col, four0, four1, fourE]

lemma κ_eq (hp : Base p) (hx : x ∈ p.dom) :
    cf (CF.br 0 1 1) p p.host x = - κ p x := by
  have h := ready_host hp
  have e : (fun y => (lapse p p.host)⁻¹ y * m p p.host 0 1 y) =ᶠ[𝓝 x] (fun _ => -1) :=
    (h.nhds hx).mono fun y hy => by
      simp [lapse_host hp hy, (hp.flat _ hy).1.ne]
  have d := pd_congr 1 e
  rw [pd_mul _ ((h.smooth_lapse_inv hx).diff le_top) ((h.smooth_m hx 0 1).diff le_top),
    pd_const] at d
  rw [h.br_L hx]
  simp only [comm, change0, row, four0, four1, der_zero, sub_zero, der_host hp hx, lapse_host hp hx,
    κ, Pi.inv_apply, inv_neg] at d ⊢
  linear_combination -d

/-! ## Symmetry gain for LE

We isolate the potentially singular term in the screen projection as
`L(rect)`. Differentiate `rect = F * Fi_host`; we thus pay also
an error from the choice of projection (`Fi - Fi_host`) and from
differentiating the host-only factor.
-/

def S (a b : Fin 2) : Field := fun p B x => rect p B x a b

def face (a i : Fin 2) : Field := fun p B x => F p B x a i

def back (i a : Fin 2) : Field := fun p B x => Fi p B x i a

def reference (f : Field) : Field := fun p _ => f p p.host

/-- The potentially singular term in the LE screen commutator;
see `shear_err` for the remainder. -/
def shear (a b) := der 1 (S a b)

namespace Ready

variable (h : Ready p B) (hx : x ∈ p.dom)
include h hx

lemma S_eq : rect p B x = (F p B x).mm (Fi p p.host x) := by
  rw [F, Mat.mm_assoc, ← F_host h.base hx, (ready_host h.base).F_Fi hx, Mat.mm_one]

lemma shear_eq (a b) : shear a b p B x =
    ∑ i, (der 1 (face a i) p B x * reference (back i b) p B x +
      face a i p B x * der 1 (reference (back i b)) p B x) := by
  have e : S a b p B =ᶠ[𝓝 x] fun y => ∑ i, face a i p B y * reference (back i b) p B y :=
    (h.nhds hx).mono fun _ hy => congrFun (congrFun (h.S_eq hy) a) b
  have l i : DifferentiableAt ℝ (face a i p B) x :=
    ((h.smooth_F hx).entry a i).diff le_top
  have r i : DifferentiableAt ℝ (reference (back i b) p B) x :=
    (((ready_host h.base).smooth_Fi hx).entry i b).diff le_top
  simp only [shear, der, Box.der, smul_eq_mul, pd_congr _ e,
    pd_sum (f := fun i y => face a i p B y * reference (back i b) p B y) _
      (fun i _ => (l i).mul (r i)), pd_mul _ (l _) (r _)]
  tens_ring

lemma shear_err (a b) :
    cf (CF.br 1 (screen a) (screen b)) p B x - shear a b p B x =
      (col 0 (screen b) p B x * comm 1 (screen a) 0 p B x +
        col 1 (screen b) p B x * comm 1 (screen a) 1 p B x) +
      ∑ i, ((back i b p B x - reference (back i b) p B x) * der 1 (face a i) p B x +
        back i b p B x *
          (zoom 1 (screen i) p B x * face a i p B x - changeRow (screen a) 1 (screen i) p B x)
        - face a i p B x * der 1 (reference (back i b)) p B x) := by
  rw [h.br hx, sum4, h.shear_eq hx, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show col (screen i) (screen b) = back i b by simp only [col, fourE]; rfl,
    comm, changeRow, show row (screen a) (screen i) = face a i by simp only [row, fourE]; rfl]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  ring

lemma shear_symm (a b) : shear a b p B x = shear b a p B x := by
  have e : S a b p B =ᶠ[𝓝 x] S b a p B :=
    (h.nhds hx).mono fun _ hy => (h.spd _ hy).root_symm a b
  simp only [shear, der, Box.der, pd_congr _ e]

lemma shear_trace :
    shear 0 0 p B x + shear 1 1 p B x = der 1 (S 0 0 + S 1 1) p B x := by
  have d i : DifferentiableAt ℝ (S i i p B) x :=
    ((h.smooth_rect hx).entry i i).diff le_top
  simp only [shear, der, Box.der]
  rw [show (S 0 0 + S 1 1) p B = fun y => S 0 0 p B y + S 1 1 p B y from rfl]
  simp only [pd_add _ (d 0) (d 1), smul_add, Finset.sum_add_distrib]

end Ready

lemma diag_gram (hp : Base p) (hx : x ∈ p.dom) (B) : diag (gram p B x) = tr p B x := by
  have e : (cut p p.host x).inv = (F₀ p x).tp.mm (F₀ p x) := by
    apply Mat.inv_eq_left_inv
    rw [Mat.mm_assoc]
    exact Mat.mm_eq_one_swap (gram_host hp hx)
  have s : diag (gram p B x) = ∑ i, gram p B x i i := by rw [Fin.sum_univ_two]; rfl
  rw [s, tr, Mat.trace, e]
  unfold gram Mat.mm Mat.tp
  tens_ring

/-! ## The short units -/

lemma unit_short (ht : p.T = 1) (j) (x) : unit p j x = 1 := by
  cases j using cases4
  · rfl
  · rfl
  · rw [unitE, ht]; rfl

section

variable (ht : p.T = 1)

lemma install_lapse (p) (B) : (install p B).lapse = lapse p B := by
  funext y
  simp [Box.lapse, Box.L, install, row, four0, four1, unit0]

lemma Ready.install_v (h : Ready p B) (hx : x ∈ p.dom) : (install p B).v x = v p B x := by
  rw [Box.v, install_lapse]
  simp [Box.L, install, row, four1, unit1, (h.lap _ hx).ne']

include ht

lemma install_fr (i j) : (fun x => (install p B).fr i x j) = row i j p B := by
  simp [install, unit_short ht]

lemma install_beta (a) : (install p B).beta a = β a p B := by
  unfold Box.beta Box.D; rw [install_fr ht, row, four0, fourE]

lemma Ready.install_shift (h : Ready p B) (hx : x ∈ p.dom) (a) :
    (install p B).shift a x = shift a p B x := by
  rw [Box.shift, h.install_v hx, install_lapse, install_beta ht]
  simp [Box.L, install, row, four1, fourE, unit_short ht, (h.lap _ hx).ne']
  ring

lemma install_gamma (a b) (x) :
    (install p B).gamma a b x = ∑ i, F p B x i a * F p B x i b := by
  have e i j : (install p B).E i x (screen j) = F p B x i j := by
    change (install p B).fr (screen i) x _ = _
    simp [install, row, fourE, unit_short ht]
  simp only [Box.gamma, e]

end

lemma congr_install {B' : Box} (he : ∀ i j, m p B i j x = m p B' i j x) (a) :
    (install p B).fr a x = (install p B').fr a x := by
  have c : cut p B x = cut p B' x := by funext i j; exact he _ _
  have b i : β i p B x = β i p B' x := by simp only [β, c, he]
  have s i : shift i p B x = shift i p B' x := by simp only [shift, c, he]
  funext i
  cases a using cases4 <;> cases i using cases4 <;>
    simp only [install, row, four0, four1, fourE, Pi.zero_apply, Pi.one_apply, Pi.add_apply,
      Pi.mul_apply, Pi.inv_apply, v, lapse, correction, F, rect, gram, he, c, b, s]

end

open scoped Dominance

open Axial Rough ER Filter Topology

open Gauge

/-! ## Unit-cost symbol operations -/

variable {G : Gauge} {k : ℕ∞}

section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {x : ℋ E} {c : ℋ (ι → ℝ)} {μ : Mask ι}
  {f g : ℋ (E → ℝ)} {w : ℋ ℝ}

lemma one_mul_sym (a : G.Sym k f x c 1 μ) (b : G.Sym k g x c w μ) :
    G.Sym k (fun y => f y * g y) x c w μ := by
  simpa only [one_mul] using a.mul b

lemma mul_one_sym (a : G.Sym k f x c w μ) (b : G.Sym k g x c 1 μ) :
    G.Sym k (fun y => f y * g y) x c w μ := by
  simpa only [mul_one] using a.mul b

lemma sqrt_sym (a : G.Sym k f x c 1 μ) (h : G.Dom (1 : ℋ ℝ) (f x)) (hp : Ev (0 < f x)) :
    G.Sym k (fun y => Real.sqrt (f y)) x c 1 μ :=
  (a.drift.sqrt h hp).mono (by dominance only [a.val, hp])

lemma inv_sym (a : G.Sym k f x c 1 μ) (h : G.Dom (1 : ℋ ℝ) (f x)) :
    G.Sym k (fun y => (f y)⁻¹) x c 1 μ := by
  simpa only [inv_one] using a.inv (by dominance) (by dominance)

lemma inv_rel (a : G.Sym k f x c (f x) μ) (h : Ev (0 < f x)) :
    G.Sym k (fun y => (f y)⁻¹) x c (f x)⁻¹ μ :=
  a.inv (by dominance) (by dominance)

variable {n : ℕ} {A B : ℋ (E → Mat n)}

lemma mm_sym (a : G.Sym k A x c 1 μ) (b : G.Sym k B x c 1 μ) :
    G.Sym k (fun y => (A y).mm (B y)) x c 1 μ := by
  simpa only [one_mul] using a.mm b

lemma det_sym (a : G.Sym k A x c 1 μ) :
    G.Sym k (fun y => (A y).det) x c 1 μ := by
  simpa only [one_pow] using a.det

lemma inverse_sym (a : G.Sym k A x c 1 μ) (h : G.Dom (1 : ℋ ℝ) (A x).det) :
    G.Sym k (fun y => (A y).inv) x c 1 μ := by
  refine a.mat_inv (by dominance) ?_
  have p : G.Dom (‖A x‖ ^ (n-1)) 1 := by
    simpa only [one_pow] using (show G.Dom ‖A x‖ 1 by dominance only [a.val]).pow (n-1)
  have e : Ev (‖(A x).inv‖ ≤ (n.factorial : ℝ) * (‖A x‖ ^ (n-1) * ‖(A x).det‖⁻¹)) := by
    evt []; exact Mat.norm_inv_le _
  dominance

end

local infixr:70 " ⋆₁ " => one_mul_sym

/-! ## Generic formulas at unit size -/

variable {P : ℋ Pack} {x : ℋ (X 4)} {c : ℋ (Fin 4 → ℝ)} {μ : Mask (Fin 4)}

structure RootCost (G : Gauge) (M : ℋ (Mat 2)) : Prop where
  spd : Ev (SPD M)
  det : G.Dom (1 : ℋ ℝ) M.det
  tau : G.Dom (1 : ℋ ℝ) (tau M)

lemma root_sym {A : ℋ (X 4 → Mat 2)} (a : G.Sym k A x c 1 μ)
    (h : RootCost G (A x)) : G.Sym k (fun y => root (A y)) x c 1 μ := by
  have p : Ev (0 < (A x).det) := h.spd.mono fun z => z.det
  have q : Ev (0 < tau (A x)) := h.spd.mono fun z => z.positive
  have d := sqrt_sym (det_sym a) h.det p
  have s := ((a.apply 0).apply 0).add ((a.apply 1).apply 1)
  have t : G.Sym k (fun y => tau (A y)) x c 1 μ := s.add (.fixed 2 ⋆₁ d)
  have m := inv_sym d (by dominance only [h.det, p]) ⋆₁ inv_sym (sqrt_sym t h.tau q)
    (by dominance only [h.tau, q])
  exact .pi fun i => .pi fun j =>
    m ⋆₁ (((s.add d) ⋆₁ .fixed (Mat.one 2 i j)).sub ((a.apply i).apply j))

variable {B : ℋ Box}

/-- Estimates and nondegeneracies for bounding the frame at unit size,
at general derivative prices and mask. Also used for coarse bounds. -/
structure Calm (G : Gauge) (P : ℋ Pack) (B : ℋ Box) (x : ℋ (X 4))
    (k : ℕ∞) (c : ℋ (Fin 4 → ℝ)) (μ : Mask (Fin 4)) : Prop where
  metric (i j) : G.Sym k (m P B i j) x c 1 μ
  baseFrame : G.Sym k (F₀ P) x c 1 μ
  gram_cost : RootCost G (gram P B x)
  cut_det : G.Dom (1 : ℋ ℝ) (cut P B x).det
  lap : G.Dom (1 : ℋ ℝ) (lapse P B x)

namespace Calm

variable (h : Calm G P B x k c μ)
include h

lemma cut_sym : G.Sym k (cut P B) x c 1 μ :=
  .pi fun _ => .pi fun _ => h.metric _ _

lemma orth : G.Sym k (F P B) x c 1 μ :=
  mm_sym (root_sym (mm_sym (mm_sym h.baseFrame h.cut_sym) h.baseFrame.tp) h.gram_cost) h.baseFrame

lemma back : G.Sym k (Fi P B) x c 1 μ := mm_sym h.cut_sym h.orth.tp

lemma cut_inv : G.Sym k (fun y => (cut P B y).inv) x c 1 μ := inverse_sym h.cut_sym h.cut_det

lemma beta (i) : G.Sym k (β i P B) x c 1 μ :=
  .neg (.sum _ fun j _ => ((h.cut_inv.apply i).apply j) ⋆₁ h.metric _ _)

lemma shift (i) : G.Sym k (shift i P B) x c 1 μ :=
  .neg (.sum _ fun j _ => ((h.cut_inv.apply i).apply j) ⋆₁ h.metric _ _)

lemma lapse_sym : G.Sym k (lapse P B) x c 1 μ :=
  .neg ((h.metric _ _).add (.sum _ fun j _ => h.beta j ⋆₁ h.metric _ _))

lemma inv_lapse : G.Sym k (fun y => (lapse P B y)⁻¹) x c 1 μ :=
  inv_sym h.lapse_sym h.lap

lemma v : G.Sym k (v P B) x c 1 μ :=
  (h.inv_lapse ⋆₁ .fixed 2⁻¹) ⋆₁
    (h.metric _ _).add (.sum _ fun j _ => h.shift j ⋆₁ h.metric _ _)

lemma rows (i j) : G.Sym k (row i j P B) x c 1 μ := by
  cases i using cases4 <;> cases j using cases4 <;>
    simp only [row, four0, four1, fourE] <;> try exact .fixed _
  · exact h.beta _
  · exact h.inv_lapse
  · exact h.inv_lapse ⋆₁ h.v
  · exact h.inv_lapse ⋆₁ (h.shift _).add (h.beta _ ⋆₁ h.v)
  · exact (h.orth.apply _).apply _

lemma cols (i j) : G.Sym k (col i j P B) x c 1 μ := by
  cases i using cases4 <;> cases j using cases4 <;>
    simp only [col, four0, four1, fourE] <;> try exact .fixed _
  · exact h.v.neg
  · exact h.lapse_sym
  · exact .neg (.sum _ fun a _ => h.shift a ⋆₁ ((h.back.apply _).apply _))
  · exact .neg (.sum _ fun a _ => h.beta a ⋆₁ ((h.back.apply _).apply _))
  · exact (h.back.apply _).apply _

end Calm

/-! ## Host at low order -/

/-- State for low host calculations. -/
structure Point (G : Gauge) (P : ℋ Pack) (x : ℋ (X 4)) : Prop where
  base : Ev (Base P)
  mem : Ev (x ∈ P.dom)
  mild : Mild G P x

namespace Point

variable (h : Point G P x)

include h

lemma ready : Ev (Ready P P.host) := h.base.mono fun hp => ready_host hp

lemma around : Ev (∀ᶠ y in 𝓝 x, y ∈ P.dom) := by
  evt [h.ready, h.mem] with hr hx
  exact hr.nhds hx

lemma germ {A : Type} {f g : ℋ (X 4 → A)}
    (e : Ev (∀ y ∈ P.dom, f y = g y)) :
    Ev (f =ᶠ[𝓝 x] g) := by
  evt [h.around, e] with hn e
  exact hn.mono fun y => e y

lemma unit_pos (i) : Ev (0 < unit P i x) := by
  evt [h.base, h.mem] with hp hx
  exact Make.unit_pos hp hx _

lemma depth_pos : Ev (0 < P.host.depth x) := by
  evt [h.ready, h.mem] with hr hx
  exact hr.depth_pos hx

local notation "low " k:arg μ:arg f:arg => (G.Sym k f x (uc P x) 1 μ)

lemma cut_one : low 25 oneU (cut P P.host) :=
  .pi fun _ => .pi fun _ => h.mild.screen _ _

lemma root_cost : RootCost G (cut P P.host x) := by
  refine ⟨?_, h.mild.cutdet, ?_⟩
  · evt [h.base, h.mem] with hp hx; exact spd_host hp hx
  · have d : Ev (0 < (cut P P.host x).det) := by
      evt [h.base, h.mem] with hp hx; exact (spd_host hp hx).det
    have a : Ev (0 < diag (cut P P.host x)) := by
      evt [h.base, h.mem] with hp hx; exact diag_host hp hx
    unfold tau delta
    dominance only [h.mild.cutdet, d, a]

lemma initial : low 25 oneU (F₀ P) := root_sym h.cut_one h.root_cost

lemma calm : Calm G P P.host x 25 (uc P x) tang where
  metric := h.mild.metric
  baseFrame := h.initial.mask oneU.ofTang
  cut_det := h.mild.cutdet
  lap := by
    have e : Ev (lapse P P.host x = -m P P.host 0 1 x) := by
      evt [h.base, h.mem] with hp hx; exact lapse_host hp hx
    dominance only [e, h.mild.lapse]
  gram_cost := by
    refine ⟨?_, ?_, ?_⟩
    · evt [h.ready, h.mem] with hr hx; exact hr.spd _ hx
    · have e : Ev ((gram P P.host x).det = 1) := by
        evt [h.base, h.mem] with hp hx; simp [gram_host hp hx, det2, Mat.one]
      dominance
    · have e : Ev (tau (gram P P.host x) = 4) := by
        evt [h.base, h.mem] with hp hx
        norm_num [tau, gram_host hp hx, delta, diag, det2, Mat.one]
      dominance

lemma face_one : low 25 oneU (F P P.host) :=
  h.initial.congr (h.germ (by evt [h.base] with hp; exact fun _ hy => F_host hp hy))

lemma back_one : low 25 oneU (Fi P P.host) := mm_sym h.cut_one h.face_one.tp

lemma rowD (i) : low 25 oneU (row 0 i P P.host) := by
  cases i using cases4
  · exact .zero
  · exact .fixed _
  · rw [row, four0, fourE]
    exact Sym.zero.congr (h.germ (by evt [h.base] with hp; exact fun _ hy => β_host hp hy _))

lemma rowE (a i) : low 25 oneU (row (screen a) i P P.host) := by
  rw [row, fourE]; cases i using cases4
  · exact .zero
  · exact .zero
  · rw [fourE]; exact (h.face_one.apply _).apply _

lemma d_depth : low 25 oneU P.host.depth :=
  (h.mild.depth.mask le_top).mono h.mild.depth_bound

lemma tensor_inv : low 25 oneU (fun y => (tensor P.host.g (P.host.y y)).inv) :=
  inverse_sym (.pi fun _ => .pi fun _ => h.mild.g _) h.mild.gdet

lemma u (i j) : low 25 oneU (CF.u i j P.host) := (h.tensor_inv.apply _).apply _

lemma frD (i) : low 25 oneU (cf (CF.fr 0 i) P P.host) :=
  (h.mild.jac_cut i 0).congr (h.germ (by
    evt [h.base] with hp; exact fun _ hy => cf_fr_D hp hy _))

lemma inv_frD : low 25 oneU ((cf (CF.fr 0 0) P P.host)⁻¹) := by
  refine inv_sym (h.frD 0) ?_
  have e : Ev (cf (CF.fr 0 0) P P.host x = P.host.J x 0 1) := by
    evt [h.base, h.mem] with hp hx; rw [cf_fr_D hp hx, J, unit1, mul_one]
  dominance only [e, h.mild.future]

lemma frE (a i) : low 25 oneU (cf (CF.fr (screen a) i) P P.host) := by
  have s j : low 25 oneU (J P P.host i (screen j)) := by
    rw [screen.eq_succ]
    exact h.mild.jac_cut _ _
  simp only [cf_fr, sum4, row, fourE, four0, four1, Pi.zero_apply, zero_mul, zero_add]
  exact .sum _ fun j _ => ((h.face_one.apply _).apply _) ⋆₁ s j

lemma outgoing (i) : low 25 oneU (Ready.outgoing i P P.host) :=
  .sub (.sum _ fun a _ => h.frE a _ ⋆₁ h.frE a _) (h.d_depth ⋆₁ h.u _ _)

lemma fr (a i) : low 25 oneU (cf (CF.fr a i) P P.host) := by
  cases a using cases4
  · exact h.frD _
  · exact (h.inv_frD ⋆₁ (h.outgoing i).sub
      (((.fixed 2⁻¹ ⋆₁ h.inv_frD) ⋆₁ h.outgoing 0) ⋆₁ h.frD i)).congr
      (h.germ (h.ready.mono fun hr _ hy => hr.cf_fr_L hy i))
  · exact h.frE _ _

/-! Host-directional derivatives with their label budgets. -/

local notation "field " k:arg μ:arg s:arg f:arg =>
  (G.Sym k ((f : Field) P P.host) x (uc P x) s μ)

variable {f : Field} {s : ℋ ℝ}

lemma grad {ν : Mask (Fin 4)} (hk : k ≤ 25) (hf : field (k+1) μ s f)
    (i) (hm : ∀ w ∈ ν, w ++ [i] ∈ μ) :
    field k ν s (partialUnit i f) :=
  ((((h.mild.unit i).mask le_top).lower hk).mul (hf.pd_mask i le_rfl hm)).mono (by
    unfold uc; dominance only)

lemma D (hf : field (k+1) μ s f)
    (hm : ∀ w ∈ μ, w ++ [1] ∈ μ) :
    field k μ s (der 0 f) :=
  ((hf.pd_mask _ le_rfl hm).mono (by simp only [uc, unit1, inv_one, mul_one]; dominance)).congr
    (h.germ (h.base.mono fun hp _ hy => der_host hp hy f))

lemma E (hk : k ≤ 25) (hf : field (k+1) μ s f)
    (hm : μ ≤ oneU)
    (ha : ∀ i, ∀ w ∈ μ, w ++ [screen i] ∈ μ) (a) :
    field k μ s (der (screen a) f) := by
  rw [der_E]
  exact .sum _ fun i _ => ((((h.face_one.apply _).apply _).mask hm).lower hk) ⋆₁
    h.grad hk hf _ (ha i)

lemma any (hk : k ≤ 25) (hf : field (k+1) oneU s f) (a) :
    field k tang s (der a f) := by
  rw [der_eq]
  exact .sum _ fun i _ => ((h.calm.rows _ _).lower hk) ⋆₁
    h.grad hk hf i (oneU.afterTang i)

lemma tangential (hk : k ≤ 25) (hf : field (k+1) tang s f)
    {a} (ha : a ≠ 1) :
    field k tang s (der a f) := by
  cases a using cases4
  · exact h.D hf (tang.afterNe one_ne_zero)
  · contradiction
  · exact h.E hk hf oneU.ofTang (fun i => tang.afterNe (screen.ne_zero i)) _

lemma first (hk : k ≤ 25) (hf : field (k+1) oneU s f)
    {a} (ha : a ≠ 1) :
    field k oneU s (der a f) := by
  cases a using cases4
  · exact h.D hf (oneU.afterNe one_ne_zero)
  · contradiction
  · exact h.E hk hf le_rfl (fun i => oneU.afterNe (screen.ne_zero i)) _

lemma log_any (hf : field 25 oneU (f P P.host x) f)
    (hp : Ev (0 < f P P.host x)) (a) :
    field 24 tang 1 (der a f * f⁻¹) :=
  ((h.any (k := 24) (by decide) hf a).mul (((inv_rel hf hp).mask oneU.ofTang).lower
    (by decide))).mono (by dominance only)

lemma log_first (hf : field 25 oneU (f P P.host x) f)
    (hp : Ev (0 < f P P.host x)) {a} (ha : a ≠ 1) :
    field 24 oneU 1 (der a f * f⁻¹) :=
  ((h.first (by decide) hf ha).mul ((inv_rel hf hp).lower (by decide))).mono (by dominance only)

lemma good_row {a} (ha : a ≠ 1) (i) : field 25 oneU 1 (row a i) := by
  cases a using cases4
  · exact h.rowD _
  · contradiction
  · exact h.rowE _ _

lemma length_ok (i) : field 25 oneU (length i P P.host x) (length i) :=
  (h.mild.unit i).mask le_top

lemma change_any {a b} (hab : a ≠ 1 ∨ b ≠ 1) (i) :
    field 24 tang 1 (changeRow a b i) := by
  have z := h.log_any (h.length_ok i) (h.unit_pos i) a
  refine Sym.add ?_ (z ⋆₁ ((h.calm.rows b i).lower (by decide)))
  rcases hab with ha | hb
  · exact h.tangential (f := row b i) (by decide) (h.calm.rows b i) ha
  · exact h.any (by decide) (h.good_row hb i) _

lemma change_first {a b} (ha : a ≠ 1) (hb : b ≠ 1) (i) :
    field 24 oneU 1 (changeRow a b i) :=
  (h.first (by decide) (h.good_row hb i) ha).add
    (h.log_first (h.length_ok i) (h.unit_pos i) ha ⋆₁ ((h.good_row hb i).lower (by decide)))

lemma bracket {a b} (hab : a ≠ 1 ∨ b ≠ 1) (c) :
    field 24 tang 1 (cf (CF.br a b c)) := by
  refine Sym.congr ?_ (h.germ (h.ready.mono fun hr _ hy => hr.br hy a b c))
  exact .sum _ fun i _ => ((h.calm.cols i c).lower (by decide)) ⋆₁
    (h.change_any hab i).sub (h.change_any hab.symm i)

lemma bracket_DE (a b) :
    field 24 oneU 1 (cf (CF.br 0 (screen a) (screen b))) := by
  refine Sym.congr ?_ (h.germ (h.ready.mono fun hr _ hy => hr.br_DE hy a b))
  exact .sum _ fun i _ => (((h.back_one.apply i).apply b).lower (by decide)) ⋆₁
    (h.change_first zero_ne_one (screen.ne_one a) _).sub
      (h.change_first (screen.ne_one a) zero_ne_one _)

/-! The low host induction -/

def mask : Axial.Flag → Mask (Fin 4)
  | .d => oneU
  | _ => tang

lemma logdepth : field 25 oneU (P.host.depth x) (cf Box.depth) := h.mild.depth.mask le_top

local notation "bounds " k:arg r:arg f:arg => (G.Sym k (cf f P P.host) x (uc P x) 1 (mask r))

lemma mark {r f} (hf : Mark r f) : bounds 24 r f := by
  cases hf with
  | g i => exact (h.mild.g i).lower (by decide)
  | u i j => exact (h.u i j).lower (by decide)
  | aux i => exact (h.mild.aux i).lower (by decide)
  | dg i j =>
    exact (((h.mild.dg i j).mask oneU.ofTang).lower (by decide)).congr
      (h.germ (h.ready.mono fun hr _ hy => hr.cf_dg hy i j))
  | daux i j =>
    exact ((h.mild.daux i j).lower (by decide)).congr
      (h.germ (h.ready.mono fun hr _ hy => hr.cf_daux hy i j))
  | depth => exact h.d_depth.lower (by decide)
  | dlogD => exact h.log_first h.logdepth h.depth_pos zero_ne_one
  | dlogL | dlogE => exact h.log_any h.logdepth h.depth_pos _
  | fr a i => exact (h.fr _ _).lower (by decide)
  | DL_D | DL_E => exact h.bracket (.inl zero_ne_one) _
  | DL_L =>
    exact h.mild.kappa.neg.congr (h.germ (h.base.mono fun hp _ hy => κ_eq hp hy))
  | DE_E a b => exact h.bracket_DE a b
  | LE_D | LE_L | LE_E | EE_E => exact h.bracket (.inr (screen.ne_one _)) _
  | LE_skew =>
    exact (h.bracket (.inr (screen.ne_one _)) _).sub (h.bracket (.inr (screen.ne_one _)) _)
  | LE_trace =>
    rw [Fin.sum_univ_two]
    exact (h.bracket (.inr (screen.ne_one _)) _).add (h.bracket (.inr (screen.ne_one _)) _)

omit h in
lemma mask_oneU (r) : mask r ≤ oneU := by
  cases r
  · exact le_rfl
  all_goals exact oneU.ofTang

omit h in
lemma mask_mono {r t} (h : r ≤ t) : mask t ≤ mask r := by
  cases r
  · exact mask_oneU _
  all_goals
    cases t
    · exact absurd h (by decide)
    all_goals exact le_rfl

lemma derivative {r t a f} (ha : Axial.Flag.Der r a t) (hk : k ≤ 25) (hf : bounds (k+1) r f) :
    bounds k t (CF.der a f) := by
  change field k (mask t) 1 (der a (cf f))
  cases ha with
  | D =>
    exact h.D hf
      (by cases r; exact oneU.afterNe one_ne_zero; all_goals exact tang.afterNe one_ne_zero)
  | L | Ed => exact h.any hk hf _
  | Eb | EB => exact h.tangential hk hf (screen.ne_one _)

/-- Low estimates for all tagged coefficients on host (with one
label allowed for flag d). -/
lemma tagged {n j : ℕ} {r f} (hf : Tagged n r f) (hj : j + n ≤ 24) :
    bounds j r f := by
  induction hf generalizing j with
  | rat => exact .fixed _
  | mark h₁ => exact (h.mark h₁).lower (by exact_mod_cast (show j ≤ 24 by omega))
  | add _ _ ih kh => exact (ih hj).add (kh hj)
  | mul _ _ ih kh => exact ((ih hj).mask (mask_oneU _)) ⋆₁ kh hj
  | mulB _ _ ih kh => exact ih hj ⋆₁ kh hj
  | der ha _ ih =>
    refine h.derivative ha (by exact_mod_cast (show j ≤ 25 by omega)) ?_
    exact_mod_cast ih (j := j+1) (by omega)
  | mono _ hn h₁ ih => exact (ih (by omega)).mask (mask_mono h₁)
  | congr _ e ih =>
    exact (ih hj).congr (h.germ (h.ready.mono fun hr _ hy => (e _ hr.valid (hr.mem hy)).symm))

omit h in
lemma tang_mask (r) : tang ≤ mask r := by
  cases r
  · exact oneU.ofTang
  all_goals exact le_rfl

/-! The small-shift observation -/

omit h in
lemma short_cost {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℋ (X 4 → W)}
    (ht : Ev (P.T = 1))
    (a : G.Sym k g x (uc P x) s μ) : G.Sym k g x 1 s μ := by
  apply a.cost
  intro i
  have e : Ev (uc P x i = 1) := by evt [ht] with ht; simp [uc, unit_short ht]
  simp only [Pi.one_apply]; dominance

lemma shift_est (ht : Ev (P.T = 1))
    (h₀ : G.Sym 4 (m P P.host 0 0) x 1 s tang)
    (h₁ : ∀ i, G.Sym 4 (m P P.host 0 (screen i)) x 1 s tang) :
    G.Sym 4 (install P P.host).lapse x 1 1 tang ∧
    G.Sym 4 (install P P.host).lapse⁻¹ x 1 1 tang ∧
    (∀ i j, G.Sym 4 ((install P P.host).gamma i j) x 1 1 tang) ∧
    (∀ i, G.Sym 4 ((install P P.host).shift i) x 1 s tang) ∧
    G.Sym 4 (install P P.host).v x 1 s tang := by
  simp only [install_lapse]
  have l : (4 : ℕ∞) ≤ 25 := by decide
  have inv := short_cost ht (h.calm.inv_lapse.lower l)
  refine ⟨short_cost ht (h.calm.lapse_sym.lower l), inv, ?_, ?_, ?_⟩
  · intro i j
    have a := short_cost ht (h.calm.orth.lower l)
    exact (Sym.sum Finset.univ fun k _ => ((a.apply k).apply i) ⋆₁ ((a.apply k).apply j)).congr
      (h.germ (ht.mono fun ht _ _ => install_gamma ht i j _))
  · intro i
    have a := short_cost ht (h.calm.cut_inv.lower l)
    have d : G.Sym 4 (shift i P P.host) x 1 s tang :=
      .neg (.sum _ fun j _ => ((a.apply i).apply j) ⋆₁ h₁ j)
    exact d.congr (h.germ (by
      evt [h.ready, ht] with hr ht
      exact fun _ hy => hr.install_shift ht hy i))
  · have d : G.Sym 4 (v P P.host) x 1 s tang :=
      (inv ⋆₁ .fixed 2⁻¹) ⋆₁ h₀.add (.sum _ fun j _ =>
        short_cost ht ((h.calm.shift j).lower l) ⋆₁ h₁ j)
    exact d.congr (h.germ (h.ready.mono fun hr _ hy => hr.install_v hy))

end Point

/-! ## Screen ellipticity in short units -/

lemma elliptic (hr : Ev (Ready P B)) (ht : Ev (P.T = 1))
    (ha : ∀ x : ℋ (X 4), Ev (x ∈ P.dom) → G.Dom (Fi P B x) 1) :
    Elliptic G (install P B) := by
  obtain ⟨c, hc, h⟩ := Dom.uniform (x := Fi P B) (p := (· ∈ P.dom)) (a := fun _ => 1) ha
  refine ⟨(2*c)^2, by dominance, ?_⟩
  evt [hr, ht, h] with hr ht h
  have pos : 0 < c := lt_of_lt_of_le one_pos h.1
  refine ⟨by positivity, fun x hx v => ?_⟩
  have hx : x ∈ P.dom := hr.same ▸ (show x ∈ B.dom from hx)
  let y := (F P B x).mv v
  have e : ∑ i, ∑ j, (install P B).gamma i j x * v i * v j = ∑ i, y i ^ 2 := by
    simp only [install_gamma ht, y, Mat.mv]; tens_ring
  rw [e]
  have d : ‖v‖ ≤ (2*c) * ‖y‖ := calc
    _ = ‖(Fi P B x).mv y‖ := by
      dsimp only [y]
      rw [← Mat.mm_mv, Mat.mm_eq_one_swap (hr.F_Fi hx), Mat.one_mv]
    _ ≤ _ := (Mat.norm_mv_le _ _).trans (by
      push_cast
      rw [← mul_assoc]
      gcongr
      simpa using h.2 x hx)
  apply (pow_le_pow_left₀ (norm_nonneg _) d 2).trans
  rw [mul_pow]
  gcongr
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity), pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (by positivity), Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)

lemma elliptic_host (hb : Ev (Base P)) (ht : Ev (P.T = 1))
    (ha : ∀ y : ℋ (X 4), Ev (y ∈ P.dom) → Mild G P y) :
    Elliptic G (install P P.host) :=
  elliptic (hb.mono fun h => ready_host h) ht fun y hy =>
    (Point.back_one ⟨hb, hy, ha y hy⟩).val

/-! ## Finite low tests as one charge -/

abbrev Test := Gauge → (ℋ Pack) → (ℋ (X 4)) → Prop

/-- Whether a test (like `Mild`) is equivalent to boundedness
of some one pointwise real function. -/
def Billed (t : Test) :=
  ∃ f : Pack → X 4 → ℝ, ∀ {G} {P : ℋ Pack} {x : ℋ (X 4)}, Ev (Base P) → Ev (x ∈ P.dom) →
    (t G P x ↔ G.Dom (f P x) 1)

namespace Billed

lemma congr {t u} (a : Billed t)
    (e : ∀ {G} {P : ℋ Pack} {x : ℋ (X 4)},
      Ev (Base P) → Ev (x ∈ P.dom) → (u G P x ↔ t G P x)) : Billed u :=
  let ⟨f, h⟩ := a
  ⟨f, fun hp hx => (e hp hx).trans (h hp hx)⟩

lemma and {t u} (a : Billed t) (b : Billed u) :
    Billed (fun G P x => t G P x ∧ u G P x) := by
  obtain ⟨f, h⟩ := a
  obtain ⟨g, z⟩ := b
  refine ⟨fun p x => |f p x|+|g p x|, fun hp hx => ?_⟩
  dsimp only
  rw [h hp hx, z hp hx]
  exact ⟨fun ⟨_, _⟩ => by dominance, fun _ => ⟨by dominance, by dominance⟩⟩

lemma all {ι : Type} [Finite ι] {t : ι → Test} (a : ∀ i, Billed (t i)) :
    Billed (fun G P x => ∀ i, t i G P x) := by
  let := Fintype.ofFinite ι
  choose f h using a
  refine ⟨fun p x => ‖fun i => f i p x‖, fun {G P x} hp hx => ⟨fun z => ?_, fun z i => ?_⟩⟩
  · exact (Dom.pi (y := fun i => f i P x) fun i => (h i hp hx).mp (z i)).norm
  · have e : Ev (‖f i P x‖ ≤ ‖fun j => f j P x‖) := by
      evt []; exact norm_le_pi_norm (fun j => f j P x) i
    exact (h i hp hx).mpr (by dominance)

lemma dom (f g : Pack → X 4 → ℝ)
    (hg : ∀ {p x}, Base p → x ∈ p.dom → g p x ≠ 0) :
    Billed (fun G P x => G.Dom (f P x) (g P x)) := by
  refine ⟨fun p x => f p x / g p x, fun {G P x} hp hx => ?_⟩
  have e : Ev (g P x ≠ 0) := by evt [hp, hx] with hp hx; exact hg hp hx
  dsimp only
  constructor <;> intro <;> dominance

lemma symbol_rel (n : ℕ) (μ : Mask (Fin 4)) (f g : Pack → X 4 → ℝ)
    (hf : ∀ {p x}, Ready p p.host → x ∈ p.dom → CAt ⊤ (f p) x)
    (hg : ∀ {p x}, Base p → x ∈ p.dom → 0 < g p x) :
    Billed (fun G P x => G.Sym n (f P) x (uc P x) (g P x) μ) := by
  let W := {w : List (Fin 4) | (w.length : ℕ∞) ≤ n ∧ w ∈ μ}
  have : Finite W := Set.finite_coe_iff.mpr
    ((List.finite_length_le _ n).subset fun _ hw => show _ ≤ n by exact_mod_cast hw.1)
  refine congr (all fun w : W =>
    dom (fun p x => pds w.val (f p) x) (fun p x => g p x * (w.val.map (uc p x)).prod) ?_) ?_
  · intro p x hp hx
    refine mul_ne_zero (hg hp hx).ne' (List.prod_pos ?_).ne'
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact inv_pos.mpr (unit_pos hp hx i)
  · intro G P x hp hx
    dsimp only
    exact ⟨fun a w => a.bound _ w.property.1 w.property.2, fun a =>
      ⟨.of_ev (by
        evt [hp, hx] with hp hx
        exact (hf (ready_host hp) hx).lower le_top), fun w hw hw' => a ⟨w, hw, hw'⟩⟩⟩

lemma symbol (n : ℕ) (μ : Mask (Fin 4)) (f : Pack → X 4 → ℝ)
    (hf : ∀ {p x}, Ready p p.host → x ∈ p.dom → CAt ⊤ (f p) x) :
    Billed (fun G P x => G.Sym n (f P) x (uc P x) 1 μ) :=
  symbol_rel n μ f (fun _ _ => 1) hf fun _ _ => one_pos

lemma lower (f : Pack → X 4 → ℝ)
    (hf : ∀ {p x}, Ready p p.host → x ∈ p.dom → f p x ≠ 0) :
    Billed (fun G P x => G.Dom (1 : ℋ ℝ) (f P x)) :=
  dom (fun _ _ => 1) f fun hp hx => hf (ready_host hp) hx

local infixr:35 " ++ₜ " => and

lemma all_mild : Billed Mild := by
  refine congr (
    (all fun i => symbol 25 oneU (fun p => CF.g i p.host) fun h hx =>
      CAt.pi_iff.mp ((h.smooth_g hx).comp _ (h.smooth_y hx)) i) ++ₜ
    (all fun i => symbol 25 oneU (fun p => CF.aux i p.host) fun h hx =>
      CAt.pi_iff.mp ((h.smooth_a hx).comp _ (h.smooth_y hx)) i) ++ₜ
    (all fun a => all fun i => symbol 25 oneU (fun p => dg a i p.host) fun h hx =>
      CAt.pi_iff.mp (((h.smooth_g hx).pd a le_top).comp _ (h.smooth_y hx)) i) ++ₜ
    (all fun a => all fun i => symbol 25 oneU (fun p => daux a i p.host) fun h hx =>
      CAt.pi_iff.mp (((h.smooth_a hx).pd a le_top).comp _ (h.smooth_y hx)) i) ++ₜ
    lower (fun p x => (tensor p.host.g (p.host.y x)).det)
      (fun h hx => h.bare.det_g _ (h.patch hx)) ++ₜ
    lower (fun p => CF.u 0 0 p.host) (fun h hx => (h.bare.temporal _ (h.patch hx)).ne) ++ₜ
    symbol_rel 25 ⊤ (fun p => p.host.depth) (fun p => p.host.depth)
      (fun h hx => h.smooth_depth hx) (fun hp hx => (ready_host hp).depth_pos hx) ++ₜ
    dom (fun p => p.host.depth) (fun _ _ => 1) (fun _ _ => one_ne_zero) ++ₜ
    (all fun i => symbol_rel 25 ⊤ (fun p => unit p i) (fun p => unit p i)
      (fun h hx => smooth_unit h.base hx i) (fun hp hx => unit_pos hp hx i)) ++ₜ
    (all fun i => all fun j => symbol 25 tang (fun p => m p p.host i j)
      fun h hx => h.smooth_m hx _ _) ++ₜ
    (all fun i => all fun j => symbol 25 oneU (fun p => m p p.host (screen i) (screen j))
      fun h hx => h.smooth_m hx _ _) ++ₜ
    symbol 24 oneU κ (fun h hx => ((h.smooth_m hx 0 1).pd 1 le_top).div
      (h.smooth_m hx 0 1) (h.base.flat _ hx).1.ne) ++ₜ
    (all fun i => all fun j => symbol 25 tang (fun p => J p p.host i j)
      fun h hx => h.smooth_J_unit hx _ _) ++ₜ
    (all fun i => all fun j : Fin 3 => symbol 25 oneU (fun p => J p p.host i j.succ)
      fun h hx => h.smooth_J_unit hx _ _) ++ₜ
    lower (fun p => m p p.host 0 1) (fun h hx => (h.base.flat _ hx).1.ne) ++ₜ
    lower (fun p x => (cut p p.host x).det) (fun h hx => h.cutdet _ hx) ++ₜ
    lower (fun p x => p.host.J x 0 1) (fun h hx => (h.base.flat _ hx).2.2.2.2.ne')
    ) ?_
  intro G P x _ _
  dsimp only
  constructor <;>
    rintro ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q⟩ <;>
    exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q⟩

end Billed

def charge := Billed.all_mild.choose

lemma mild_iff (hb : Ev (Base P)) (hx : Ev (x ∈ P.dom)) :
    Mild G P x ↔ G.Dom (charge P x) 1 :=
  @Exists.choose_spec _ _ Billed.all_mild G @P @x hb hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.Make
