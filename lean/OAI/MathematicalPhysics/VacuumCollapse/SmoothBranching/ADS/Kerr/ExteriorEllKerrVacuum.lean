module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr.ExteriorEllKerr
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Vacuum calculation in a frame normalised at one point

For Kerr vacuum we work in polar coordinates, off-axis. We also make a
constant linear transformation chosen to normalise the metric *at the
point of calculation*. Besides giving quite sparse Christoffels this
lets us work polynomially.

The first half performs the calculation for that pinned form of the metric
(`metric`), assuming three algebraic relations on the coefficients (`Fit`)
and knowing one scalar function's Taylor data. We check vanishing at zero
in one small proof (`vacuum_calc`). Rather than expanding directly (even
after the coordinate change) we compute on jets marked for sparsity. The
verification lemmas for this jet calculus then translate the result into
a statement about actual Ricci curvature, `ricci_zero`.

The second half connects that calculation to the metric in polar coordinates
(cf. `polarBL`, here presented via the quadratic form `line` familiar from
Boyer–Lindquist). We show how to make the coordinate change and verify the
resulting local form; this gives the exported lemma `vacuum_line`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped RealArith

section
namespace Pin
open scoped VacuumCollapse.Extensions.Matrix

/-! ### Two jets at zero

For efficient evaluation, mark coefficients we know to be zero or one, so
that the trivial terms in the Ricci calculation go away by reduction. -/

local notation "I" => Fin 4

/-- Constants of the pinned metric calculation, with
H the radial speed, Z the dimensionless angular-shift parameter. -/
structure Constants where
  A : ℝ
  B : ℝ
  F : ℝ
  H : ℝ
  L : ℝ
  Z : ℝ

structure Fit (p : Constants) : Prop where
  one : p.A * p.H = p.L - p.B
  two : p.F^2 * p.Z^2 + p.L^2 = p.B
  three : p.H^2 = 1 + p.Z^2 - 2*p.L

/-- The coefficients in our computation are functions of the numerical
parameters, except some are literally zero and some literally one.
Using functions here rather than operating at a fixed parameter isn't
mathematically significant; it makes the computation closed so reduction
benefits easily from sharing. -/
inductive S where
  | z | o | c (r : Constants → ℝ)

namespace S
def get (p : Constants) : S → ℝ
  | z => 0
  | o => 1
  | c r => r p

instance : Zero S := ⟨z⟩
instance : One S := ⟨o⟩

instance : Neg S := ⟨fun
  | z => z
  | o => c (fun _ => -1)
  | c r => c (fun p => -r p)⟩

instance : Mul S := ⟨fun
  | z, _ => z
  | o, y => y
  | .c _, z => z
  | .c r, o => c r
  | .c r, .c s => c (fun p => r p * s p)⟩

instance : Add S := ⟨fun
  | z, y => y
  | o, z => o
  | o, o => c (fun _ => 1 + 1)
  | o, c s => c (fun p => 1 + s p)
  | c r, z => c r
  | c r, o => c (fun p => r p + 1)
  | c r, c s => c (fun p => r p + s p)⟩

instance : Sub S := ⟨fun x y => x + -y⟩

end S

/-- First jet. -/
structure J where
  v : S
  d : I → S

namespace J
def const (r : S) : J := ⟨r, fun _ => 0⟩
instance : Zero J := ⟨const 0⟩
instance : Add J := ⟨fun x y => ⟨x.v + y.v, fun i => x.d i + y.d i⟩⟩
instance : Neg J := ⟨fun x => ⟨-x.v, fun i => -x.d i⟩⟩
instance : Sub J := ⟨fun x y => x + -y⟩
instance : Mul J := ⟨fun x y => ⟨x.v * y.v, fun i => x.d i * y.v + x.v * y.d i⟩⟩

def invOne (x : J) : J := ⟨1, fun i => -x.d i⟩

end J

/-- Second jet; also store the first jets of the coordinate derivatives. -/
structure J2 where
  w : J
  D : I → J

namespace J2

def const (r : S) : J2 := ⟨J.const r, fun _ => 0⟩
def c (r : Constants → ℝ) : J2 := const (.c r)

instance : Zero J2 := ⟨const 0⟩
instance : One J2 := ⟨const 1⟩
instance : Add J2 := ⟨fun x y => ⟨x.w + y.w, fun i => x.D i + y.D i⟩⟩
instance : Neg J2 := ⟨fun x => ⟨-x.w, fun i => -x.D i⟩⟩
instance : Mul J2 := ⟨fun x y => ⟨x.w * y.w, fun i => x.D i * y.w + x.w * y.D i⟩⟩

def invOne (x : J2) : J2 :=
  ⟨x.w.invOne, fun i => -(x.w.invOne * x.w.invOne * x.D i)⟩

def coord (i : I) : J2 :=
  let d := fun l => if l = i then (1 : S) else 0
  ⟨⟨0, d⟩, fun l => J.const (d l)⟩

end J2

/-! ### Ricci at a point of Minkowski value -/

def sum4 {α : Type} [Add α] (f : I → α) : α :=
  f 0 + f 1 + f 2 + f 3

def e (i : I) : S := if i = 0 then -1 else 1

abbrev Tab := I → I → J2

def cometric (g : Tab) (i j : I) : J where
  v := if i = j then e i else 0
  d l := -(e i * (g i j).w.d l * e j)

noncomputable def conn (g : Tab) (i j k : I) : J :=
  J.const (.c (fun _ => (2:ℝ)⁻¹)) * sum4 fun l =>
    cometric g i l * ((g k l).D j + (g j l).D k - (g j k).D l)

noncomputable def ric (g : Tab) (j l : I) : S :=
  let Γ := conn g
  sum4 fun i =>
    (Γ i l j).d i - (Γ i i j).d l +
    sum4 fun a =>
      (Γ i i a).v * (Γ a l j).v - (Γ i l a).v * (Γ a i j).v

/-! ### Pinned metric -/

def block {α : Type} [Zero α] (tt tz zz rr yy : α) (i j : I) : α :=
  if i = j then
    if i = 0 then tt else if i = 1 then zz else if i = 2 then rr else yy
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then tz else 0

/-- We use this formula both with real scalars and with jets. u and t encode
radial and cosine differences. D and S are ratios for Delta and sigma
relative to the pinned point; they both have value one there, making
inversion particularly simple. -/
def form {α : Type} [Zero α] [One α] [Neg α] [Mul α] [Add α]
    (c : (Constants → ℝ) → α) (inv : α → α)
    (u t : α) : I → I → α :=
  let H := c Constants.H; let Z := c Constants.Z
  let D := 1 + u * (c (fun p => 2*p.A) + u * c Constants.B)
  let C := t * (c (fun _ => 2) + t)
  let P := -(Z * C)
  let Q := u * (c (fun p => 2*p.L) + u * c (fun p => p.H * p.B))
  let S := 1 + H * Q + Z * P
  let x := 1 + Z * P; let y := H * P
  let z := Z * Q;     let w := 1 + H * Q
  let a := -(D * inv S)
  let b := (1 + C) * inv S
  block
    (a * (x * x) + b * (z * z))
    (a * (x * y) + b * (z * w))
    (a * (y * y) + b * (w * w))
    (S * inv D)
    S

def metric (p : Constants) (t : ℝ → ℝ) (q : V 4) : Mat 4 4 :=
  Matrix.of (form (· p) (·⁻¹) (q 2) (t (q 3)))

/-- Jet of `t (q 3)`, where `t(0)=0, t'(0)=-F, t''(0)=-B`. -/
def tjet : J2 where
  w := ⟨0, fun i => if i = 3 then .c (fun p => -p.F) else 0⟩
  D i := if i = 3 then
    ⟨.c (fun p => -p.F), fun j => if j = 3 then .c (fun p => -p.B) else 0⟩
  else 0

noncomputable def tab : Tab :=
  form J2.c J2.invOne (J2.coord 2) tjet

inductive Vanishes : S → Prop where
  | zero : Vanishes 0
  | coeff (r : Constants → ℝ) : (∀ p, Fit p → r p = 0) → Vanishes (.c r)

/-- Core calculation on jets. The multipliers in `rarith` reduce
against the three algebraic relations; after that it's polynomial
cancellation. -/
lemma vacuum_calc (i j : I) :
    Vanishes (ric tab i j) := by
  fin_cases i <;> fin_cases j <;>
    constructor <;> intro p hp <;>
    rarith [hp.one*p.L, hp.two, hp.two*p.Z^2, hp.two*p.H^2, hp.three*p.B]

/-! ### Verification -/

open Filter
open scoped Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {p : Constants}

namespace S
variable (p : Constants) (x y : S)

lemma get_add : get p (x + y) = get p x + get p y := by
  cases x <;> cases y <;> first | rfl | exact (zero_add _).symm | exact (add_zero _).symm

lemma get_mul : get p (x * y) = get p x * get p y := by
  cases x
  · exact (zero_mul _).symm
  · exact (one_mul _).symm
  cases y
  · exact (mul_zero _).symm
  · exact (mul_one _).symm
  · rfl

lemma get_neg : get p (-x) = -get p x := by
  cases x
  · exact neg_zero.symm
  · rfl
  · rfl

lemma get_sub : get p (x - y) = get p x - get p y :=
  (get_add ..).trans (by rw [get_neg, sub_eq_add_neg])

lemma get_sum (v : I → S) : get p (sum4 v) = ∑ i, get p (v i) := by
  simp only [sum4, get_add, Fin.sum_univ_four]

end S

lemma Vanishes.zero_get {x : S} (hx : Vanishes x) (hp : Fit p) : x.get p = 0 := by
  cases hx with
  | zero => rfl
  | coeff r hr => exact hr p hp

structure Reads (p : Constants) (x : J) (f : V 4 → ℝ) : Prop where
  diff : DifferentiableAt ℝ f 0
  value : f 0 = x.v.get p
  grad (i : I) : pd i f 0 = (x.d i).get p

structure Reads2 (p : Constants) (x : J2) (f : V 4 → ℝ) : Prop where
  first : Reads p x.w f
  near : ∀ᶠ v in 𝓝 0, DifferentiableAt ℝ f v
  next (i : I) : Reads p (x.D i) (pd i f)

variable {f g : V 4 → ℝ}

lemma pd_recip {v : V 4} (hf : DifferentiableAt ℝ f v) (hne : f v ≠ 0) (i : I) :
    pd i (fun v => (f v)⁻¹) v = -((f v)⁻¹ * (f v)⁻¹ * pd i f v) := by
  rw [pd_fun_comp (g := (·⁻¹)) (differentiableAt_inv hne) hf, fderiv_eq_smul_deriv, deriv_inv, smul_eq_mul, ← inv_pow]
  rarith

namespace Reads
variable {x y : J}

lemma const (r : S) : Reads p (J.const r) (fun _ => r.get p) :=
  ⟨differentiableAt_const _, rfl, fun _ => pd_const _⟩

lemma congr (hf : Reads p x f) (h : g =ᶠ[𝓝 0] f) : Reads p x g where
  diff := hf.diff.congr_of_eventuallyEq h
  value := h.self_of_nhds.trans hf.value
  grad i := by rw [← hf.grad i, pd, h.fderiv_eq]; rfl

lemma add (hf : Reads p x f) (hg : Reads p y g) : Reads p (x + y) (fun v => f v + g v) where
  diff := hf.diff.add hg.diff
  value := by rw [hf.value, hg.value, ← S.get_add]; rfl
  grad i := by rw [pd_fun_add hf.diff hg.diff, hf.grad, hg.grad, ← S.get_add]; rfl

lemma neg (hf : Reads p x f) : Reads p (-x) (fun v => -f v) where
  diff := hf.diff.neg
  value := by rw [hf.value, ← S.get_neg]; rfl
  grad i := by rw [pd_fun_neg, hf.grad, ← S.get_neg]; rfl

lemma sub (hf : Reads p x f) (hg : Reads p y g) : Reads p (x - y) (fun v => f v - g v) := by
  simp only [sub_eq_add_neg (G := ℝ)]
  exact hf.add hg.neg

lemma mul (hf : Reads p x f) (hg : Reads p y g) : Reads p (x * y) (fun v => f v * g v) where
  diff := hf.diff.mul hg.diff
  value := by rw [hf.value, hg.value, ← S.get_mul]; rfl
  grad i := by
    rw [pd_fun_mul hf.diff hg.diff, hf.value, hg.value, hf.grad, hg.grad,
      ← S.get_mul, ← S.get_mul, ← S.get_add]
    rfl

lemma inv (hf : Reads p x f) (h : f 0 = 1) : Reads p x.invOne (fun v => (f v)⁻¹) where
  diff := hf.diff.inv (h.symm ▸ one_ne_zero)
  value := by rw [h, inv_one]; rfl
  grad i := by
    rw [pd_recip hf.diff (h.symm ▸ one_ne_zero), h, inv_one, one_mul, one_mul,
      hf.grad, ← S.get_neg]
    rfl

lemma sum {x : I → J} {f : I → V 4 → ℝ} (h : ∀ i, Reads p (x i) (f i)) :
    Reads p (sum4 x) (fun v => ∑ i, f i v) := by
  simp only [Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

end Reads

namespace Reads2
variable {x y : J2}

lemma const (r : S) : Reads2 p (J2.const r) (fun _ => r.get p) where
  first := Reads.const r
  near := Eventually.of_forall fun _ => differentiableAt_const _
  next _ := (Reads.const 0).congr (Eventually.of_forall fun _ => pd_const _)

lemma c (r : Constants → ℝ) : Reads2 p (J2.c r) (fun _ => r p) :=
  const (.c r)

lemma zero : Reads2 p 0 (fun _ => 0) := const 0
lemma one : Reads2 p 1 (fun _ => 1) := const 1

lemma add (hf : Reads2 p x f) (hg : Reads2 p y g) :
    Reads2 p (x + y) (fun v => f v + g v) where
  first := hf.first.add hg.first
  near := hf.near.mp (hg.near.mono fun _ dg df => df.add dg)
  next i := ((hf.next i).add (hg.next i)).congr <|
    (hf.near.and hg.near).mono fun _ ⟨df,dg⟩ => pd_fun_add df dg

lemma neg (hf : Reads2 p x f) : Reads2 p (-x) (fun v => -f v) where
  first := hf.first.neg
  near := hf.near.mono fun _ df => df.neg
  next i := (hf.next i).neg.congr (Eventually.of_forall fun _ => pd_fun_neg)

lemma mul (hf : Reads2 p x f) (hg : Reads2 p y g) :
    Reads2 p (x * y) (fun v => f v * g v) where
  first := hf.first.mul hg.first
  near := (hf.near.and hg.near).mono fun _ ⟨df,dg⟩ => df.mul dg
  next i := (((hf.next i).mul hg.first).add (hf.first.mul (hg.next i))).congr <|
    (hf.near.and hg.near).mono fun _ ⟨df,dg⟩ => pd_fun_mul df dg

lemma inv (hf : Reads2 p x f) (h : (x.w.v.get p) = 1) :
    Reads2 p x.invOne (fun v => (f v)⁻¹) := by
  have h₁ := hf.first.value.trans h
  have H := hf.first.inv h₁
  have E := hf.near.and (hf.first.diff.continuousAt.eventually_ne (h₁.symm ▸ one_ne_zero))
  refine ⟨H, E.mono (fun _ he => he.1.inv he.2), fun i => ?_⟩
  exact ((H.mul H).mul (hf.next i)).neg.congr (E.mono fun _ he => pd_recip he.1 he.2 _)

lemma coord (i : I) : Reads2 p (J2.coord i) (fun v => v i) := by
  have h (v : V 4) (j : I) :
      pd j (fun y => y i) v = S.get p (if j = i then 1 else 0) := by
    simp only [pd_proj, eq_comm (a := i) (b := j)]
    split <;> rfl
  refine ⟨⟨differentiableAt_apply _ _, rfl, h 0⟩,
    Eventually.of_forall (fun _ => differentiableAt_apply _ _), fun j => ?_⟩
  exact (Reads.const _).congr (Eventually.of_forall fun _ => h _ _)

end Reads2

/-! ### From metric jets to Ricci -/

def mink (p : Constants) : Mat 4 4 := Matrix.diagonal fun i => (e i).get p

structure Data (p : Constants) (t : Tab) (g : V 4 → Mat 4 4) : Prop where
  reads (i j : I) : Reads2 p (t i j) (fun v => g v i j)
  at_zero : g 0 = mink p

namespace Data
open SmoothBranching.Extensions
open Coord

variable {t : Tab} {g : V 4 → Mat 4 4} (H : Data p t g)
include H

lemma diff_near : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ g x := by
  simp_rw [differentiableAt_matrix]
  exact eventually_all.mpr fun i => eventually_all.mpr fun j => (H.reads i j).near

lemma diff : DifferentiableAt ℝ g 0 := H.diff_near.self_of_nhds

lemma pd_reads (l i j : I) :
    Reads p ((t i j).D l) (fun x => pd l g x i j) :=
  ((H.reads i j).next l).congr <| H.diff_near.mono fun _ dg => (pd_matrix_elem dg i j).symm

lemma cometric_reads (i j : I) :
    Reads p (cometric t i j) (fun x => (g x)⁻¹ i j) := by
  have he : mink p * g 0 = 1 := by
    rw [H.at_zero, mink, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    simp only [e]
    split
    · exact (neg_mul_neg (1:ℝ) 1).trans (one_mul _)
    · exact one_mul _
  have hi : (g 0)⁻¹ = mink p := Matrix.inv_eq_left_inv he
  have hd : (g 0).det ≠ 0 := by
    intro h
    have := congrArg Matrix.det he
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  refine ⟨differentiableAt_matrix.mp (H.diff.matrix_inv hd) i j, ?_, fun l => ?_⟩
  · rw [hi]
    simp only [mink, Matrix.diagonal_apply, cometric]
    split <;> rfl
  · rw [pd_matrix_elem (H.diff.matrix_inv hd), pd_matrix_inv H.diff hd, hi,
      mink, Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      ← pd_matrix_elem H.diff, (H.reads i j).first.grad, ← S.get_mul, ← S.get_mul, ← S.get_neg]
    rfl

lemma conn_reads (i j k : I) :
    Reads p (conn t i j k) (fun x => christ g x i j k) :=
  (Reads.const (.c (fun _ => (2:ℝ)⁻¹))).mul <|
    Reads.sum fun l =>
      (H.cometric_reads i l).mul
        (((H.pd_reads j k l).add (H.pd_reads k j l)).sub (H.pd_reads l j k))

lemma chr (i j k : I) : christ g 0 i j k = (conn t i j k).v.get p :=
  (H.conn_reads i j k).value

lemma pd_chr (l i j k : I) :
    pd l (christ g) 0 i j k = ((conn t i j k).d l).get p := by
  have hd : DifferentiableAt ℝ (christ g) 0 :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j =>
      differentiableAt_pi.mpr fun k => (H.conn_reads i j k).diff
  have hd' := differentiableAt_pi.mp hd i
  rw [← pd_apply hd, ← pd_apply hd', ← pd_apply (differentiableAt_pi.mp hd' j)]
  exact (H.conn_reads i j k).grad l

lemma ricci_eq (i j : I) : ricci g 0 i j = (ric t i j).get p := by
  simp only [ricci, Matrix.of_apply, riemannUp, H.pd_chr, H.chr,
    ric, S.get_sum, S.get_add, S.get_sub, S.get_mul]

end Data

/-! ### Feeding in the pinned metric -/

structure Taylor (p : Constants) (t : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ t
  zero : t 0 = 0
  first : deriv t 0 = -p.F
  second : HasDerivAt (deriv t) (-p.B) 0

lemma pd_lat (t : ℝ → ℝ) (q : V 4) (ht : DifferentiableAt ℝ t (q 3)) (i : I) :
    pd i (fun v => t (v 3)) q = if i = 3 then deriv t (q 3) else 0 := by
  rw [pd_fun_comp ht (differentiableAt_apply _ _), pd_proj, fderiv_eq_smul_deriv]
  simp only [eq_comm (a := i) (b := 3)]
  split
  · exact one_smul _ _
  · exact zero_smul _ _

lemma t_reads {t : ℝ → ℝ} (ht : Taylor p t) :
    Reads2 p tjet (fun v => t (v 3)) := by
  have h (v : V 4) : DifferentiableAt ℝ (t ∘ (fun v => v 3)) v :=
    (ht.diff (v 3)).comp v (differentiableAt_apply _ _)
  refine ⟨⟨h 0, ht.zero, fun i => ?_⟩, Eventually.of_forall h, fun i => ?_⟩
  · rw [pd_lat _ _ (ht.diff _), Pi.zero_apply, ht.first]
    simp only [tjet]
    split <;> rfl
  · rw [show pd i (fun v => t (v 3)) =
        (fun v => if i = 3 then deriv t (v 3) else 0) from
        funext fun v => pd_lat _ v (ht.diff _) i]
    simp only [tjet]
    have h' : DifferentiableAt ℝ (deriv t) ((0 : V 4) 3) := ht.second.differentiableAt
    split
    · refine ⟨h'.comp (f := fun v : V 4 => v 3) 0 (differentiableAt_apply _ _), ht.first, fun j => ?_⟩
      rw [pd_lat _ _ h', Pi.zero_apply, ht.second.deriv]
      dsimp only
      split <;> rfl
    · exact Reads.const 0

lemma reads_block {a b c d e : J2} {f₁ f₂ f₃ f₄ f₅ : V 4 → ℝ}
    (ha : Reads2 p a f₁) (hb : Reads2 p b f₂) (hc : Reads2 p c f₃)
    (hd : Reads2 p d f₄) (he : Reads2 p e f₅) (i j : I) :
    Reads2 p (block a b c d e i j)
      (fun v => block (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v) i j) := by
  unfold block
  split_ifs <;> first | assumption | exact Reads2.zero

lemma reads_metric {t : ℝ → ℝ} (ht : Taylor p t) (i j : I) :
    Reads2 p (tab i j) (fun v => metric p t v i j) := by
  have c := Reads2.c (p := p)
  have one := Reads2.one (p := p)
  have H := c Constants.H
  have Z := c Constants.Z
  have U := Reads2.coord (p := p) 2
  have T := t_reads ht
  have D := one.add (U.mul ((c (fun r => 2*r.A)).add (U.mul (c Constants.B))))
  have C := T.mul ((c (fun _ => 2)).add T)
  have P := (Z.mul C).neg
  have Q := U.mul ((c (fun r => 2*r.L)).add (U.mul (c (fun r => r.H * r.B))))
  have x := one.add (Z.mul P)
  have y := H.mul P
  have z := Z.mul Q
  have w := one.add (H.mul Q)
  have s := w.add (Z.mul P)
  have inv := s.inv rfl
  have a := (D.mul inv).neg
  have b := (one.add C).mul inv
  have result := reads_block
    ((a.mul (x.mul x)).add (b.mul (z.mul z)))
    ((a.mul (x.mul y)).add (b.mul (z.mul w)))
    ((a.mul (y.mul y)).add (b.mul (w.mul w)))
    (s.mul (D.inv rfl)) s i j
  dsimp only [metric, Matrix.of_apply, form, tab]
  with_reducible exact result

lemma data {t : ℝ → ℝ} (ht : Taylor p t) : Data p tab (metric p t) where
  reads := reads_metric ht
  at_zero := by
    ext i j
    refine ((reads_metric ht i j).first.value).trans ?_
    simp only [mink, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> rfl

/-- Vanishing of all Ricci coefficients at the pinned point. -/
lemma ricci_zero {t : ℝ → ℝ} (hp : Fit p) (ht : Taylor p t) :
    Coord.ricci (metric p t) 0 = 0 :=
  Matrix.ext fun i j => ((data ht).ricci_eq i j).trans ((vacuum_calc i j).zero_get hp)

end Pin
end

open Ax Filter
open Real (cos sin)
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

/-! ### Polar quadratic form -/

@[expose] public section

def theta (a y : ℝ) (v : V 4) : ℝ :=
  v 0 - a * cos y ^ 2 * v 1

def psi (a r : ℝ) (v : V 4) : ℝ :=
  (r^2 + a^2) * v 1 - a * v 0

def line (a r y : ℝ) (v w : V 4) : ℝ :=
  let s := sigmaPolar a r y
  let d := delta a r;
  -(d/s) * theta a y v * theta a y w +
    (cos y ^ 2 / s) * psi a r v * psi a r w +
    (s/d) * v 2 * w 2 + s * v 3 * w 3

end

/-! ### Selecting the frame -/

namespace Pin

/-- Parameters of a pinning:
*q* is the base point in polar coordinates, *k* is the inverse square
root of sigma there. The frame freezes the two 1-forms
`H theta, k cos psi` and scales radial and angular coordinates. -/
structure Frame where
  a : ℝ
  q : V 4
  k : ℝ
  p : Constants
  kc : k ≠ 0
  cc : cos (q 3) ≠ 0
  hc : p.H ≠ 0
  sk : sigmaPolar a (q 2) (q 3) * k^2 = 1
  B : p.B = k^2
  L : p.L = q 2 * k^2
  H : delta a (q 2) * k^2 = p.H^2
  A : p.A * p.H = p.L - p.B
  Z : p.Z = a * cos (q 3) * k
  F : p.F * cos (q 3) = sin (q 3) * k

namespace Frame

lemma obtain_frame (a : ℝ) (q : V 4) (hs : 0 < sigmaPolar a (q 2) (q 3))
    (hd : 0 < delta a (q 2)) (hc : cos (q 3) ≠ 0) :
    ∃ f : Frame, f.a = a ∧ f.q = q := by
  let k := (√(sigmaPolar a (q 2) (q 3)))⁻¹
  let H := √(delta a (q 2)) * k
  let B := k^2
  let L := q 2 * k^2
  have hk := inv_ne_zero (Real.sqrt_pos_of_pos hs).ne'
  have hH : H ≠ 0 := mul_ne_zero (Real.sqrt_pos_of_pos hd).ne' hk
  let p : Constants :=
    ⟨(L-B)/H, B, sin (q 3)*k / cos (q 3), H, L, a*cos (q 3)*k⟩
  have hs' : sigmaPolar a (q 2) (q 3) * k^2 = 1 := by
    unfold k; rw [inv_pow, Real.sq_sqrt hs.le, mul_inv_cancel₀ hs.ne']
  have hd' : delta a (q 2)*k^2 = H^2 := by unfold H; rw [mul_pow, Real.sq_sqrt hd.le]
  exact ⟨⟨a,q,k,p,hk,hc,hH,hs',rfl,rfl,hd',
    div_mul_cancel₀ _ hH, rfl, div_mul_cancel₀ _ hc⟩, rfl, rfl⟩

variable (f : Frame)
local notation "C" => cos (f.q 3)
local notation "h" => f.p.H
local notation "z" => f.p.Z
local notation "r" => f.q 2
local notation "y" => f.q 3

lemma fit : Fit f.p := by
  have sk := f.sk
  unfold sigmaPolar at sk
  refine ⟨f.A, ?_, ?_⟩
  · rw [f.Z, f.L, f.B]
    have eF := congrArg (· ^ 2) f.F
    rarith [eF * (f.a^2*f.k^2), sk * (f.k^2)]
  · rw [← f.H, f.Z, f.L]
    unfold delta
    rarith [sk, Real.sin_sq_add_cos_sq y * (f.a^2*f.k^2)]

def t (v : ℝ) : ℝ := cos (y + f.k * v) / C - 1

lemma t_zero : f.t 0 = 0 := by
  rw [t, mul_zero, add_zero, div_self f.cc, sub_self]

lemma taylor : Taylor f.p f.t := by
  let Y (v : ℝ) := y + f.k * v
  have dY (v : ℝ) : HasDerivAt Y f.k v := by
    simpa only [mul_one] using (((hasDerivAt_id' v).const_mul f.k).const_add y)
  have dt (v : ℝ) : HasDerivAt f.t (-sin (Y v)*f.k / C) v :=
    (((dY v).cos).div_const _).sub_const _
  have Y0 : Y 0 = y := by unfold Y; rw [ mul_zero, add_zero]
  refine ⟨fun v => (dt v).differentiableAt, f.t_zero, ?_, ?_⟩
  · rw [(dt 0).deriv, Y0, div_eq_iff f.cc]
    rarith [f.F]
  · have ddt := ((dY 0).sin.neg.mul_const f.k).div_const C
    have eqn : -(cos (Y 0)*f.k)*f.k/C = -f.p.B := by
      rw [div_eq_iff f.cc, Y0, f.B]; rarith
    rw [funext fun v => (dt v).deriv, ← eqn]
    exact ddt

/-- Frame matrix. Azimuth increment is `k/(C*H) * (Z*dtPin + H*dzPin)`. -/
def mat : Mat 4 4 :=
  let c := f.k/(C*h) * z
  let d := f.k/(C*h) * h
  rows4
    (vec4 (h⁻¹ + f.a*C^2*c) (f.a*C^2*d) 0 0)
    (vec4 c d 0 0)
    (vec4 0 0 h 0)
    (vec4 0 0 0 f.k)

def chart (v : V 4) := f.q + (f.mat *ᵥ v)

lemma radial (v : V 4) : (f.mat *ᵥ v) 2 = h * v 2 := by
  simp [mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma angular (v : V 4) : (f.mat *ᵥ v) 3 = f.k * v 3 := by
  simp [mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma azimuth (v : V 4) : C * h * (f.mat *ᵥ v) 1 = f.k * (z * v 0 + h * v 1) := by
  simp only [mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    rows4_1, vec4_0, vec4_1, vec4_2, vec4_3]
  have e := div_mul_cancel₀ f.k (mul_ne_zero f.cc f.hc)
  rarith [e * (z * v 0 + h * v 1)]

lemma theta_zero (v : V 4) : h * theta f.a y (f.mat *ᵥ v) = v 0 := by
  simp only [theta, mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    rows4_0, rows4_1, vec4_0, vec4_1, vec4_2, vec4_3]
  rarith [mul_inv_cancel₀ f.hc * (v 0)]

lemma psi_zero (v : V 4) : f.k * C * psi f.a r (f.mat *ᵥ v) = v 1 := by
  have e := f.sk
  rw [sigmaPolar_eq] at e
  have et := f.theta_zero v
  unfold theta at et
  unfold psi
  apply mul_left_cancel₀ (mul_ne_zero f.kc f.hc)
  rarith [et * (f.a*C*f.k^2), e * (C*h*((f.mat *ᵥ v) 1)), f.azimuth v, f.Z * (v 0*f.k)]

/-! ### Off-centre metric

Notation off centre:
`ccDiff` is the relative difference for cosine squared, `D` and `s`
are ratios for Delta and sigma. The two orbit forms are related to
their values at the pinned point through `P,Q`. -/

def ccDiff (v : V 4) := f.t (v 3) * (2 + f.t (v 3))
def P (v : V 4) := -(z * f.ccDiff v)
def Q (v : V 4) := v 2 * (2*f.p.L + v 2 * (h*f.p.B))
def D (v : V 4) := 1 + v 2 * (2*f.p.A + v 2 * f.p.B)
def s (v : V 4) := 1 + h * f.Q v + z * f.P v

variable (v : V 4)
local notation "r'" => f.chart v 2
local notation "y'" => f.chart v 3

lemma cos_eq : cos (y') ^ 2 = C^2 * (1 + f.ccDiff v) := by
  have cy : y' = y + f.k * v 3 := by rw [chart, Pi.add_apply, angular]
  have ratio : cos (y') = C * (1 + f.t (v 3)) := by
    rw [cy, t]
    rarith [div_mul_cancel₀ (cos (y + f.k * v 3)) f.cc]
  rw [ratio, ccDiff]; rarith

lemma r'_eq : r' = r + h * v 2 := by rw [chart, Pi.add_apply, radial]

lemma radius_eq : ((r')^2 - (r)^2) * f.k^2 = h * f.Q v := by
  rw [Q, f.L, f.B, f.r'_eq]; rarith

lemma delta_eq : delta f.a (r') * f.k^2 = h^2 * f.D v := by
  have e₁ := f.H
  have e₂ := f.A
  rw [f.L, f.B] at e₂
  unfold delta at e₁
  rw [delta, f.r'_eq, D, f.B]
  rarith [e₁, e₂ * (h * v 2)]

lemma sigma_eq : sigmaPolar f.a (r') (y') * f.k^2 = f.s v := by
  have e₁ := f.sk
  rw [sigmaPolar_eq] at e₁
  rw [sigmaPolar_eq, f.cos_eq, s, P, f.Z]
  rarith [e₁, f.radius_eq v]

lemma theta_eq (u : V 4) :
    h * theta f.a (y') (f.mat *ᵥ u) =
      (1 + z * f.P v) * u 0 + (h * f.P v) * u 1 := by
  have e₁ := f.theta_zero u
  unfold theta at e₁
  rw [theta, f.cos_eq, P]
  rarith [e₁, f.azimuth u * (f.a*C*f.ccDiff v),
    f.Z * (f.ccDiff v * (z * u 0 + h * u 1))]

lemma psi_eq (u : V 4) :
    f.k * C * psi f.a (r') (f.mat *ᵥ u) =
      (z * f.Q v) * u 0 + (1 + h * f.Q v) * u 1 := by
  have e₁ := f.psi_zero u
  unfold psi at *
  apply mul_left_cancel₀ f.kc
  rarith [e₁ * (f.k), f.radius_eq v * (C * (f.mat *ᵥ u) 1),
    f.azimuth u * (f.Q v)]

private lemma bil_block (x₀ y₀ z₀ w₀ a b g j : ℝ) (u t : V 4) :
    bil (Matrix.of (block
      (a*(x₀*x₀)+b*(z₀*z₀))
      (a*(x₀*y₀)+b*(z₀*w₀))
      (a*(y₀*y₀)+b*(w₀*w₀)) g j)) u t =
    a * (x₀ * u 0 + y₀ * u 1) * (x₀ * t 0 + y₀ * t 1) +
    b * (z₀ * u 0 + w₀ * u 1) * (z₀ * t 0 + w₀ * t 1) +
    g * u 2 * t 2 + j * u 3 * t 3 := by
  simp [bil, Matrix.mulVec, dotProduct, Fin.sum_univ_four, block]
  rarith

lemma bil_metric (u t : V 4) :
    bil (metric f.p f.t v) u t =
    line f.a (r') (y') (f.mat *ᵥ u) (f.mat *ᵥ t) := by
  calc
    _ = (-(f.D v * (f.s v)⁻¹)) *
          ((1+z*f.P v)*u 0 + (h*f.P v)*u 1) * ((1+z*f.P v)*t 0 + (h*f.P v)*t 1) +
        ((1+f.ccDiff v) * (f.s v)⁻¹) *
          ((z*f.Q v)*u 0 + (1+h*f.Q v)*u 1) * ((z*f.Q v)*t 0 + (1+h*f.Q v)*t 1) +
        (f.s v * (f.D v)⁻¹) * u 2 * t 2 + f.s v * u 3 * t 3 :=
      bil_block (1+z*f.P v) (h*f.P v) (z*f.Q v) (1+h*f.Q v)
        (-(f.D v * (f.s v)⁻¹)) ((1+f.ccDiff v) * (f.s v)⁻¹)
        (f.s v * (f.D v)⁻¹) (f.s v) u t
    _ = _ := by
      rw [← f.theta_eq, ← f.theta_eq, ← f.psi_eq, ← f.psi_eq, line]
      have hk := pow_ne_zero 2 f.kc
      have h₁ :
          delta f.a (r') / sigmaPolar f.a (r') (y') = h^2 * f.D v / f.s v := by
        rw [← f.delta_eq, ← f.sigma_eq, mul_div_mul_right _ _ hk]
      have h₂ :
          cos (y') ^ 2 / sigmaPolar f.a (r') (y') =
            (C^2 * (1+f.ccDiff v)) * f.k^2 / f.s v := by
        rw [← f.cos_eq, ← f.sigma_eq, mul_div_mul_right _ _ hk]
      have h₃ :
          sigmaPolar f.a (r') (y') / delta f.a (r') * h^2 =
            f.s v * (f.D v)⁻¹ := by
        rw [← inv_div, h₁, inv_div, mul_comm (h^2), ← div_div,
          div_mul_cancel₀ _ (pow_ne_zero 2 f.hc), div_eq_mul_inv]
      rw [f.radial, f.radial, f.angular, f.angular, h₁, h₂]
      rarith [h₃ * (u 2 * t 2), f.sigma_eq v * (u 3 * t 3)]

lemma jac_chart : jacmat f.chart v = f.mat := by
  apply (matCL 4 4).injective
  rw [matCL_jacmat]
  exact (((matCL 4 4) f.mat).hasFDerivAt.const_add f.q).fderiv

open Coord

lemma ricci_line [CurvatureAPI] (g : V 4 → Mat 4 4) (hg : IsMetricAt 2 g f.q)
    (e : ∀ᶠ q in 𝓝 f.q, ∀ u t, bil (g q) u t = line f.a (q 2) (q 3) u t) :
    ricci g f.q = 0 := by
  have hc : ContDiffAt ℝ 3 f.chart 0 :=
    contDiffAt_const.add ((matCL 4 4) f.mat).contDiff.contDiffAt
  have c0 : f.chart 0 = f.q := by simp [chart]
  rw [← c0] at hg e ⊢
  have e' : pullback f.chart g =ᶠ[𝓝 0] metric f.p f.t := by
    filter_upwards [hc.continuousAt.eventually e] with x hx
    refine bil_ext fun u t => ?_
    rw [pullback, bil_pull, jac_chart, hx, bil_metric]
  have de : (pullback f.chart g 0).det ≠ 0 := by
    rw [e'.self_of_nhds, (data f.taylor).at_zero, mink, Matrix.det_diagonal, Fin.prod_univ_four]
    change (-1:ℝ) * 1 * 1 * 1 ≠ 0
    norm_num
  have dj : (jacmat f.chart 0).det ≠ 0 := (pull_det_ne_iff.mp de).2
  apply (pull_eq_iff dj).mp
  change pullback f.chart (ricci g) 0 = _
  rw [← hg.ricci_pullback hc dj, ricci_congr e', ricci_zero f.fit f.taylor, pull, Matrix.mul_zero,
    Matrix.zero_mul]

end Frame
end Pin

/-- Kerr vacuum at a polar coordinate point. -/
public lemma vacuum_line [CurvatureAPI] (a : ℝ) (q : V 4) (hs : 0 < sigmaPolar a (q 2) (q 3))
    (hd : 0 < delta a (q 2)) (hc : cos (q 3) ≠ 0)
    (g : V 4 → Mat 4 4) (hg : Coord.IsMetricAt 2 g q)
    (e : ∀ᶠ x in 𝓝 q, ∀ u v, bil (g x) u v = line a (x 2) (x 3) u v) :
    Coord.ricci g q = 0 := by
  obtain ⟨f,rfl,rfl⟩ := Pin.Frame.obtain_frame a q hs hd hc
  exact f.ricci_line g hg e

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr
