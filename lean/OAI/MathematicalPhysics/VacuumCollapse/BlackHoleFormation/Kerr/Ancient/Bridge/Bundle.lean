module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Bridge.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Ang.Angle
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Domain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Geometry for the Cartesian–angular bridge

See `Ancient.Bridge` for context and notation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Bridge

open scoped Extensions.Matrix

set_option autoImplicit false

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff ComplexConjugate
sb_fix_matrix

noncomputable section

@[expose] public section
open SmoothBranching
open scoped SmoothBranching.TensorRing.Gen

/-!
## Calculating with lifted fields

Small helpers for component calculations with `Ang.op` and
spin-weighted functions.
-/

section
open Ang

variable [Strip]

/-- A directional derivative at a point (always used on C¹ functions). -/
structure Der (i : Option Dir) (y : Point) (f : Y) (df : ℂ) : Prop where
  reg : Ck 1 f
  eq : op i f y = df

/-- A spin field with regularity. -/
structure Harm (k : ℕ∞ω) (s : ℤ) (f : Y) : Prop where
  reg : Ck k f
  reg1 : Ck 1 f
  spin : Spin s f

variable {i : Option Dir} {y : Point} {f g : Y} {df dg : ℂ} {k l : ℕ∞ω} {s t : ℤ}

namespace Der

lemma here (i : Option Dir) (y : Point) (h : Ck 1 f) : Der i y f (op i f y) := ⟨h, rfl⟩

lemma const (i : Option Dir) (y : Point) (c : ℂ) : Der i y (fun _ => c) 0 :=
  ⟨cm_const, by rw [op_const]; rfl⟩

lemma add (hf : Der i y f df) (hg : Der i y g dg) : Der i y (fun y => f y + g y) (df + dg) :=
  show Der _ _ (f + g) _ from
  ⟨hf.reg.add hg.reg, by rw [map_add, Pi.add_apply, hf.eq, hg.eq]⟩

lemma mul (hf : Der i y f df) (hg : Der i y g dg) :
    Der i y (fun y => f y * g y) (df * g y + f y * dg) :=
  show Der _ _ (f * g) _ from
  ⟨hf.reg.mul hg.reg, by rw [op_mul i hf.reg hg.reg, Pi.add_apply, Pi.mul_apply, Pi.mul_apply,
    hf.eq, hg.eq]⟩

lemma congr (hf : Der i y f df) (h : df = dg) : Der i y f dg := h ▸ hf

lemma mul_const (hf : Der i y f df) (c : ℂ) : Der i y (fun z => f z * c) (df * c) :=
  (hf.mul (const i y c)).congr (by tensor_ring)

lemma sum {ι : Type} [Fintype ι] {f : ι → Y} {df : ι → ℂ}
    (h : ∀ a, Der i y (f a) (df a)) :
    Der i y (fun z => ∑ a, f a z) (∑ a, df a) := by
  refine ⟨Cm.sum fun a _ => (h a).reg, ?_⟩
  rw [← Finset.sum_fn, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun a _ => (h a).eq)

end Der

namespace Harm

lemma of_le (hf : Harm k s f) (h : l ≤ k) : Harm l s f :=
  ⟨hf.reg.of_le h, hf.reg1, hf.spin⟩

lemma weight (hf : Harm k s f) (h : s = t) : Harm k t f := h ▸ hf

lemma vert (hf : Harm k s f) (y : Point) :
    op none f y = (-Complex.I * s) * f y := by rw [hf.spin.vert]; rfl

lemma deriv (hf : Harm k s f) (y : Point) :
    Der none y f ((-Complex.I * s) * f y) := ⟨hf.reg1, hf.vert y⟩

lemma const (c : ℂ) : Harm k 0 (fun _ => c) :=
  ⟨cm_const, cm_const, fun _ _ => rfl, by rw [op_const]; simp⟩

lemma zero : Harm k s (fun _ => 0) :=
  ⟨cm_const, cm_const, fun _ _ => rfl, by rw [op_const]; exact (smul_zero _).symm⟩

lemma add (hf : Harm k s f) (hg : Harm k s g) : Harm k s (fun y => f y + g y) := by
  refine ⟨hf.reg.add hg.reg, hf.reg1.add hg.reg1,
    fun c q => by rw [hf.spin.even, hg.spin.even], ?_⟩
  funext y
  rw [((hf.deriv y).add (hg.deriv y)).eq, Pi.smul_apply, smul_eq_mul, mul_add]

lemma neg (hf : Harm k s f) : Harm k s (fun y => -f y) := by
  refine ⟨hf.reg.neg, hf.reg1.neg, fun c q => by rw [hf.spin.even], ?_⟩
  change op none (-f) = _ • (-f)
  rw [map_neg, hf.spin.vert, smul_neg]

lemma mul (hf : Harm k s f) (hg : Harm k t g) :
    Harm k (s+t) (fun y => f y * g y) := by
  refine ⟨hf.reg.mul hg.reg, hf.reg1.mul hg.reg1,
    fun c q => by rw [hf.spin.even, hg.spin.even], ?_⟩
  funext y
  rw [((hf.deriv y).mul (hg.deriv y)).eq, Pi.smul_apply, smul_eq_mul, Int.cast_add]
  tensor_ring!

lemma mul_left (hf : Harm k 0 f) (hg : Harm k s g) : Harm k s (fun y => f y * g y) :=
  (hf.mul hg).weight (zero_add _)

lemma mul_right (hf : Harm k s f) (hg : Harm k 0 g) : Harm k s (fun y => f y * g y) :=
  (hf.mul hg).weight (add_zero _)

lemma sum {ι : Type} [Fintype ι] {f : ι → Y} (h : ∀ a, Harm k s (f a)) :
    Harm k s (fun y => ∑ a, f a y) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert a _ ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

lemma base {g : Base → ℂ} (hg : Regular ∞ g) :
    Harm ∞ 0 (fun y => g y.1) :=
  let reg := hg.comp fst_cd
  ⟨reg, reg.of_le (by decide), fun _ _ => rfl, by rw [op_base]; simp⟩

lemma realBase {g : Scalar} (hg : Regular ∞ g) :
    Harm ∞ 0 (fun y => (g y.1 : ℂ)) :=
  base (hg.postcomp Complex.ofRealCLM.contDiff)

end Harm

end

/-!
## Horizontal derivatives of the coordinate functions

To push frame fields forward we just differentiate four particular
functions. We package the bracket calculation required on them
in `Horizontal`. This file treats time/radius and angular functions;
Cartesian coordinates follow by products.
-/

section
open SmoothBranching.CEFE Dir Bi Slot

open Ang hiding n
variable [Strip]

/-- Scalar and first derivatives; real, spin, bracket. -/
structure Horizontal (f : Y) (df : Dir → Y) : Prop where
  reg : Harm ∞ 0 f
  real : ∀ y, conj (f y) = f y
  op : ∀ i, Ang.op (some i) f = df i
  dreg : ∀ i, Harm ∞ i.spin (df i)
  dreal : ∀ i y, conj (df i y) = df i.mirror y
  bracket : ∀ i j y, Ang.op (some i) (df j) y - Ang.op (some j) (df i) y =
    ∑ k, br (x y.1) i j k * df k y

variable {f g : Y} {df dg : Dir → Y}

lemma Horizontal.deriv (hf : Horizontal f df) (i : Dir) (y : Point) :
    Der (some i) y f (df i y) := ⟨hf.reg.reg1, congrFun (hf.op i) y⟩

lemma Horizontal.mul (hf : Horizontal f df) (hg : Horizontal g dg) :
    Horizontal (fun y => f y * g y) (fun i y => df i y * g y + f y * dg i y) := by
  refine ⟨hf.reg.mul hg.reg, ?_, ?_, ?_, ?_, ?_⟩
  · intro y; rw [map_mul, hf.real, hg.real]
  · intro i; exact funext fun y => ((hf.deriv i y).mul (hg.deriv i y)).eq
  · intro i; exact ((hf.dreg i).mul_right hg.reg).add (hf.reg.mul_left (hg.dreg i))
  · intro i y; rw [map_add, map_mul, map_mul, hf.real, hg.real, hf.dreal, hg.dreal]
  · intro i j y
    have e (i j : Dir) :=
      (((Der.here (some i) y (hf.dreg j).reg1).mul (hg.deriv i y)).add
       ((hf.deriv i y).mul (Der.here (some i) y (hg.dreg j).reg1))).eq
    rw [e, e,
      sub_eq_iff_eq_add.mp (hf.bracket i j y),
      sub_eq_iff_eq_add.mp (hg.bracket i j y)]
    tensor_ring

/-- D, N directional derivatives of functions on the strip. -/
def baseD : Dir → Scalar → Scalar
  | d => D
  | n => N
  | p | q => fun _ => 0

lemma op_realBase (g : Scalar) (i : Dir) :
    op (some i) (fun y => (g y.1 : ℂ)) = fun y => (baseD i g y.1 : ℂ) := by
  let l := Complex.ofRealCLM.toLinearMap
  refine (op_base _ (l ∘ g)).trans ?_
  cases i with
  | d => dsimp; rw [D_comp]; rfl
  | n => dsimp; rw [N_comp]; rfl
  | p | q => funext y; exact Complex.ofReal_zero.symm

lemma horizontal_base {g : Scalar} (hg : Regular ∞ g) :
    Horizontal (fun y => (g y.1 : ℂ)) (fun i y => (baseD i g y.1 : ℂ)) := by
  refine ⟨Harm.realBase hg, fun _ => Complex.conj_ofReal _, op_realBase _, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | d => exact Harm.realBase (g := D g) hg.D
    | n => exact Harm.realBase (g := N g) hg.N
    | p | q =>
      simp only [baseD, Pi.zero_apply, Complex.ofReal_zero]
      exact Harm.zero
  · intro i y; cases i <;> exact Complex.conj_ofReal _
  · intro i j y
    rw [op_realBase, op_realBase, sum_dir]
    have nd := N_D (hg.of_le (by decide))
    cases i <;> cases j <;>
      simp only [baseD, map_zero, nd, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
        Pi.zero_apply, smul_eq_mul, F_apply,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_zero,
        br, sub_self, zero_mul, add_zero] <;> tensor_ring

/-- Derivative of the angular variable. -/
def axisD (m : Fin 3) : Dir → Sky
  | d | n => 0
  | p => rt • (row m 0 + Complex.I • row m 1)
  | q => rt • (row m 0 - Complex.I • row m 1)

section
omit [Strip]

lemma cm_axisD {k : ℕ∞ω} (m : Fin 3) (i : Dir) : Cm ADS.S3 k (axisD m i) := by
  have a := cm_row (k := k) m 0
  have b := (cm_const (y := Complex.I)).smul (cm_row (k := k) m 1)
  cases i with
  | d | n => exact cm_const
  | p => exact (cm_const (y := rt)).smul (a.add b)
  | q => exact (cm_const (y := rt)).smul (a.sub b)

private lemma ez_axisD (m : Fin 3) (i : Dir) :
    ez (axisD m i) = (-Complex.I * i.spin) • axisD m i := by
  cases i with
  | d | n => simp only [axisD, map_zero, smul_zero]
  | p | q =>
    funext s
    simp only [axisD, map_smul, map_add, map_sub, frame_laws,
      Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul,
      Dir.spin, Int.cast_neg, Int.cast_one]
    tensor_ring! [Complex.I_mul_I]

private lemma pq_axisD (m : Fin 3) :
    eth (axisD m q) = bareth (axisD m p) := by
  funext s
  simp only [eth, bareth, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    axisD, map_smul, map_add, map_sub, frame_laws,
    Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
  tensor_ring

lemma conj_axisD (m : Fin 3) (i : Dir) (s : ADS.S3) :
    conj (axisD m i s) = axisD m i.mirror s := by
  have hr : conj rt = rt := by simp only [rt, map_inv₀, Complex.conj_ofReal]
  cases i <;> simp only [axisD, Dir.mirror, Pi.zero_apply, map_zero,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, row,
    map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, hr] <;> tensor_ring

end

lemma horizontal_axis (m : Fin 3) :
    Horizontal (fun y => row m 2 y.2) (fun i y => axisD m i y.2) := by
  refine ⟨⟨(cm_row _ _).comp snd_cd, (cm_row _ _).comp snd_cd, ?_, ?_⟩,
    fun _ => Complex.conj_ofReal _, ?_, ?_, fun i y => conj_axisD m i y.2, ?_⟩
  · intro _ _; simp only [row]; rw [Ang.R_neg]
  · simp only [op_ang, frame_laws, Int.cast_zero, mul_zero, zero_smul]; rfl
  · intro i
    rw [op_ang]
    cases i with
    | d | n => rfl
    | p | q =>
      simp only [eth, bareth, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.sub_apply, frame_laws, axisD]
  · intro i
    refine ⟨(cm_axisD _ _).comp snd_cd, (cm_axisD _ _).comp snd_cd, ?_, ?_⟩
    · intro c s
      cases i <;> simp only [axisD, Pi.zero_apply, Pi.smul_apply, Pi.add_apply,
        Pi.sub_apply, row] <;> rw [Ang.R_neg]
    · simp only [op_ang, ez_axisD]; rfl
  · intro i j y
    have d0 : axisD m d = 0 := rfl
    have n0 : axisD m n = 0 := rfl
    rw [op_ang _ (axisD m j), op_ang _ (axisD m i), sum_dir]
    cases i <;> cases j <;>
      simp only [br, zero_mul, d0, n0, map_zero, Pi.zero_apply, mul_zero,
        add_zero, pq_axisD, sub_self]

end

/-!
## Polar bundle and Cartesian direction coefficients

The map from the frame bundle to Cartesian coordinates. Each of its
four components is horizontal in the preceding sense; their pushforward
coefficients X thus realize the prescribed bracket.
-/

section
open SmoothBranching.CEFE Dir Bi Slot

open Ang hiding n
open scoped SmoothBranching.ADS
open SmoothBranching.ADS (S3)

lemma dot_cols (s : S3) (i j : Fin 3) :
    (R s).col i ⬝ᵥ (R s).col j = if i = j then 1 else 0 := by
  change ((R s)ᵀ * R s) i j = _
  rw [R, ADS.S3.rotate_transpose_mul, Matrix.one_apply]

lemma rad_n (s : S3) : rad (Ang.n s) = 1 := rad_eq_one.mpr (dot_cols s 2 2)

variable [Strip]

abbrev domain := dom Strip.top Strip.edge

def cart (y : Point) : V 4 := polar (t y.1) (x y.1) (Ang.n y.2)

lemma cart_time (y : Point) : cart y 0 = t y.1 := rfl

lemma x_lt_two (c : Base) : x c < 2 := (x_lt_one c).trans (by norm_num)

lemma cart_x (y : Point) : Kerr.x (cart y) = x y.1 :=
  x_polar _ (x_lt_two _) (rad_n _)

lemma cart_ang (y : Point) : ang (cart y) = Ang.n y.2 :=
  ang_polar _ (x_lt_two _) (rad_n _)

lemma cart_mem (y : Point) : cart y ∈ domain :=
  ⟨t_lt _, by rw [cart_x]; exact x_mem _⟩

lemma cart_even (c : Base) (s : S3) : cart (c, -s) = cart (c, s) := by
  dsimp only [cart]; rw [n_neg]

/-- X maps horizontal frame directions into Cartesian vectors. -/
def Xi (y : Point) : Basis := fun i => Fin.cases
  (baseD i t y.1 : ℂ)
  (fun m => (baseD i (fun c => 2 - x c) y.1 : ℂ) * row m 2 y.2 +
    ((2 - x y.1 : ℝ) : ℂ) * axisD m i y.2)

lemma horizontal_cart (a : Fin 4) :
    Horizontal (fun y => (cart y a : ℂ)) (fun i y => Xi y i a) := by
  refine Fin.cases (horizontal_base t_regular) (fun m => ?_) a
  simp only [Xi, Fin.cases_succ]
  have e (y : Point) :
      (cart y m.succ : ℂ) = ((2 - x y.1 : ℝ) : ℂ) * row m 2 y.2 := by
    rw [cart, polar, tx_succ, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rfl
  simp only [e]
  exact (horizontal_base ((Regular.const 2).sub x_regular)).mul (horizontal_axis m)

lemma reg_cart : Ck ∞ cart :=
  cm_pi.mpr fun a => (horizontal_cart a).reg.reg.postcomp Complex.reCLM.contDiff

lemma harm_Xi (i : Dir) (a : Fin 4) : Harm ∞ i.spin (fun y => Xi y i a) :=
  (horizontal_cart a).dreg i

lemma conj_Xi (y : Point) (i : Dir) (a : Fin 4) : conj (Xi y i a) = Xi y i.mirror a :=
  (horizontal_cart a).dreal _ _

def dXi (y : Point) (i : Dir) : Basis := fun j a =>
  op (some i) (fun z => Xi z j a) y

lemma der_Xi (y : Point) (i j : Dir) (a : Fin 4) :
    Der (some i) y (fun z => Xi z j a) (dXi y i j a) := ⟨(harm_Xi _ _).reg1, rfl⟩

lemma dXi_br (y : Point) (i j : Dir) (a : Fin 4) :
    dXi y i j a - dXi y j i a = ∑ k, br (x y.1) i j k * Xi y k a :=
  (horizontal_cart a).bracket i j y

lemma harm_x : Harm ∞ 0 (fun y => (x y.1 : ℂ)) :=
  Harm.realBase x_regular

lemma der_x (y : Point) (i : Dir) :
    Der (some i) y (fun z => (x z.1 : ℂ)) (-dil (x y.1) i * x y.1) := by
  apply ((horizontal_base x_regular).deriv i y).congr
  cases i <;> simp only [baseD, dil, D_x, N_x, Pi.zero_apply, Pi.neg_apply, Pi.mul_apply, F_apply]
  all_goals push_cast; tensor_ring

lemma sp_cart_eq {y z : Point} (he : x y.1 = x z.1) (hs : y.2 = z.2) :
    sp (cart y) = sp (cart z) := by simp only [cart, sp_polar, he, hs]

lemma Xi_eq {y z : Point} (he : x y.1 = x z.1) (hs : y.2 = z.2) :
    Xi y = Xi z := by
  funext i
  have et : baseD i t y.1 = baseD i t z.1 := by
    cases i <;> simp only [baseD, D_t, N_t, Pi.zero_apply, Pi.mul_apply, Pi.sub_apply,
      Pi.one_apply, Pi.neg_apply, b_apply, r_apply, F_apply, he]
  have ex : baseD i (fun c => 2 - x c) y.1 = baseD i (fun c => 2 - x c) z.1 := by
    have e : (fun c => 2 - x c) = (fun _ => 2) - x := rfl
    cases i <;> simp only [baseD, e, map_sub, D_const, N_const, Pi.zero_apply, D_x,
      N_x, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, F_apply, he]
  unfold Xi
  simp only [et, ex, he, hs]

section
variable {k : ℕ∞ω} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma ck_cart {f : V 4 → G}
    (hf : ContDiffOn ℝ k f domain) (le : k ≤ ∞) : Ck k (fun y => f (cart y)) :=
  fun y => (reg_cart.of_le le y).postcomp
    (hf.contDiffAt (isOpen_dom.mem_nhds (cart_mem y)))

private lemma chain_cart {f : V 4 → ℂ} (hf : ContDiffOn ℝ 1 f domain)
    (y : Point) (i : Option Dir) :
    op i (fun z => f (cart z)) y =
      ∑ a, op i (fun z => (cart z a : ℂ)) y * pd a f (cart y) :=
  op_comp i (reg_cart.of_le (by decide))
    (fun z => hf.contDiffAt (isOpen_dom.mem_nhds (cart_mem z))) y

lemma harm_cart {f : V 4 → ℂ} (hf : ContDiffOn ℝ k f domain)
    (lo : 1 ≤ k) (hi : k ≤ ∞) : Harm k 0 (fun y => f (cart y)) := by
  refine ⟨ck_cart hf hi, (ck_cart hf hi).of_le lo,
    fun _ _ => by rw [cart_even], ?_⟩
  funext y
  rw [chain_cart (hf.of_le lo)]
  simp only [fun a => (horizontal_cart a).reg.vert y, Int.cast_zero, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_smul, Pi.zero_apply]

lemma harm_cart_clm {f : V 4 → G} (hf : ContDiffOn ℝ k f domain)
    (lo : 1 ≤ k) (hi : k ≤ ∞) (L : G →L[ℝ] ℂ) :
    Harm k 0 (fun y => L (f (cart y))) :=
  harm_cart (L.contDiff.comp_contDiffOn hf) lo hi

lemma der_cart {f : V 4 → G} (hf : ContDiffOn ℝ 1 f domain)
    (L : G →L[ℝ] ℂ) (i : Dir) (y : Point) :
    Der (some i) y (fun z => L (f (cart z)))
      (∑ a, Xi y i a * L (pd a f (cart y))) := by
  have c := L.contDiff.comp_contDiffOn hf
  refine ⟨ck_cart c (by decide), ?_⟩
  refine (chain_cart c y (some i)).trans ?_
  have df := ((hf.contDiffAt (isOpen_dom.mem_nhds (cart_mem y))).differentiableAt
    (by decide)).hasFDerivAt
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [(horizontal_cart a).op]
  unfold pd
  rw [(L.hasFDerivAt.comp _ df).fderiv]; rfl

lemma der_cart_vec {m : ℕ} {f : V 4 → V m} (hf : ContDiffOn ℝ 1 f domain)
    (b : Fin m) (i : Dir) (y : Point) :
    Der (some i) y (fun z => (f (cart z) b : ℂ))
      (∑ a, Xi y i a * pd a f (cart y) b) :=
  der_cart hf (Complex.ofRealCLM.comp (ContinuousLinearMap.proj b)) i y

end

end

/-!
## Internal null frame on the bundle

The frame consists of the two radial null normals, boosted by
`boost` to the normalization of the EF geometry, and an angular dyad.
The components each carry the spin of their direction, just as
the direction coefficients X.
-/

section
open SmoothBranching.CEFE Dir Bi Slot

open Ang hiding n
open SmoothBranching.ADS (S3)

/-- Covectors dt and radial normal in internal Minkowski space. -/
def τ : Fin 4 → ℂ := Fin.cases 1 (fun _ => 0)

def ν (w : V 3) : Fin 4 → ℂ := Fin.cases 0 (fun i => w i)

def radialForm (w : V 3) (a b : Fin 4) : ℂ := -τ a * τ b + ν w a * ν w b

private lemma rt_sq : rt * rt = 1/2 := by
  have h : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [rt, ← mul_inv, h, one_div]

private lemma row_dot (s : S3) (i j : Fin 3) :
    ∑ m, row m i s * row m j s = if i = j then 1 else 0 := by
  have h : ∑ m, R s m i * R s m j = _ := dot_cols s i j
  unfold row
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, h]
  split <;> simp

private def coeff : Dir → Fin 3 → ℂ
  | p => row3 rt (rt * Complex.I) 0
  | q => row3 rt (-(rt * Complex.I)) 0
  | _ => row3 0 0 0

private lemma row3_0 (a b c : ℂ) : row3 a b c 0 = a := rfl
private lemma row3_1 (a b c : ℂ) : row3 a b c 1 = b := rfl
private lemma row3_2 (a b c : ℂ) : row3 a b c 2 = c := rfl
private lemma axis_sum (s : S3) (m : Fin 3) (i : Dir) :
    axisD m i s = ∑ k, coeff i k * row m k s := by
  cases i <;>
    simp only [axisD, coeff, Fin.sum_univ_three, row3_0, row3_1, row3_2,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
      zero_mul, add_zero] <;> ring

private lemma coeff_dot (i j : Dir) :
    ∑ k, coeff i k * coeff j k = η i j - radial i j := by
  cases i <;> cases j <;>
    simp only [η, radial, coeff, Fin.sum_univ_three, row3_0, row3_1, row3_2,
      zero_mul, mul_zero, add_zero, sub_self] <;>
    tensor_ring [rt_sq, Complex.I_mul_I]

lemma axis_dot (s : S3) (i j : Dir) :
    ∑ m, axisD m i s * axisD m j s = η i j - radial i j := by
  rw [← coeff_dot]
  simp only [axis_sum]
  tensor_ring [row_dot s]

lemma axis_perp (s : S3) (i : Dir) :
    ∑ m, axisD m i s * row m 2 s = 0 := by
  have c : coeff i 2 = 0 := by cases i <;> rfl
  rw [← c]
  simp only [axis_sum]
  tensor_ring [row_dot s]

variable [Strip]

def boost : Scalar := r * (1 - F*b)

def timeC : Dir → Scalar
  | d => boost
  | n => fun y => -(boost y)⁻¹ / 2
  | p | q => fun _ => 0

def radialC : Dir → Scalar
  | d => boost
  | n => fun y => (boost y)⁻¹ / 2
  | p | q => fun _ => 0

def E (y : Point) : Basis := fun i =>
  Fin.cases (timeC i y.1) (fun m => radialC i y.1 * row m 2 y.2 + axisD m i y.2)

lemma E_zero (y : Point) (i : Dir) : E y i 0 = timeC i y.1 := rfl

lemma E_succ (y : Point) (i : Dir) (m : Fin 3) :
    E y i m.succ = radialC i y.1 * row m 2 y.2 + axisD m i y.2 := Fin.cases_succ ..

lemma boost_pos (y : Base) : 0 < boost y := mul_pos (r_pos y) (space_pos y)

private lemma radialC_dot (c : Base) (i j : Dir) :
    -(timeC i c : ℂ) * timeC j c + (radialC i c : ℂ) * radialC j c = radial i j := by
  have iv := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (boost_pos c).ne')
  cases i <;> cases j <;>
    simp only [timeC, radialC, radial, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_zero] <;>
    tensor_ring [iv]

lemma conj_E (y : Point) (i : Dir) (a : Fin 4) :
    conj (E y i a) = E y i.mirror a := by
  have tc : timeC i.mirror = timeC i := by cases i <;> rfl
  have rc : radialC i.mirror = radialC i := by cases i <;> rfl
  refine Fin.cases ?_ (fun m => ?_) a
  · rw [E_zero, E_zero, tc, Complex.conj_ofReal]
  · rw [E_succ, E_succ, rc, map_add, map_mul, Complex.conj_ofReal, conj_axisD]
    simp only [row, Complex.conj_ofReal]

lemma E_frame (y : Point) : Frame (E y) where
  real := conj_E y
  dot i j := by
    rcases y with ⟨c, s⟩
    have ss (m : Fin 3) : hs m.succ = 1 := by simp only [hs, m.succ_ne_zero, ↓reduceIte]
    have rn : ∑ m, row m 2 s * row m 2 s = 1 := row_dot _ 2 2
    have xy := radialC_dot c i j
    rw [Fin.sum_univ_succ]
    simp only [ss, show hs 0 = -1 from rfl, E_zero, E_succ]
    conv_rhs =>
      rw [← sub_add_cancel (η i j) (radial i j)]
      lhs; rw [← axis_dot s]
    rw [← xy]
    tensor_ring! [rn, axis_perp s]

lemma E_radial (y : Point) (i j : Dir) :
    ∑ a, ∑ b, E y i a * radialForm (Ang.n y.2) a b * E y j b = radial i j := by
  have tc (i : Dir) : ∑ a, E y i a * τ a = (timeC i y.1 : ℂ) := by
    rw [Fin.sum_univ_succ]
    simp [τ, E_zero]
  have rc (i : Dir) :
      ∑ a, E y i a * ν (Ang.n y.2) a = (radialC i y.1 : ℂ) := by
    rcases y with ⟨c, s⟩
    have rn : ∑ m, row m 2 s * row m 2 s = 1 := row_dot _ 2 2
    rw [Fin.sum_univ_succ]
    simp only [ν, Fin.cases_zero, Fin.cases_succ, E_succ,
      show ∀ m, (Ang.n s m : ℂ) = row m 2 s from fun _ => rfl]
    tensor_ring! [rn, axis_perp s]
  rw [← radialC_dot y.1]
  unfold radialForm
  tensor_ring [tc, rc]

lemma boost_reg : Regular ∞ boost :=
  r_regular.mul (cm_const.sub (F_regular.mul (b_regular le_rfl)))

lemma harm_E (i : Dir) (a : Fin 4) : Harm ∞ i.spin (fun y => E y i a) := by
  have inv : Regular ∞ (fun y => (boost y)⁻¹) :=
    boost_reg.inv fun y => (boost_pos y).ne'
  have nz : ∀ _ : Base, (2 : ℝ) ≠ 0 := fun _ => by norm_num
  refine Fin.cases ?_ (fun m => ?_) a
  · simp only [E_zero]
    cases i with
    | d => exact Harm.realBase boost_reg
    | n => exact Harm.realBase (inv.neg.div cm_const nz)
    | p | q => simp only [timeC, Complex.ofReal_zero]; exact Harm.zero
  · have rc : Harm ∞ i.spin (fun y => (radialC i y.1 : ℂ)) := by
      cases i with
      | d => exact Harm.realBase boost_reg
      | n => exact Harm.realBase (inv.div cm_const nz)
      | p | q => simp only [radialC, Complex.ofReal_zero]; exact Harm.zero
    simp only [E_succ]
    exact (rc.mul_right (horizontal_axis m).reg).add ((horizontal_axis m).dreg i)

lemma E_eq {y z : Point} (he : x y.1 = x z.1) (hs : y.2 = z.2) : E y = E z := by
  have be : boost y.1 = boost z.1 := by
    simp only [boost, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, r_apply, F_apply, b_apply, he]
  funext i
  unfold E
  cases i <;> simp only [timeC, radialC, be, hs]

end

/-!
## Descending fields along the angular bundle

Fibers of cart are circles generated by the vertical derivative:
a field of spin zero is constant on them. Descent preserves
regularity by local sections (we construct the angular lifts by
half-turns about bisectors).
-/

section
open scoped SmoothBranching.VRing
open Ang SmoothBranching.ADS Filter
open scoped Topology

def north : S2 := ⟨Pi.single 2 1, by simp⟩

lemma orbit (q : S3) : S3.rotate q⁻¹ *ᵥ north.1 = Ang.n q := by
  simp only [north, Matrix.mulVec_single_one]
  rfl

private lemma trig (a b : ℝ) (h : a*a + b*b = 1) :
    ∃ s, Real.cos s = a ∧ Real.sin s = b := by
  let z : ℂ := ⟨a, b⟩
  have e : ‖z‖ = 1 := by
    have sq : ‖z‖^2 = 1 := by rw [← Complex.normSq_eq_norm_sq]; exact h
    nlinarith [norm_nonneg z]
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (e.symm ▸ one_ne_zero)
  refine ⟨z.arg, ?_, ?_⟩
  · rw [Complex.cos_arg nz, e, div_one]
  · rw [Complex.sin_arg, e, div_one]

private lemma fixed {q : S3} (h : S3.rotate q *ᵥ north.1 = north.1) :
    ∃ s : ℝ, q = S3.exp (s • north.1) := by
  have adj := S3.adj_pure q north.1
  rw [h, S3.adj] at adj
  have eq := congrArg (fun p => mulQ p q.1) adj
  dsimp only at eq
  rw [mulQ_assoc, S3.mulQ_inv_left, mulQ_one] at eq
  have cross := congrArg imQ eq
  simp only [mulQ_im, imQ_packQ] at cross
  have z0 : q.1 0 = 0 := by vring_mod [cross]
  have z1 : q.1 1 = 0 := by vring_mod [cross]
  have e := q.2
  rw [dotProduct, Fin.sum_univ_four] at e
  obtain ⟨s, c, d⟩ := trig (q.1 3) (q.1 2) (by vring_mod [z0, z1, e])
  refine ⟨s, Subtype.ext ?_⟩
  rw [← S3.polar_exp, S3.val_polar, c, d]
  change @Eq (V 4) q.1 _
  vring_mod [z0, z1]

lemma fiber {q r : S3} (h : Ang.n q = Ang.n r) :
    ∃ s : ℝ, q = S3.exp (s • north.1) * r := by
  have e : S3.rotate (q*r⁻¹) *ᵥ north.1 = north.1 := by
    rw [S3.rotate_mul, ← Matrix.mulVec_mulVec, orbit, ← h, ← orbit,
      Matrix.mulVec_mulVec, ← S3.rotate_mul, mul_inv_cancel, S3.rotate_one,
      Matrix.one_mulVec]
  obtain ⟨s, hs⟩ := fixed e
  exact ⟨s, by rw [← hs, inv_mul_cancel_right]⟩

lemma fiber_eq_of_vert {f : Sky} (hf : Cm S3 1 f) (hv : ez f = 0)
    {q r : S3} (h : Ang.n q = Ang.n r) :
    f q = f r := by
  rw [ez, LinearMap.smul_apply, qgrad_eq _ hf] at hv
  have hu : Qderiv 2 f = 0 := (smul_eq_zero.mp hv).resolve_left (by norm_num)
  have d (t : ℝ) : HasDerivAt (fun t => f (S3.exp (t • north.1) * r)) 0 t := by
    have a := S3.hasDerivAt_Qflow (t := t) (q := r) (i := 2) (hf _)
    rw [hu] at a
    exact a
  obtain ⟨s, rfl⟩ := fiber h
  simpa only [zero_smul, S3.exp_zero, one_mul] using
    is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s 0

lemma Harm.fiber_eq [Strip] {k : ℕ∞ω} {f : Y} (hf : Harm k 0 f)
    {y z : Point} (h : cart y = cart z) : f y = f z := by
  have base : y.1 = z.1 := by
    have et : t y.1 = t z.1 := congrFun h 0
    have ex : x y.1 = x z.1 := by rw [← cart_x, ← cart_x, h]
    exact Subtype.ext (Prod.ext et ex)
  have ax : Ang.n y.2 = Ang.n z.2 := by rw [← cart_ang, ← cart_ang, h]
  calc
    _ = sky f y.1 z.2 := by
      refine fiber_eq_of_vert (hf.reg1.sky _) ?_ ax
      funext q
      change op none f (y.1, q) = 0
      rw [hf.vert, Int.cast_zero, mul_zero, zero_mul]
    _ = f z := by rw [base]; rfl

/-! Local sections via two half-turns. -/

def halfTurn (u v : V 3) : S3 := sph.toSph (packQ (u+v) 0)

private lemma packQ_ne {v : V 3} (h : v ≠ 0) : packQ v 0 ≠ 0 := by
  intro e
  have a := congrArg imQ e
  rw [imQ_packQ] at a
  exact h a

lemma rotate_halfTurn {u v : V 3} (e : u ⬝ᵥ u = v ⬝ᵥ v) (h : u+v ≠ 0) :
    S3.rotate (halfTurn u v) *ᵥ u = v := by
  have eq : mulQ (packQ (u+v) 0) (packQ u 0) =
      mulQ (packQ v 0) (packQ (u+v) 0) := by
    rw [mulQ_mul_pure, mulQ_mul_pure, add_cross3, cross3_add,
      cross3_self, cross3_self, zero_add, add_zero, add_dotProduct, dotProduct_add, e, add_comm]
  have eq' : mulQ (halfTurn u v).1 (packQ u 0) = mulQ (packQ v 0) (halfTurn u v).1 := by
    have a : (halfTurn u v).1 = SmoothBranching.dir (packQ (u+v) 0) :=
      sph.incl_toSph (packQ_ne h)
    rw [a, SmoothBranching.dir, smul_mulQ, mulQ_smul, eq]
  rw [S3.rotate_mulVec, S3.adj, eq', mulQ_assoc, S3.mulQ_inv_right, mulQ_one, imQ_packQ]

private lemma middle (v : V 3) : ∃ w : S2, north.1 + w.1 ≠ 0 ∧ w.1 + v ≠ 0 := by
  by_cases h : north.1 + v = 0
  · have e : v = -north.1 := by rw [← add_eq_zero_iff_eq_neg, add_comm, h]
    let w : S2 := ⟨Pi.single 0 1, by simp⟩
    rw [e]
    exact ⟨w, fun h => by simpa [w, north] using congrFun h 0,
      fun h => by simpa [w, north] using congrFun h 0⟩
  · exact ⟨north, fun h => by have := congrFun h 2; norm_num [north] at this, h⟩

private lemma cd_halfTurn {u v : V 3} {k : ℕ∞ω} (h : u+v ≠ 0) :
    CdAt (SmoothBranching.flat 3) S3 k (halfTurn u) v := by
  let L : V 3 →ₗ[ℝ] V 4 :=
    { toFun := fun w => packQ w 0, map_add' := by intros; vring
      map_smul' := by intros; vring }
  have cd : ContDiffAt ℝ k (fun w => packQ (u+w) 0) v :=
    L.toContinuousLinearMap.contDiff.contDiffAt.comp _
      (contDiffAt_const.add contDiffAt_id)
  exact (sph.cdAt_toSph (packQ_ne h)).comp _ (cdAt_flat_iff.mpr cd)

variable [Strip]

lemma domain_lt_two {z : V 4} (hz : z ∈ domain) : Kerr.x z < 2 :=
  hz.2.2.trans_le (Strip.upper.trans (by norm_num))

omit [Strip] in
private lemma post {l m n : ℕ} {M : Mfd l} {N : Mfd m} {P : Mfd n} {k : ℕ∞ω}
    {f : M → N} {g : N → P} {z : M} (hf : CdAt M N k f z) (hg : Cd N P k g) :
    CdAt M P k (g ∘ f) z := CdAt.comp z hg.cdAt hf
lemma local_lift {z : V 4} (hz : z ∈ domain) (k : ℕ∞ω) :
    ∃ F : V 4 → Point, CdAt (SmoothBranching.flat 4) Ang.space k F z ∧
      ∀ᶠ y in 𝓝 z, cart (F y) = y := by
  let P := line ×ᵐ line
  let tx' : V 4 → P := fun y => (y 0, Kerr.x y)
  let B : V 4 → Base := (P.valOpen strip_open strip_nonempty).symm ∘ tx'
  have lt := domain_lt_two hz
  have cdtx : CdAt (SmoothBranching.flat 4) P k tx' z :=
    (cdAt_iff_contDiffAt (SmoothBranching.flat 4) (line ×ᵐ line)).mpr
      (((contDiff_apply ℝ ℝ (ι := Fin 4) 0).contDiffAt).prodMk (contDiffAt_x lt))
  have cdb : CdAt (SmoothBranching.flat 4) baseMfd k B z := by
    unfold B
    refine CdAt.comp _ ?_ cdtx
    exact cdAt_valOpen_symm (M := P) strip_open strip_nonempty
      (show tx' z ∈ strip from hz) ((reg_line.prod reg_line).id _)
  obtain ⟨w, hw, hn⟩ := middle (ang z)
  let Q : V 4 → S3 := fun y =>
    (halfTurn w.1 (ang y) * halfTurn north.1 w.1)⁻¹
  have cdang := contDiffAt_ang (k := k) lt
  have cdq : CdAt (SmoothBranching.flat 4) S3 k Q z := by
    have h1 := CdAt.comp z (cd_halfTurn hn) (cdAt_flat_iff.mpr cdang)
    have h2 := h1.prodMk (cdAt_const (N := S3) (y := halfTurn north.1 w.1))
    have h3 := post h2 S3.cd_mul
    have h4 := post h3 S3.cd_inv
    exact h4
  refine ⟨_, cdb.prodMk cdq, ?_⟩
  filter_upwards [isOpen_dom.mem_nhds hz,
    (continuousAt_const.add cdang.continuousAt).eventually_ne hn] with y hy hw'
  have be : (B y).1 = tx' y :=
    val_valOpen_symm (M := P) strip_open strip_nonempty (show tx' y ∈ strip from hy)
  have qe : Ang.n (Q y) = ang y := by
    rw [← orbit]
    unfold Q
    rw [inv_inv, S3.rotate_mul, ← Matrix.mulVec_mulVec,
      rotate_halfTurn ((north.2).trans w.2.symm) hw,
      rotate_halfTurn (w.2.trans (ang_dot (domain_lt_two hy)).symm) hw']
  change Kerr.polar (B y).1.1 (B y).1.2 (Ang.n (Q y)) = y
  rw [be, qe]
  exact polar_repr y

lemma cart_surj {z : V 4} (hz : z ∈ domain) : ∃ y : Point, cart y = z := by
  obtain ⟨F, _, h⟩ := local_lift hz 0
  exact ⟨F z, h.self_of_nhds⟩

theorem descent {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ∞ω} {f : Point → G} (hf : Ck k f)
    (fiber : ∀ y z, cart y = cart z → f y = f z) :
    ∃ g : V 4 → G, ContDiffOn ℝ k g domain ∧ ∀ y, g (cart y) = f y := by
  classical
  let g : V 4 → G := fun z => if h : z ∈ domain then f (cart_surj h).choose else 0
  have eq (y : Point) : g (cart y) = f y :=
    (dite_eq_left (cart_mem y)).trans (fiber _ _ (cart_surj (cart_mem y)).choose_spec)
  refine ⟨g, ?_, eq⟩
  intro z hz
  obtain ⟨F, c, h⟩ := local_lift hz k
  have diff := cmAt_flat_iff.mp (CmAt.comp z (hf _) c)
  refine (diff.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [h] with y hy
  exact (congrArg g hy.symm).trans (eq _)

end

end -- public

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Bridge
