module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.API
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rotations.Rotation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Stationary model verification

Proof that the explicit formulas solve the Cartan equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Kerr.Model.Verify
open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.PolyFamily SmoothBranching.VRing
open SmoothBranching.CEFE
open scoped Matrix _root_.ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Point data

We need just three slots in Levi-Civita splitting:

* scale tractor parallel;
* zero torsion;
* Lorentz part of tractor curvature.

For the algebra in these checks we evaluate jets after rotating the internal
spatial coordinates to place the radial vector and spin conveniently.
First we set up point data for these calculations.
-/

open Rotations (Rotation)

/-- Scalar parameters and profile jets at a point. Spin after rotation is
`(a,0,u)`; `u` is the component along the radial vector.
`t₁` and `t₂` are the derivatives of `t=(1-s)/2`; `b₀`, `b₁`
give the profile b (not halved). -/
structure Pt where
  r : ℝ
  m : ℝ
  a : ℝ
  u : ℝ
  f₀ : ℝ
  f₁ : ℝ
  f₂ : ℝ
  b₀ : ℝ
  b₁ : ℝ
  t₀ : ℝ
  t₁ : ℝ
  t₂ : ℝ

def north : V 3 := row3 0 0 1

namespace Pt
variable (p : Pt)

def spin : V 3 := row3 p.a 0 p.u

def spinSq : ℝ := dot p.spin p.spin

def q₀ : ℝ := 1 + (p.r * p.u)^2

/-- The profile and its first two derivatives; specifically `2 f t = P`
through two derivatives. -/
structure Valid : Prop where
  det : p.f₀ * p.b₀ / 2 + p.t₀ = 1
  rel0 : 2 * (p.f₀ * p.t₀) =
    p.r ^ 2 * (1 - 2*p.m*p.r + p.spinSq*p.r^2)
  rel1 : 2 * (p.f₀ * p.t₁ + p.f₁ * p.t₀) =
    2*p.r - 6*p.m*p.r^2 + 4*p.spinSq*p.r^3
  rel2 : 2 * (p.f₀ * p.t₂ + 2*p.f₁*p.t₁ + p.f₂*p.t₀) =
    2 - 12*p.m*p.r + 12*p.spinSq*p.r^2

lemma qi : p.q₀ * p.q₀⁻¹ = 1 := mul_inv_cancel₀ (by unfold q₀; positivity)

def quad (a : V 3) : V 3 := (3 * dot north a) • north - a

def psi (W : LorAlg) : LorAlg :=
  let c := p.r * p.u
  let s := p.m * (p.q₀⁻¹)^3
  let M : LorAlg := (quad W.1, quad W.2)
  (s * (1 - 3 * c ^ 2)) • M + (s * (c ^ 3 - 3 * c)) • M.dual

end Pt

/-- Values of coordinate one-forms on a tangent vector. -/
structure Dir where
  dx : ℝ
  θ : ℝ
  i : ℝ
  j : ℝ

def Dir.dn (u : Dir) : V 3 := row3 u.i u.j 0

/-- Mixed second derivatives on a pair of tangent vectors. -/
structure Hess where
  x : ℝ
  n : V 3

/-- One tangent direction of differentiation and another for form input. -/
structure Pair where
  pt : Pt
  along : Dir
  arg : Dir
  hess : Hess

/-! ### Connecting point data with fields -/

def t (p : V 4) (r : ℝ) := (1 - s p r) / 2

section
variable {p z : V 4}

lemma ct (p : V 4) : ContDiff ℝ ∞ (t p) :=
  (contDiff_const.sub (contDiff_s p)).div_const _

lemma t_deriv (p : V 4) (r : ℝ) :
    deriv (t p) r = -deriv (s p) r / 2 := by
  have d := ((contDiff_s p).contDiffAt (x := r)).differentiableAt (by simp)
  exact ((d.hasDerivAt.const_sub 1).div_const 2).deriv

lemma cf {r : ℝ} (hp : ‖p‖ < 1/100) (hr : r ∈ band) : ContDiffAt ℝ ∞ (f p) r :=
  Family.via_joint (contDiffAt_const (c := p)) contDiffAt_id (contDiffAt_f_joint hp hr)

structure Setup (p z : V 4) where
  hp : ‖p‖ < 1/100
  hz : x z ∈ band
  R : Rotation
  pole : R.r (ang z) = north
  spin_align : R.r (spin p) 1 = 0

lemma setup (hp : ‖p‖ < 1/100) (hz : x z ∈ band) : Nonempty (Setup p z) := by
  obtain ⟨R, hn, ha⟩ := Rotation.align (ang_dot (band_lt hz)) (spin p)
  exact ⟨hp,hz,R,hn,ha⟩

namespace Setup
variable (S : Setup p z)

include S in
lemma loc : x z < 2 := band_lt S.hz

def pt : Pt where
  r := x z
  m := mass p
  a := S.R.r (spin p) 0
  u := μ p z
  f₀ := f p (x z)
  f₁ := deriv (f p) (x z)
  f₂ := deriv (deriv (f p)) (x z)
  b₀ := b p (x z)
  b₁ := deriv (b p) (x z)
  t₀ := t p (x z)
  t₁ := deriv (t p) (x z)
  t₂ := deriv (deriv (t p)) (x z)

def dir (i : Fin 4) : Dir :=
  ⟨pd i x z, θ p z (e4 i), S.R.r (pd i ang z) 0, S.R.r (pd i ang z) 1⟩

def hess (i j : Fin 4) : Hess :=
  ⟨pd i (pd j x) z, S.R.r (pd i (pd j ang) z)⟩

lemma hess_swap (i j : Fin 4) : S.hess i j = S.hess j i := by
  unfold hess
  rw [pd_comm (contDiffAt_x S.loc), pd_comm (contDiffAt_ang S.loc)]

def pair (i j : Fin 4) : Pair :=
  ⟨S.pt, S.dir i, S.dir j, S.hess i j⟩

lemma last (v : V 3) : S.R.r v 2 = ang z ⬝ᵥ v := by
  have h (a : V 3) : dot north a = a 2 := by vring
  rw [← h (S.R.r v), dot_eq, ← S.pole, S.R.dot_r]

lemma pt_spin : S.pt.spin = S.R.r (spin p) := by
  funext i
  fin_cases i
  · rfl
  · exact S.spin_align.symm
  · exact (dotProduct_comm ..).trans (S.last _).symm

lemma pt_spinSq : S.pt.spinSq = spinSq p := by
  rw [Pt.spinSq, S.pt_spin, dot_eq, S.R.dot_r]; rfl

lemma dir_dn (i : Fin 4) : (S.dir i).dn = S.R.r (pd i ang z) := by
  funext j
  fin_cases j
  · rfl
  · rfl
  · change (0:ℝ) = S.R.r (pd i ang z) 2
    simp [S.last, pd, fderiv_ang S.loc, dotProduct_sub, dotProduct_smul, ang_dot S.loc]

lemma quad_map (w : V 3) :
    Pt.quad (S.R.r w) = S.R.r (quad z w) := by
  rw [Pt.quad, ← S.pole, dot_eq, S.R.dot_r, quad, map_sub, map_smul]

set_option backward.isDefEq.respectTransparency.types false in
lemma psi_map (W : LorAlg) :
    S.pt.psi (S.R.rl W) = S.R.rl (psi p z W) := by
  simp only [Pt.psi, psi, map_add, map_smul, ← S.R.dual_r,
    psiRe, psiIm, div_eq_mul_inv, ← inv_pow]
  simp only [S.R.rl_apply, S.quad_map]
  rfl

end Setup

/-! ### Profile identities -/

variable {r : ℝ}

lemma deriv1 {g : ℝ → ℝ} (h : ContDiffAt ℝ ∞ g r) :
    HasDerivAt g (deriv g r) r :=
  (h.differentiableAt (by simp)).hasDerivAt

lemma deriv2 {g : ℝ → ℝ} (h : ContDiffAt ℝ ∞ g r) :
    HasDerivAt (deriv g) (deriv (deriv g) r) r :=
  deriv1 (h.derivWithin (by simp))

lemma step (hr : r ∈ band) {L R : ℝ → ℝ} {l m : ℝ}
    (dL : HasDerivAt L l r) (dR : HasDerivAt R m r) (h : ∀ y ∈ band, L y = R y) : l = m :=
  dL.unique (dR.congr_of_eventuallyEq ((isOpen_band.eventually_mem hr).mono h))

lemma rel0 (hp : ‖p‖ < 1/100) (hr : r ∈ band) :
    2 * (f p r * t p r) = r ^ 2 * (1 - 2*mass p*r + spinSq p*r^2) := by
  suffices 2 * (f p r * t p r) = P p r by rw [this, P, D, A]; ring
  rw [f, t]
  have h := b_pos hp hr
  field_simp
  linear_combination -profile hp r

lemma rel1 (hp : ‖p‖ < 1/100) (hr : r ∈ band) :
    2 * (f p r * deriv (t p) r + deriv (f p) r * t p r) =
    2*r - 6*mass p*r^2 + 4*spinSq p*r^3 := by
  have F := cf hp hr
  have T := (ct p).contDiffAt (x := r)
  have i := hasDerivAt_id' r
  have dl := ((deriv1 F).fun_mul (deriv1 T)).const_mul 2
  have dr := (i.fun_pow 2).fun_mul
    (((i.const_mul (2*mass p)).const_sub 1).fun_add ((i.fun_pow 2).const_mul (spinSq p)))
  exact step hr (dl.congr_deriv (by ring)) (dr.congr_deriv (by ring)) (fun _ => rel0 hp)

lemma rel2 (hp : ‖p‖ < 1/100) (hr : r ∈ band) :
    2 * (f p r * deriv (deriv (t p)) r + 2*deriv (f p) r * deriv (t p) r +
      deriv (deriv (f p)) r * t p r) =
    2 - 12*mass p*r + 12*spinSq p*r^2 := by
  have F := cf hp hr
  have T := (ct p).contDiffAt (x := r)
  have i := hasDerivAt_id' r
  have dl := (((deriv1 F).fun_mul (deriv2 T)).fun_add
    ((deriv2 F).fun_mul (deriv1 T))).const_mul 2
  have dr := ((i.const_mul 2).fun_sub ((i.fun_pow 2).const_mul (6*mass p))).fun_add
    ((i.fun_pow 3).const_mul (4*spinSq p))
  exact step hr (dl.congr_deriv (by ring)) (dr.congr_deriv (by ring)) (fun _ => rel1 hp)

lemma Setup.valid (S : Setup p z) : S.pt.Valid := by
  constructor
  · simp only [pt, f_mul_b S.hp S.hz, t]
    ring
  all_goals rw [S.pt_spinSq]
  · exact rel0 S.hp S.hz
  · exact rel1 S.hp S.hz
  · exact rel2 S.hp S.hz

end

/-!
## Jet formulas

Each `Expr` is simultaneously interpreted as a field and as an aligned jet
(the latter suitable to polynomial normalization). These are linked by
soundness under substitution of point data, including covariance under the
rotation used for alignment. The fields themselves agree with our original
formulas simply by reduction.
-/

lemma bd_skew : IsBoundedBilinearMap ℝ (Function.uncurry skew) :=
  have h : IsBilinearMap ℝ skew := by poly_fam
  isBoundedBilinearMap_of_linear h.toLinearMap

structure Jet (A : Type) where
  val : A
  der : A

section
variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- `j` represents the field `f` and its i-derivative at `z`, after applying `R`
(typically a rotation of internal spatial coordinates). -/
structure Rep (z : V 4) (i : Fin 4) (R : A →L[ℝ] A) (j : Jet A) (f : V 4 → A) : Prop where
  diff : DifferentiableAt ℝ f z
  val : j.val = R (f z)
  der : j.der = R (pd i f z)

def realMap : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ

/-- A field evaluated on the coordinate direction `j`; simultaneously
a jet formula in aligned coordinates. -/
structure Expr (R : Rotation → A →L[ℝ] A) where
  field : V 4 → Fin 4 → V 4 → A
  jet : Pair → Jet A
  rep : ∀ {p z} (e : Setup p z) i j,
    Rep z i (R e.R) (jet (e.pair i j)) (field p j)

abbrev Scalar := Expr (fun _ => realMap)

namespace Expr
variable {R : Rotation → A →L[ℝ] A} {S : Rotation → B →L[ℝ] B}
  {T : Rotation → C →L[ℝ] C}

def constant (f : V 4 → Fin 4 → A) (g : Pair → A)
    (h : ∀ {p z} (e : Setup p z) i j, g (e.pair i j) = R e.R (f p j)) : Expr R :=
  ⟨fun p j _ => f p j, fun k => ⟨g k,0⟩,
   fun e i j => ⟨differentiableAt_const _, h e i j, by rw [pd_const, map_zero]⟩⟩

def num (r : ℝ) : Scalar := constant (fun _ _ => r) (fun _ => r) fun _ _ _ => rfl

instance : Zero Scalar := ⟨num 0⟩
instance : One Scalar := ⟨num 1⟩
instance : OfNat Scalar 2 := ⟨num 2⟩

def asField (a : Expr R) (f : V 4 → Fin 4 → V 4 → A)
    (h : ∀ p j y, a.field p j y = f p j y) : Expr R :=
  ⟨f, a.jet, fun {p _} e i j => funext (h p j) ▸ a.rep e i j⟩

/-- Identify the field as we go (for faster definitional equality later). -/
def form (f : V 4 → V 4 → V 4 → A) (a : Expr R)
    (h : a.field = fun p j y => f p y (e4 j)) : Expr R :=
  a.asField (fun p j y => f p y (e4 j)) (by rw [h]; intros; rfl)

def prod (a : Expr R) (b : Expr S) : Expr (fun r => (R r).prodMap (S r)) where
  field p j y := (a.field p j y, b.field p j y)
  jet k := ⟨((a.jet k).val, (b.jet k).val), ((a.jet k).der, (b.jet k).der)⟩
  rep e i j := by
    have u := a.rep e i j
    have v := b.rep e i j
    refine ⟨u.diff.prodMk v.diff, ?_, ?_⟩
    · rw [u.val, v.val]; rfl
    · rw [pd_prodMk u.diff v.diff, u.der, v.der]; rfl

def lin (a : Expr R) (L : A →L[ℝ] B) (op : A → B)
    (he : ∀ r x, S r (L x) = op (R r x)) : Expr S where
  field p j y := L (a.field p j y)
  jet k := ⟨op (a.jet k).val, op (a.jet k).der⟩
  rep e i j := by
    have h := a.rep e i j
    refine ⟨L.differentiableAt.comp _ h.diff, ?_, ?_⟩
    · rw [he, ← h.val]
    · rw [pd_clm_comp L h.diff, he, ← h.der]

def bilin (a : Expr R) (b : Expr S) (L op : A → B → C)
    (bd : IsBoundedBilinearMap ℝ (Function.uncurry L))
    (he : ∀ r x y, T r (L x y) = op (R r x) (S r y)) : Expr T where
  field p j y := L (a.field p j y) (b.field p j y)
  jet k := ⟨op (a.jet k).val (b.jet k).val,
            op (a.jet k).der (b.jet k).val + op (a.jet k).val (b.jet k).der⟩
  rep e i j := by
    have u := a.rep e i j
    have v := b.rep e i j
    refine ⟨bd.differentiableAt_comp u.diff v.diff, ?_, ?_⟩
    · rw [he, ← u.val, ← v.val]
    · rw [bd.pd_comp u.diff v.diff, map_add, he, he, ← u.val, ← v.val, ← u.der, ← v.der]

instance : Neg (Expr R) :=
  ⟨fun a => a.lin (-ContinuousLinearMap.id ℝ A) (- ·) (fun _ => map_neg _)⟩

open ContinuousLinearMap (fst snd)

instance : Add (Expr R) :=
  ⟨fun a b => (a.prod b).lin (fst ℝ A A + snd ℝ A A) (fun p => p.1 + p.2)
    (fun r p => map_add (R r) p.1 p.2)⟩

instance : Sub (Expr R) :=
  ⟨fun a b => (a.prod b).lin (fst ℝ A A - snd ℝ A A) (fun p => p.1 - p.2)
    (fun r p => map_sub (R r) p.1 p.2)⟩

instance : SMul Scalar (Expr R) :=
  ⟨fun a b => bilin a b (· • ·) (· • ·)
    (ContinuousLinearMap.lsmul ℝ ℝ).isBoundedBilinearMap
    (fun r x y => map_smul (R r) x y)⟩

instance : Mul Scalar := ⟨(· • ·)⟩

def sq (a : Scalar) : Scalar :=
  asField (a*a) (fun p j y => a.field p j y ^ 2) fun _ _ _ => (pow_two _).symm

def dot (a b : Expr Rotation.r) : Scalar :=
  a.bilin b dotProduct CEFE.dot
    (isBoundedBilinearMap_of_linear (dotProductBilin (m := Fin 3) (A := ℝ) ℝ ℝ))
    (fun r _ _ => by rw [dot_eq, r.dot_r]; rfl)

def cross (a b : Expr Rotation.r) : Expr Rotation.r :=
  a.bilin b (· ⨯₃ ·) CEFE.cross
    (isBoundedBilinearMap_of_linear crossProduct)
    (fun r _ _ => by rw [cross_eq, r.cross_r])

def skew (a b : Expr Rotation.r4) : Expr Rotation.rl :=
  a.bilin b CEFE.skew CEFE.skew bd_skew (fun r _ _ => (r.skew_r ..).symm)

def tx (t : Scalar) (a : Expr Rotation.r) : Expr Rotation.r4 :=
  (prod t a).lin (txCLE 3).toContinuousLinearMap (Function.uncurry CEFE.join)
    (fun r u => (r.tx_r u.1 u.2).symm.trans (join_eq ..).symm)

def rot (a : Expr Rotation.r) : Expr Rotation.rl :=
  a.lin (ContinuousLinearMap.inr ℝ (V 3) (V 3)) rotAlg (fun r _ => (r.rotAlg_r _).symm)

end Expr
end

lemma Rep.comp {z : V 4} {i : Fin 4} {a : Jet ℝ} {f : V 4 → ℝ}
    (ha : Rep z i realMap a f) {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' (f z)) :
    Rep z i realMap ⟨g (f z), g' * a.der⟩ (fun x => g (f x)) := by
  have h := hg.comp_hasFDerivAt z ha.diff.hasFDerivAt
  rw [ha.der]
  exact ⟨h.differentiableAt, rfl, (h.pd (i := i)).symm⟩

/-! ### Aligned formulas -/

namespace Formula

def x : Scalar where
  field _ _ := Kerr.x
  jet k := ⟨k.pt.r, k.along.dx⟩
  rep e _ _ := ⟨differentiableAt_x e.loc, rfl, rfl⟩

def n : Expr Rotation.r where
  field _ _ := ang
  jet k := ⟨north, k.along.dn⟩
  rep e _ _ := ⟨differentiableAt_ang e.loc, e.pole.symm, e.dir_dn _⟩

def dx : Scalar where
  field _ j := pd j Kerr.x
  jet k := ⟨k.arg.dx, k.hess.x⟩
  rep e _ j :=
    ⟨((contDiffAt_x (k := 2) e.loc).pd j le_rfl).differentiableAt one_ne_zero, rfl, rfl⟩

def dn : Expr Rotation.r where
  field _ j := pd j ang
  jet k := ⟨k.arg.dn, k.hess.n⟩
  rep e _ j :=
    ⟨((contDiffAt_ang (k := 2) e.loc).pd j le_rfl).differentiableAt one_ne_zero,
      e.dir_dn j, rfl⟩

def a : Expr Rotation.r :=
  .constant (fun p _ => spin p) (·.pt.spin) (fun e _ _ => e.pt_spin)

def m : Scalar :=
  .constant (fun p _ => mass p) (·.pt.m) (fun _ _ _ => rfl)

def a2 : Scalar :=
  .constant (fun p _ => spinSq p) (·.pt.spinSq) (fun e _ _ => e.pt_spinSq)

def f : Scalar where
  field p _ y := Model.f p (Kerr.x y)
  jet k := ⟨k.pt.f₀, k.pt.f₁ * k.along.dx⟩
  rep e i j := (x.rep e i j).comp (deriv1 (cf e.hp e.hz))

def t : Scalar where
  field p _ y := Verify.t p (Kerr.x y)
  jet k := ⟨k.pt.t₀, k.pt.t₁ * k.along.dx⟩
  rep {p _} e i j := (x.rep e i j).comp (deriv1 (ct p).contDiffAt)

def f' : Scalar where
  field p _ y := deriv (Model.f p) (Kerr.x y)
  jet k := ⟨k.pt.f₁, k.pt.f₂ * k.along.dx⟩
  rep e i j := (x.rep e i j).comp (deriv2 (cf e.hp e.hz))

def t' : Scalar where
  field p _ y := deriv (Verify.t p) (Kerr.x y)
  jet k := ⟨k.pt.t₁, k.pt.t₂ * k.along.dx⟩
  rep {p _} e i j := (x.rep e i j).comp (deriv2 (ct p).contDiffAt)

def b : Scalar where
  field p _ y := Model.b p (Kerr.x y)
  jet k := ⟨k.pt.b₀, k.pt.b₁ * k.along.dx⟩
  rep e i j := (x.rep e i j).comp (deriv1 (contDiff_b e.hp).contDiffAt)

def half := Expr.num 2⁻¹
def N := half • Expr.tx 1 (-n)
def L := Expr.tx 1 n
def J := n.cross

def μ := a.dot n
def v := a.cross n
def c := x * μ
def q := 1 + c.sq
def D := (1 + x.sq * a2) - 2 * m * x

def iq : Scalar where
  field p _ y := (Model.q p y)⁻¹
  jet k := ⟨(q.jet k).val⁻¹, -(q.jet k).der * ((q.jet k).val⁻¹)^2⟩
  rep {p z} e i j := by
    have h := q.rep e i j
    rw [show (q.jet _).val = Model.q p z from h.val, inv_pow, mul_comm, mul_neg, ← neg_mul]
    exact h.comp (hasDerivAt_inv (q_pos p z).ne')

def k : Scalar := Expr.asField (t * iq) (fun p _ => Model.k p) fun p _ y => by
  change Verify.t p (Kerr.x y) * (Model.q p y)⁻¹ = _
  rw [Verify.t, Model.k]; ring

def d : Scalar := Expr.asField (D * half * iq) (fun p _ => Model.d p) fun p _ y => by
  change Model.D p (Kerr.x y) * 2⁻¹ * (Model.q p y)⁻¹ = _
  rw [Model.d]; ring

def θ : Scalar where
  field p j y := Model.θ p y (e4 j)
  jet k := ⟨k.arg.θ, -((v.dot dn).jet k).der⟩
  rep {p z} e i j := by
    have h := (v.dot dn).rep e i j
    have c : DifferentiableAt ℝ (fun _ : V 4 => (e4 j) 0) z := differentiableAt_const _
    refine ⟨c.sub h.diff, rfl, ?_⟩
    change - _ = pd i (fun y => e4 j 0 - (v.dot dn).field p j y) _
    rw [h.der, pd_fun_sub c h.diff, pd_const, zero_sub]
    rfl

def δ := dn - (x.sq * iq * θ) • v
def α := Expr.form Model.α (f * θ + q * dx) rfl
def β := Expr.form Model.β (k * θ - b * half * dx) rfl
def γ := Expr.form Model.γ (δ + c • J δ) rfl
def E := α • N + β • L + Expr.tx 0 γ

def In := f • N - k • L
def Is := -(x * d)

def tStar := μ * iq

def radial : Scalar := Expr.asField (t' * iq)
  (fun p _ y => -(deriv (s p) (Kerr.x y) / (2 * Model.q p y))) fun p _ y => by
    change deriv (Verify.t p) (Kerr.x y) * (Model.q p y)⁻¹ = _
    rw [t_deriv]; ring

def k' := radial - 2 * c * tStar * k
def d' := (x * a2 - m) * iq - 2 * c * tStar * d

def Uminus := iq • v
def Uplus :=
  ((1 - c.sq) * iq) • Uminus + (2 * c * iq) • J Uminus

def h := Expr.form Model.h (-k' * α - f' * β - x * Uminus.dot γ) rfl
def τ := Expr.form Model.τ (2 * f * tStar * β - x * (J Uplus).dot γ - x.sq * tStar * θ) rfl

def X := Expr.form Model.X ((k * tStar) • (c • γ + J γ) - (x * β) • Uminus) rfl
def Y := Expr.form Model.Y ((f * tStar) • (-c • γ + J γ) + (x * α) • Uplus) rfl

def Γ :=
  h • N.skew L + L.skew (Expr.tx 0 X) + N.skew (Expr.tx 0 Y) +
  (τ • n - J dn).rot

def B := d + x * d'
def S := d * (1 - c.sq) * iq

def schouten :=
  (-B * α - f * Uminus.dot γ) • N +
  (-B * β - k * Uplus.dot γ) • L +
  Expr.tx 0 (S • γ + (f * β) • Uminus + (k * α) • Uplus)

def I : Expr Rotation.tcr := Expr.prod x (In.prod Is)

end Formula

def Pair.I (q : Pair) : Jet Tcr := Formula.I.jet q
def Pair.E := Formula.E.jet
def Pair.Γ := Formula.Γ.jet
def Pair.schouten := Formula.schouten.jet

namespace Setup
variable {p z : V 4} (cxt : Setup p z) (i j : Fin 4)

lemma repE : Rep z i cxt.R.r4 (cxt.pair i j).E (fun y => E p y (e4 j)) :=
  Formula.E.rep cxt i j

lemma repΓ : Rep z i cxt.R.rl (cxt.pair i j).Γ (fun y => gammaLC p y (e4 j)) :=
  Formula.Γ.rep cxt i j

lemma repSchouten :
    Rep z i cxt.R.r4 (cxt.pair i j).schouten (fun y => schoutenLC p y (e4 j)) :=
  Formula.schouten.rep cxt i j

lemma repI : Rep z i cxt.R.tcr (cxt.pair i j).I (ILC p) :=
  Formula.I.rep cxt i j

end Setup

/-! ## Polynomial identities -/

section
variable {p : Pt}

/-- Substitute screen components to simplify normalization of expressions via δ. -/
lemma asScreen (p : Pt) (d : Dir) : ∃ u : Dir,
    d = { u with j := u.j - p.r^2 * p.q₀⁻¹ * u.θ * p.a } := by
  refine ⟨{ d with j := d.j + p.r^2 * p.q₀⁻¹ * d.θ * p.a }, ?_⟩
  dsimp; rw [add_sub_cancel_right]

/-- Vanishing torsion. -/
lemma check_torsion (hp : p.Valid) (u v : Dir) (s : Hess) :
    let i : Pair := ⟨p,u,v,s⟩
    let j : Pair := ⟨p,v,u,s⟩
    i.E.der - j.E.der + (j.Γ.val.act i.E.val - i.Γ.val.act j.E.val) = 0 := by
  dsimp only
  obtain ⟨u,rfl⟩ := asScreen p u
  obtain ⟨v,rfl⟩ := asScreen p v
  vring_mod [p.r, p.u, p.qi, p.a, p.m, p.f₀, p.b₀, hp.det]

/-- Scale tractor equation. -/
lemma check_par (hp : p.Valid) (u : Dir) (s : Hess) :
    let i : Pair := ⟨p,u,u,s⟩
    let a : TAlg := (0, i.E.val, i.schouten.val, i.Γ.val)
    i.I.der + a.act i.I.val = 0 := by
  dsimp only
  obtain ⟨u,rfl⟩ := asScreen p u
  vring_mod [p.r, p.u, p.qi, p.a, p.m, p.b₀, p.f₁, p.t₁, p.f₀, hp.det, hp.rel0, hp.rel1]

/-- Lorentz curvature. -/
lemma check_lorentz (hp : p.Valid) (u v : Dir) (s : Hess) :
    let i : Pair := ⟨p,u,v,s⟩
    let j : Pair := ⟨p,v,u,s⟩
    i.Γ.der - j.Γ.der +
      (j.Γ.val.br i.Γ.val - skew j.schouten.val i.E.val - skew j.E.val i.schouten.val) =
    p.r • p.psi (skew j.E.val i.E.val) := by
  dsimp only
  obtain ⟨u,rfl⟩ := asScreen p u
  obtain ⟨v,rfl⟩ := asScreen p v
  vring_mod [p.r, p.u, p.qi, p.a, p.m, p.b₀, p.f₁, p.t₁, p.f₂, p.t₂, p.f₀,
    hp.det, hp.rel0, hp.rel1, hp.rel2]

end

/-! ## Three slots in LC splitting -/

variable {p z : V 4}

lemma parLC (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (i : Fin 4) :
    pd i (ILC p) z + (connLC p z (e4 i)).act (ILC p z) = 0 := by
  obtain ⟨e⟩ := setup hp hz
  apply e.R.tcr_injective
  have ha : e.R.alg (connLC p z (e4 i)) =
      (0, (e.pair i i).E.val, (e.pair i i).schouten.val, (e.pair i i).Γ.val) := by
    rw [(e.repE i i).val, (e.repSchouten i i).val, (e.repΓ i i).val]
    rfl
  rw [map_add, map_zero, e.R.tcr_act, ← (e.repI i i).der, ← (e.repI i i).val, ha]
  exact check_par e.valid (e.dir i) (e.hess i i)

lemma torsionLC (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (i j : Fin 4) :
    pd i (fun y => E p y (e4 j)) z - pd j (fun y => E p y (e4 i)) z +
      ((gammaLC p z (e4 i)).act (E p z (e4 j)) -
        (gammaLC p z (e4 j)).act (E p z (e4 i))) = 0 := by
  obtain ⟨e⟩ := setup hp hz
  apply e.R.r4_injective
  simp only [map_add, map_sub, map_zero, ← e.R.act_r]
  rw [← (e.repE i j).der, ← (e.repE j i).der,
    ← (e.repE i j).val, ← (e.repE j i).val,
    ← (e.repΓ i j).val, ← (e.repΓ j i).val]
  unfold Setup.pair
  rw [e.hess_swap j i]
  exact check_torsion e.valid (e.dir i) (e.dir j) (e.hess i j)

lemma lorentzLC (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (i j : Fin 4) :
    pd i (fun y => gammaLC p y (e4 j)) z - pd j (fun y => gammaLC p y (e4 i)) z +
      ((gammaLC p z (e4 i)).br (gammaLC p z (e4 j)) -
        skew (schoutenLC p z (e4 i)) (E p z (e4 j)) -
        skew (E p z (e4 i)) (schoutenLC p z (e4 j))) =
    x z • curvature p z (e4 i) (e4 j) := by
  obtain ⟨e⟩ := setup hp hz
  apply e.R.rl_injective
  simp only [map_add, map_sub, map_smul, curvature, ← e.R.br_r, ← e.psi_map, ← e.R.skew_r]
  rw [← (e.repΓ i j).der, ← (e.repΓ j i).der,
    ← (e.repE i j).val, ← (e.repE j i).val,
    ← (e.repΓ i j).val, ← (e.repΓ j i).val,
    ← (e.repSchouten i j).val, ← (e.repSchouten j i).val]
  unfold Setup.pair
  rw [e.hess_swap j i]
  exact check_lorentz e.valid (e.dir i) (e.dir j) (e.hess i j)

/-! ## Nilpotent frame shift -/

/-- The abelian nilpotent action and its exponential. -/
def nil (v : V 4) (J : Tcr) : Tcr := (0, J.Ω • v, -mdot J.n v)

def translate (v : V 4) (J : Tcr) : Tcr :=
  J + nil v J + (2:ℝ)⁻¹ • nil v (nil v J)

lemma translate_dot (v : V 4) (J : Tcr) :
    (translate v J).dot (translate v J) = J.dot J := by vring

lemma translate_base (v : V 4) (J : Tcr) : (translate v J).Ω = J.Ω := by vring

lemma translate_middle (v : V 4) (J : Tcr) :
    (translate v J).n = J.n + J.Ω • v := by vring

lemma bd_nil : IsBoundedBilinearMap ℝ (Function.uncurry nil) :=
  have h : IsBilinearMap ℝ nil := by poly_fam
  isBoundedBilinearMap_of_linear h.toLinearMap

lemma translate_d_aux (v dv : V 4) (J dJ : Tcr) :
    dJ + (nil dv J + nil v dJ) +
      (2:ℝ)⁻¹ • (nil dv (nil v J) + nil v (nil dv J + nil v dJ)) =
    translate v dJ + nil dv (translate v J) := by vring

lemma pd_translate {v : V 4 → V 4} {J : V 4 → Tcr} {z : V 4}
    (hv : DifferentiableAt ℝ v z) (hJ : DifferentiableAt ℝ J z) (i : Fin 4) :
    pd i (fun y => translate (v y) (J y)) z =
      translate (v z) (pd i J z) + nil (pd i v z) (translate (v z) (J z)) := by
  have dn := bd_nil.differentiableAt_comp hv hJ
  have dn₂ := bd_nil.differentiableAt_comp hv dn
  unfold translate
  rw [pd_fun_add (hJ.fun_add dn) (dn₂.fun_const_smul ((2:ℝ)⁻¹)), pd_fun_add hJ dn,
    pd_fun_const_smul, bd_nil.pd_comp hv dn, bd_nil.pd_comp hv hJ]
  exact translate_d_aux ..

/-- Translate connection slots from Levi-Civita splitting. -/
def changeA (v dv e P : V 4) (Γ : LorAlg) : TAlg :=
  (mdot e v, e,
   P - dv - Γ.act v + mdot e v • v - (mdot v v / 2) • e,
   Γ + skew e v)

lemma change_par (v dv e P : V 4) (Γ : LorAlg) (J dJ : Tcr) :
    translate v dJ + nil dv (translate v J) + (changeA v dv e P Γ).act (translate v J) =
    translate v (dJ + (show TAlg from (0,e,P,Γ)).act J) := by vring

lemma translate_zero (v : V 4) : translate v 0 = 0 := by vring

section
variable (v dv₁ dv₂ e₁ e₂ P₁ P₂ : V 4) (Γ₁ Γ₂ : LorAlg)

lemma change_torsion :
    ((changeA v dv₁ e₁ P₁ Γ₁).br (changeA v dv₂ e₂ P₂ Γ₂)).e =
    Γ₁.act e₂ - Γ₂.act e₁ := by vring

lemma change_lorentz (de₁₂ de₂₁ : V 4) (dΓ₁₂ dΓ₂₁ : LorAlg) :
    dΓ₁₂ + (skew de₁₂ v + skew e₂ dv₁) -
      (dΓ₂₁ + (skew de₂₁ v + skew e₁ dv₂)) +
      ((changeA v dv₁ e₁ P₁ Γ₁).br (changeA v dv₂ e₂ P₂ Γ₂)).γ =
    dΓ₁₂ - dΓ₂₁ +
      (Γ₁.br Γ₂ - skew P₁ e₂ - skew e₁ P₂) +
      skew (de₁₂ - de₂₁ + (Γ₁.act e₂ - Γ₂.act e₁)) v := by vring

end

lemma eq_of_dot (i j : Tcr) (hx : i.Ω ≠ 0) (hb : i.Ω = j.Ω) (hm : i.n = j.n)
    (hd : i.dot i = j.dot j) : i = j := by
  rw [Tcr.dot, Tcr.dot, hm, ← hb] at hd
  have hs : i.s = j.s := mul_left_cancel₀ hx (by linarith)
  exact Prod.ext hb (Prod.ext hm hs)

lemma dot_ILC_self (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    (ILC p z).dot (ILC p z) = 0 := by
  have hn : (ILC p z).n = resolve z (f p (x z)) (-k p z) 0 := by
    simp [ILC, Tcr.n, resolve, sub_eq_add_neg]
  rw [Tcr.dot, hn, mdot_resolve (band_lt hz) _ _ _ _ (dotProduct_zero _) (dotProduct_zero _),
    dotProduct_zero]
  dsimp only [ILC, Tcr.Ω, Tcr.s]
  linear_combination 2 * fk hp hz

lemma translate_I (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (hx : x z ≠ 0) :
    I z = translate (shift p z) (ILC p z) := by
  apply eq_of_dot (I z) _ hx
  · rw [translate_base]
    rfl
  · rw [translate_middle, I_n, shift]
    dsimp only [ILC, Tcr.n, Tcr.Ω]
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hx, mul_div_cancel₀ _ hx]
    rw [sub_smul, sub_smul, one_smul]
    abel
  · rw [translate_dot, dot_I_self (band_lt hz), dot_ILC_self hp hz]

lemma conn_change (p z : V 4) (i : Fin 4) :
    conn p z (e4 i) = changeA (shift p z) (pd i (shift p) z)
      (E p z (e4 i)) (schoutenLC p z (e4 i)) (gammaLC p z (e4 i)) := rfl

open _root_.Filter
open scoped Topology

lemma dshift (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    DifferentiableAt ℝ (shift p) z :=
  (Safe.fixed hp hz).cshift.differentiableAt (by simp)

lemma shifted_par (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (hx : x z ≠ 0) (i : Fin 4) :
    pd i I z + (conn p z (e4 i)).act (I z) = 0 := by
  have he : I =ᶠ[𝓝 z] fun y => translate (shift p y) (ILC p y) := by
    filter_upwards [band_mem_nhds hz, continuous_x.continuousAt.eventually_ne hx]
      with y hy hx'
    exact translate_I hp hy hx'
  have hJ : DifferentiableAt ℝ (ILC p) z :=
    (Safe.fixed hp hz).cILC.differentiableAt (by simp)
  rw [he.pd_eq, translate_I hp hz hx, pd_translate (dshift hp hz) hJ, conn_change, change_par]
  change translate _ (_ + (connLC p z (e4 i)).act _) = 0
  rw [parLC hp hz, translate_zero]

lemma shifted_torsion (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (i j : Fin 4) :
    pd i (fun y => E p y (e4 j)) z - pd j (fun y => E p y (e4 i)) z +
      ((conn p z (e4 i)).br (conn p z (e4 j))).e = 0 := by
  rw [conn_change, conn_change, change_torsion, torsionLC hp hz]

lemma pd_gamma (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (i : Fin 4) (u : V 4) :
    pd i (fun y => gamma p y u) z =
      pd i (fun y => gammaLC p y u) z +
        (skew (pd i (fun y => E p y u) z) (shift p z) + skew (E p z u) (pd i (shift p) z)) := by
  have h := Safe.fixed hp hz
  have de : DifferentiableAt ℝ (fun y => E p y u) z :=
    (h.cE u).differentiableAt (by simp)
  have dg : DifferentiableAt ℝ (fun y => gammaLC p y u) z :=
    (h.cgammaLC u).differentiableAt (by simp)
  unfold gamma
  rw [pd_fun_add dg (bd_skew.differentiableAt_comp de (dshift hp hz)),
    bd_skew.pd_comp de (dshift hp hz)]

lemma shifted_lorentz (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (i j : Fin 4) :
    pd i (fun y => gamma p y (e4 j)) z - pd j (fun y => gamma p y (e4 i)) z +
      ((conn p z (e4 i)).br (conn p z (e4 j))).γ =
    x z • curvature p z (e4 i) (e4 j) := by
  have h (v : V 4) : skew 0 v = 0 := by vring
  rw [pd_gamma hp hz, pd_gamma hp hz, conn_change, conn_change, change_lorentz,
    lorentzLC hp hz, torsionLC hp hz, h, add_zero]

/-! ## Bianchi closure -/

section
variable {X : V 4 → Raw}

lemma cd_residual (hX : ContDiffAt ℝ 2 X z) :
    ContDiffAt ℝ 1 (fun y => unsplitAt X y 0) z := by
  poly_fam [parts]
  · exact hX.of_le (by decide)
  · exact cd_parts hX.fst
  · exact cd_parts hX.snd.fst
  · exact cd_parts hX.snd.snd

lemma parts_linear {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A]
    (L : A → B) (hL : IsLinearMap ℝ L) {f : V 4 → A}
    (hf : DifferentiableAt ℝ f z) (i : Fin 4) :
    L (parts f z i) = pd i (fun y => L (f y)) z :=
  (pd_clm_comp (hL.mk' L).toContinuousLinearMap hf).symm

lemma dE_zero {f : V 4 → Res} (hf : DifferentiableAt ℝ f z)
    (h : ∀ᶠ y in 𝓝 z, (f y).E = 0) :
    (divRes f z).dE = 0 := by
  have he : (fun y => (f y).E) =ᶠ[𝓝 z] fun _ => 0 := h
  have hd : (fun i => (parts f z i).E) = 0 := by
    funext i
    rw [parts_linear Res.E (by poly_fam) hf, he.pd_eq, pd_const]
    rfl
  change d₁ (fun i => (parts f z i).E) = 0
  rw [hd]
  exact (plin% (d₁ (α := Tcr))).map_zero

lemma divE {I : Tcr} {U : Frm TAlg} {m : Two Slot} {T : Current} {r : Res}
    {err : SrcErr} (h : (divModel I U m T r err).dE = 0) (he : r.E = 0) :
    map₂ (fun a => a.act I) r.F = 0 := by
  have hw : w11 TAlg.act U 0 = 0 := (plin% (w11 TAlg.act U)).map_zero
  rw [← hw, ← he, ← sub_eq_zero]
  exact h

lemma F_act [DivAPI] (hX : ContDiffAt ℝ 2 X z) (he : ∀ᶠ y in 𝓝 z, (unsplitAt X y 0).E = 0) :
    map₂ (fun a => a.act (X z).I) (unsplitAt X z 0).F = 0 := by
  have h := dE_zero ((cd_residual hX).differentiableAt one_ne_zero) he
  rw [DivAPI.div_raw hX (differentiableAt_const _) 0] at h
  exact divE h he.self_of_nhds

lemma slot_zero {I : Tcr} (hx : I.Ω ≠ 0) {a : TAlg}
    (he : a.e = 0) (hg : a.γ = 0) (ha : a.act I = 0) : a = 0 := by
  have hz : pproj I a = 0 := by
    have sk (v : V 4) : skew 0 v = 0 := Lin.skew₁_zero v
    simp only [pproj, he, hg, smul_zero, sk, sub_zero]
    rfl
  rw [← plift_pproj hx ha, hz, Lin.plift₂_zero]

lemma F_close {I : Tcr} (hx : I.Ω ≠ 0) {f : Fin 4 → Fin 4 → TAlg}
    (he : ∀ i j, (f i j).e = 0) (hg : ∀ i j, (f i j).γ = 0)
    (h : map₂ (fun a => a.act I) (two f) = 0) : two f = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact slot_zero hx (he _ _) (hg _ _) (congrFun (congrArg Prod.fst h) i)
  · have hi := congrFun (congrArg Prod.snd h) i
    fin_cases i <;> exact slot_zero hx (he _ _) (hg _ _) hi

lemma resF_two (I : Tcr) (A : Frm TAlg) (r : Fin 4 → Fin 4 → LorAlg) (d : Frm (Frm TAlg)) :
    resF I A (two r) (d₁ d) =
      two (fun i j => d i j - d j i + (A i).br (A j) - insertJ I (r i j)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> rfl

lemma unsplit_H {X : V 4 → Raw} (hd : (X z).cof.det ≠ 0)
    (hw : IsWeyl (weyl (X z))) :
    (unsplitAt X z 0).H = 0 := by
  have h := hw.hWedge_legs (legs (X z).A)
  rw [← Raw.cof, weyl, ← pull₂_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), pull₂_one] at h
  change resH _ _ _ 0 = 0
  rw [resH, h, (plin% (hTarget (X z).I.Ω)).map_zero, sub_zero]

end

/-! ## All CEFE residuals vanish -/

open Lin

lemma cd2 (hp : ‖p‖ < 1/100) (hz : x z ∈ band) : ContDiffAt ℝ 2 (raw p) z :=
  (contDiffAt_raw hp hz).of_le (by decide)

lemma E_zero (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (hx : x z ≠ 0) :
    (unsplitAt (raw p) z 0).E = 0 :=
  funext (shifted_par hp hz hx)

def apart (p z : V 4) : Frm (Frm TAlg) :=
  parts (fun y => (raw p y).A) z

def Fslot (p z : V 4) (i j : Fin 4) : TAlg :=
  apart p z i j - apart p z j i +
    (conn p z (e4 i)).br (conn p z (e4 j)) -
    insertJ (I z) (curvature p z (e4 i) (e4 j))

lemma F_eq (p z : V 4) :
    (unsplitAt (raw p) z 0).F = two (Fslot p z) :=
  resF_two (I z) (raw p z).A (fun i j => curvature p z (e4 i) (e4 j)) (apart p z)

lemma diff_A (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    DifferentiableAt ℝ (fun y => (raw p y).A) z :=
  ((cd2 hp hz).differentiableAt (by simp)).snd.fst

lemma Fslot_e (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (i j : Fin 4) :
    (Fslot p z i j).e = 0 := by
  have d (i j) : (apart p z i j).e = pd i (fun y => E p y (e4 j)) z :=
    parts_linear (fun A : Frm TAlg => (A j).e) (by poly_fam) (diff_A hp hz) i
  rw [Fslot, e₁_sub, e₁_add, e₁_sub, d, d, shifted_torsion hp hz, sub_eq_zero]
  rfl

lemma Fslot_γ (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (i j : Fin 4) :
    (Fslot p z i j).γ = 0 := by
  have d (i j) : (apart p z i j).γ = pd i (fun y => gamma p y (e4 j)) z :=
    parts_linear (fun A : Frm TAlg => (A j).γ) (by poly_fam) (diff_A hp hz) i
  rw [Fslot, γ₁_sub, γ₁_add, γ₁_sub, d, d, shifted_lorentz hp hz, sub_eq_zero]
  rfl

lemma F_zero [DivAPI] (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (hx : x z ≠ 0) :
    (unsplitAt (raw p) z 0).F = 0 := by
  rw [F_eq]
  refine F_close (I := (raw p z).I) hx (Fslot_e hp hz) (Fslot_γ hp hz) ?_
  rw [← F_eq]
  apply F_act (cd2 hp hz)
  filter_upwards [band_mem_nhds hz, continuous_x.continuousAt.eventually_ne hx]
    with y hy hx'
  exact E_zero hp hy hx'

lemma isWeyl (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    IsWeyl (weyl (raw p z)) := by
  have hn : dot (ang z) (ang z) = 1 := (dot_eq ..).trans (ang_dot (band_lt hz))
  rw [weyl_raw hp hz, IsWeyl]
  simp only [psi, quad, ← dot_eq]
  generalize psiRe p z = a, psiIm p z = b
  generalize ang z = n at hn ⊢
  vring_mod [hn]

lemma unsplit_ne [DivAPI] [CoreAPI] (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (hx : x z ≠ 0) :
    unsplitAt (raw p) z 0 = 0 := by
  refine CoreAPI.get_G (cd2 hp hz) hx (E_zero hp hz hx) ?_
    (unsplit_H (det_raw hp hz) (isWeyl hp hz))
  filter_upwards [band_mem_nhds hz, continuous_x.continuousAt.eventually_ne hx]
    with y hy hx'
  exact F_zero hp hy hx'

/-- Stationary Kerr solves the Cartan equations, including across null infinity. -/
public theorem solution [DivAPI] [CoreAPI] : Solution := by
  constructor
  intro p z hp hz
  by_cases hx : x z = 0
  · let g (r : ℝ) := polar (z 0) r (ang z)
    have hg : Tendsto g (𝓝[≠] 0) (𝓝 z) := by
      have h : ContDiff ℝ 1 g := contDiff_polar contDiff_const contDiff_id contDiff_const
      have h₀ : g 0 = z := by unfold g; rw [← hx, polar_repr]
      exact h₀ ▸ (h.continuous.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
    have hb : (0:ℝ) ∈ band := hx ▸ hz
    apply tendsto_nhds_unique ((cd_residual (cd2 hp hz)).continuousAt.tendsto.comp hg)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_band.mem_nhds hb)]
      with r hr hrb
    have he : x (g r) = r := x_polar _ (band_lt hrb) (rad_ang (band_lt hz))
    exact (unsplit_ne hp (by rwa [he]) (by rwa [he])).symm
  · exact unsplit_ne hp hz hx

end Kerr.Model.Verify
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.Model.Verify.solution
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
