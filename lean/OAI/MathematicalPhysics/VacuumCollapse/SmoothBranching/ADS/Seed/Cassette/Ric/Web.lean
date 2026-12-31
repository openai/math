module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.APILoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Moving frames for the Bondi calculation

To work neatly with the angular directions, we'll evaluate all fields on the **round
sphere frame bundle**. Our moving frame gives both
* four vector fields on this higher-dimensional domain, and
* via projection a basis downstairs for calculating with the spacetime metric.

It helps further to work in the algebra of smooth functions on the whole bundle box
and rescale the frame judiciously so that even calculations with the physical metric
usually needn't localize away from v = 0. We give that device systematically here:

* Four derivations, a metric and connection in the frame, form a `Web` over an algebra A.
* `up`, `lo` give Riemann with a **vertical rotation correction**, accounting for the
  difference between bracket of the derivations and horizontal bracket from the connection.
* `Sound` is the usual curvature symmetries and contracted Bianchi identity.
* To realize the web as a moving frame (`Projects`), give the projection at a dense
  family of good points (evaluations) where the spacetime metric makes sense; check
  metricity, metric components, and commutator identities on projection and projected frame.
* We identify the connection and curvature calculations with the ordinary ones at every
  good point; and get `Sound` in A (thus even through null infinity).

This way the differential algebra calculations, including traces and divergences,
can be literally polynomial. We'll use the same trick for putting in the hierarchy
and doing Taylor coefficients, with a couple ODE uniqueness inputs.

Then we specialize to the null calculation:
* `Surface`: unimodular metric in the 2D screen. Includes the 2D algebra for Ricci
  proportional to the metric, trace-free products.
* `Wing`: null frame with second fundamental forms X,Y, torsion Z, and connection
  table in `Wing.web`.
* `Wing.Fits`: metricity. We give the curvature formulas, such as `codazzi_L`.
* `Wing.Sound`: adds curvature symmetries and Bianchi (these will come by `Projects`).
  Gives Gauss and Ricci formulas.
* `Wing.Main`: components LL, LE, EE of Ricci vanish; `transport_L`, etc., give
  the identities from Bianchi we will use to propagate vanishing of remaining components.

Component calculations use `tensor_linear` and two wrappers for it: `lace`
(expand screen contractions and definitions) and `fan` (also split 4-slot sums).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Ric

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped TensorLinear TensorRing.Gen

open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped LoomFast

variable {A : Type} [CommRing A] [Algebra ℝ A]

/-! ## Algebraic differentiation -/

structure Diff (A : Type) [CommRing A] [Algebra ℝ A] extends A →ₗ[ℝ] A where
  prod (x y) : toFun (x*y) = toFun x*y + x*toFun y

namespace Diff

instance : FunLike (Diff A) A A where
  coe d := d.toLinearMap
  coe_injective := by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    cases show f = g from DFunLike.coe_injective h
    rfl

instance : LinearMapClass (Diff A) ℝ A A where
  map_add d := d.map_add'
  map_smulₛₗ d := d.map_smul'

variable (d : Diff A)

lemma mul (x y : A) : d (x * y) = d x * y + x * d y := d.prod x y

lemma one : d 1 = 0 := by
  have h := d.mul 1 1
  rw [mul_one, mul_one, one_mul, left_eq_add] at h
  exact h

lemma real (r : ℝ) : d (algebraMap ℝ A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, one, smul_zero]

lemma half : d half = 0 := d.real _

lemma nat (n : ℕ) [n.AtLeastTwo] : d ofNat(n) = 0 := by
  rw [← map_ofNat (algebraMap ℝ A), real]

instance : Add (Diff A) :=
  ⟨fun d e => ⟨d.toLinearMap + e.toLinearMap, fun x y => show
    d (x * y) + e (x * y) = (d x + e x)*y + x*(d y + e y) by
      rw [mul, mul, add_mul, mul_add, add_add_add_comm]⟩⟩

instance : SMul A (Diff A) :=
  ⟨fun a d => ⟨a • d.toLinearMap, fun x y => show
    a * d (x * y) = a * d x * y + x * (a * d y) by
      rw [mul, mul_add, mul_left_comm a x, mul_assoc]⟩⟩

lemma add_apply (e : Diff A) (x : A) : (d + e) x = d x + e x := rfl
lemma smul_apply (a x : A) : (a • d) x = a * d x := rfl

end Diff

/-! ## The web -/

abbrev Vct (A : Type) := Fin 4 → A
abbrev Sq (A : Type) := Vct (Vct A)
def id4 {B : Type} [One B] [Zero B] : Sq B :=
  fun i j => if i = j then 1 else 0

structure Web (A : Type) [CommRing A] [Algebra ℝ A] where
  d : Vct (Diff A)
  g : Sq A
  /-- Inverse metric -/
  h : Sq A
  /-- Connection: direction, input, output -/
  c : Vct (Sq A)
  /-- Vertical rotation: bracket slots, input, output -/
  rot : Sq (Sq A)

namespace Web

variable (w : Web A)

def br (a b k : Fin 4) := w.c a b k - w.c b a k

def vert (a b : Fin 4) (x : A) :=
  w.d a (w.d b x) - w.d b (w.d a x) - ∑ k, w.br a b k * w.d k x

def halfUp (a b i j : Fin 4) :=
  w.d a (w.c b i j) + ∑ k, w.c b i k * w.c a k j

/-- R(a,b)i, output j. -/
def up (a b i j : Fin 4) :=
  w.halfUp a b i j - w.halfUp b a i j -
    (∑ k, w.br a b k * w.c k i j) - w.rot a b i j

def lo (a b i j : Fin 4) := ∑ k, w.up a b i k * w.g k j

def ric (i j : Fin 4) := ∑ k, w.up k j i k

def sc := ∑ i, ∑ j, w.h i j * w.ric i j
def ein (i j : Fin 4) := w.ric i j - half * w.sc * w.g i j

def cov (t : Sq A) (a i j : Fin 4) :=
  w.d a (t i j) - ∑ k, (w.c a i k * t k j + w.c a j k * t i k)

def div (t : Sq A) (j : Fin 4) := ∑ a, ∑ i, w.h a i * w.cov t a i j

def lc (a i j : Fin 4) := ∑ k, w.c a i k * w.g k j

structure Fits : Prop where
  gs (i j) : w.g i j = w.g j i
  hs (i j) : w.h i j = w.h j i
  inv (i j) : ∑ k, w.g i k * w.h k j = id4 i j
  metric (a i j) : w.d a (w.g i j) = w.lc a i j + w.lc a j i

structure Sound : Prop extends w.Fits where
  left (a b i j) : w.lo a b i j = -w.lo b a i j
  right (a b i j) : w.lo a b i j = -w.lo a b j i
  pair (a b i j) : w.lo a b i j = w.lo i j a b
  div_ein (j) : w.div w.ein j = 0

def halfLo (a b i j : Fin 4) :=
  w.d a (w.lc b i j) - ∑ k, w.c b i k * w.lc a j k

variable {w}

lemma Fits.lo_up (h : w.Fits) (a b i j) : ∑ k, w.lo a b i k * w.h k j = w.up a b i j := by
  tensor_linear over ℝ unfolding [lo, id4] [h.inv]

lemma Fits.ric_lo (h : w.Fits) (i j) :
    w.ric i j = ∑ a, ∑ k, w.lo a j i k * w.h k a := by
  simp_rw [h.lo_up]
  rfl

lemma Sound.ric_symm (h : w.Sound) (i j) : w.ric i j = w.ric j i := by
  rw [h.ric_lo, h.ric_lo]
  tensor_linear over ℝ [h.left, h.right, h.pair, h.hs]

lemma Fits.halfLo (h : w.Fits) (a b i j) :
    ∑ k, w.halfUp a b i k * w.g k j = w.halfLo a b i j := by
  simp only [Web.halfLo, lc, map_sum, Diff.mul]
  tensor_linear over ℝ unfolding [halfUp, lc] [h.metric]

lemma Fits.lo_formula (h : w.Fits) (a b i j) :
    w.lo a b i j = w.halfLo a b i j - w.halfLo b a i j -
      (∑ k, w.br a b k * w.lc k i j) - ∑ k, w.rot a b i k * w.g k j := by
  tensor_linear over ℝ unfolding [lo, up, lc] [h.halfLo]

end Web

/-! ## Chain rule at good points -/

variable {S : Type}

/-- Tangent along evaluations: generated by path derivatives. -/
inductive Tangent (e : S → A →ₐ[ℝ] ℝ) : Diff A → Prop
| path {d} (h : ∀ s, ∃ f : ℝ → S, f 0 = s ∧
    ∀ x, HasDerivAt (fun t => e (f t) x) (e s (d x)) 0) : Tangent e d
| add {d d'} : Tangent e d → Tangent e d' → Tangent e (d + d')
| smul (r : A) {d} : Tangent e d → Tangent e (r • d)

def loc (e : A →ₐ[ℝ] ℝ) (p : Vct A) : V 4 := fun i => e (p i)

variable {e : S → A →ₐ[ℝ] ℝ}

/-- Differentiate a pullback identity at good points. Both the projection `p` and
the two vectors used to test `t` can vary. -/
lemma Tangent.chain {d : Diff A} (h : Tangent e d)
    (p : Vct A) (t : V 4 → Mat 4 4) (u v : Vct A) (x : A)
    (he : ∀ s, e s x = ∑ i, ∑ j, t (loc (e s) p) i j * e s (u i) * e s (v j))
    (s : S) (ht : DifferentiableAt ℝ t (loc (e s) p)) :
    e s (d x) = ∑ i, ∑ j,
      ((∑ k, pd k t (loc (e s) p) i j * e s (d (p k))) * e s (u i) * e s (v j) +
        t (loc (e s) p) i j * (e s (d (u i))*e s (v j) + e s (u i)*e s (d (v j)))) := by
  induction h with
  | @path d hf =>
    obtain ⟨f, hf0, hf⟩ := hf s
    apply (hf x).unique
    rw [show (fun t => e (f t) x) = _ from funext (fun t => he (f t))]
    refine .fun_sum fun i _ => .fun_sum fun j _ => ?_
    have hp : HasDerivAt (fun a => loc (e (f a)) p) (fun i => e s (d (p i))) 0 :=
      hasDerivAt_pi.mpr fun i => hf (p i)
    have ht' := (ht.matrix_elem i j).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp
      (by rw [hf0])
    rw [fderiv_apply_eq_sum_pd] at ht'
    have hd := (ht'.mul (hf (u i))).mul (hf (v j))
    simp only [Function.comp_def, Pi.mul_apply, hf0, pd_matrix_elem ht, smul_eq_mul] at hd
    apply hd.congr_deriv
    tensor_linear
  | add _ _ ih jh =>
    simp only [Diff.add_apply, map_add, ih, jh]
    tensor_ring
  | smul r _ ih =>
    simp only [Diff.smul_apply, map_mul, ih]
    tensor_ring

/-! ## Frame algebra

Frame vectors are **rows**, so pullback by Rᵀ.
-/

structure Gram (R G g h : Mat 4 4) : Prop where
  pull : g = R * G * Rᵀ
  inv : g * h = 1

namespace Gram

variable {R G g h : Mat 4 4} (p : Gram R G g h)
include p

lemma coframe : R * (G * Rᵀ * h) = 1 := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← p.pull, p.inv]

lemma rf : R * R⁻¹ = 1 := by rw [Matrix.inv_eq_right_inv p.coframe, p.coframe]
lemma fr : R⁻¹ * R = 1 := mul_eq_one_comm.mp p.rf

lemma inverse : Rᵀ * h * R = G⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact mul_eq_one_comm.mp p.coframe

/-- If pairing with frame detects zero, a vector vanishes. -/
lemma detects (x : V 4) (hx : ∀ a, ∑ i, ∑ j, x i * G i j * R a j = 0) (i) : x i = 0 := by
  have hco := mul_eq_one_comm.mp p.coframe
  calc
    x i = ∑ j, x j * (G * Rᵀ * h * R) j i := by tensor_linear [hco]
    _ = 0 := by tensor_linear [hx]

lemma pull_zero (x : Mat 4 4) (hx : R * x * Rᵀ = 0) : x = 0 := by
  calc
    x = R⁻¹ * (R * x * Rᵀ) * R⁻¹ᵀ := by tensor_linear [p.fr]
    _ = 0 := by rw [hx, mul_zero, zero_mul]

end Gram

/-! ## A web in a spacetime chart -/

open Coord

def evMatrix (ρ : A →ₐ[ℝ] ℝ) (g : Sq A) : Mat 4 4 :=
  Matrix.of fun i j => ρ (g i j)

namespace Web
variable (w : Web A) (p : Vct A)

/-- Frame vectors by row. -/
def rows : Sq A := fun a i => w.d a (p i)

/-- What Christoffels must contribute in order to get `c`. -/
def gap (a b i : Fin 4) :=
  (∑ k, w.c a b k * w.rows p k i) - w.d a (w.rows p b i)

structure Projects (e : S → A →ₐ[ℝ] ℝ) (t : V 4 → Mat 4 4) : Prop extends w.Fits where
  dense {x y} : (∀ s, e s x = e s y) → x = y
  met (s) : IsMetricAt 3 t (loc (e s) p)
  tan (a) : Tangent e (w.d a)
  torsion (a b i) : w.vert a b (p i) = 0
  rotation (a b c i) : w.vert a b (w.rows p c i) = ∑ k, w.rot a b c k * w.rows p k i
  gram (s a b) : e s (w.g a b) =
    ∑ i, ∑ j, t (loc (e s) p) i j * e s (w.rows p a i) * e s (w.rows p b j)

namespace Projects
variable {w p} {t : V 4 → Mat 4 4} (q : w.Projects p e t) (s : S)
include q

local notation "ρ" => e s
local notation "R" => evMatrix ρ (w.rows p)
local notation "z" => loc ρ p
local notation "G" => t z
local notation "Γ" => christ t z

lemma met1 : IsMetricAt 1 t z := (q.met s).of_le (by decide)
lemma met2 : IsMetricAt 2 t z := (q.met s).of_le (by decide)
lemma gs' (i j) : G i j = G j i := (q.met s).isSymm.apply j i

lemma frame : Gram R G (evMatrix ρ w.g) (evMatrix ρ w.h) where
  pull := by tensor_linear unfolding [evMatrix] [q.gram s]
  inv := by
    ext i j
    have h := congrArg (ρ ·) (q.inv i j)
    simp only [map_sum, map_mul, id4, apply_ite (ρ ·), map_one, map_zero] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h

lemma gap_symm (a b i) : w.gap p a b i = w.gap p b a i := by
  have h := q.torsion a b i
  simp only [gap, rows, vert, br] at h ⊢
  tensor_linear over ℝ [h]

/-- cov reduces to ordinary differentiation minus a gap term in each slot. -/
lemma along (x : Sq A) (u : V 4 → Mat 4 4)
    (hx : ∀ s' a b, e s' (x a b) =
      ∑ i, ∑ j, u (loc (e s') p) i j * e s' (w.rows p a i) * e s' (w.rows p b j))
    (hu : DifferentiableAt ℝ u z)
    (a b c) :
    ρ (w.cov x a b c) = (∑ i, ∑ j, ∑ k, pd i u z j k * R a i * R b j * R c k) -
      ∑ i, ∑ j, u z i j *
        (ρ (w.gap p a b i) * R c j + ρ (w.gap p a c j) * R b i) := by
  simp only [cov, gap, map_sub, map_sum, map_mul, map_add]
  rw [(q.tan a).chain p u _ _ _ (fun s' => hx s' b c) s hu]
  simp_rw [hx]
  simp only [evMatrix, Matrix.of_apply, rows]
  tensor_ring

variable [CurvatureAPI]

/-- Identification of the connection, by uniqueness from torsion and metricity. -/
lemma connection (a b i) :
    ρ (w.gap p a b i) = ∑ j, ∑ k, Γ i j k * R a j * R b k := by
  let d a b i := ρ (w.gap p a b i) - ∑ j, ∑ k, Γ i j k * R a j * R b k
  let f a b c := ∑ i, ∑ j, d a b i * G i j * R c j
  have sym (a b i) : d a b i = d b a i := by
    dsimp only [d]
    rw [q.gap_symm a b]
    tensor_linear [(q.met1 s).christ_symm]
  have sym' (a b c) : f a b c = f b a c := by
    unfold f
    simp_rw [sym a b]
  have skew (a b c) : f a b c + f a c b = 0 := by
    have met : w.cov w.g a b c = 0 := by
      rw [cov, q.metric]
      tensor_linear over ℝ unfolding [lc] [q.gs]
    have along := q.along s _ _ q.gram ((q.met1 s).contDiffAt.differentiableAt (by decide)) a b c
    rw [met, map_zero] at along
    unfold f d
    tensor_linear unfolding [nabla] [(q.met1 s).nabla_metric, along => [1], q.gs' s]
  apply sub_eq_zero.mp
  exact (q.frame s).detects (d a b) (by
    intro c
    change f a b c = 0
    tensor_linear [sym', skew]) i

lemma cov_pull (x : Sq A) (u : V 4 → Mat 4 4)
    (hx : ∀ s' a b, e s' (x a b) =
      ∑ i, ∑ j, u (loc (e s') p) i j * e s' (w.rows p a i) * e s' (w.rows p b j))
    (hu : DifferentiableAt ℝ u z)
    (a b c) :
    ρ (w.cov x a b c) = ∑ i, ∑ j, ∑ k, nabla t u z i j k * R a i * R b j * R c k := by
  rw [q.along s x u hx hu]
  simp_rw [q.connection s]
  tensor_linear unfolding [nabla]

omit [CurvatureAPI] in
/-- Curling the connection gives our curvature. In particular the commutator of
derivatives on frame vectors contributes the vertical rotation. -/
lemma curl (a b c i) :
    (∑ d, w.up a b c d * w.rows p d i) =
      w.cov (fun a b => w.gap p a b i) a b c -
      w.cov (fun a b => w.gap p a b i) b a c := by
  simp only [cov, gap, map_sub, map_sum, Diff.mul]
  tensor_linear over ℝ unfolding [up, halfUp, vert, br] [q.rotation a b c i]

lemma up_pull (a b c i) :
    (∑ d, ρ (w.up a b c d) * R d i) =
      ∑ j, ∑ k, ∑ l, riemannUp t z i j k l * R c j * R a k * R b l := by
  let u : V 4 → Mat 4 4 := fun y => Matrix.of (christ t y i)
  have du := ((q.met s).christ_contDiffAt (s := 1) (by decide)).differentiableAt (by decide)
  have dui : DifferentiableAt ℝ u z := by exact differentiableAt_pi.mp du i
  have pd_u (j k l) : pd j u z k l = pd j (christ t) z i k l :=
    congrFun (congrFun (pd_apply du i) k) l
  have riem (j k l) : riemannUp t z i j k l =
      nabla t u z k l j - nabla t u z l k j := by
    simp only [nabla, pd_u]
    simp only [u, Matrix.of_apply]
    tensor_linear unfolding [riemannUp] [(q.met1 s).christ_symm]

  calc
    _ = ρ (∑ d, w.up a b c d * w.rows p d i) := by rw [map_sum]; simp_rw [map_mul]; rfl
    _ = _ := by
      have h := q.cov_pull s (fun a b => w.gap p a b i) u
        (fun _ _ _ => q.connection ..) dui
      rw [q.curl, map_sub, h, h]
      tensor_linear [riem]

lemma lo_pull (a b c d) :
    ρ (w.lo a b c d) =
      ∑ i, ∑ j, ∑ k, ∑ l, riemann t z i j k l * R d i * R c j * R a k * R b l := by
  simp only [lo, map_sum, map_mul]
  tensor_linear unfolding [riemann, evMatrix] [q.gram s, q.gs' s, q.up_pull s]

lemma ric_pull :
    evMatrix ρ w.ric = R * ricci t z * Rᵀ := by
  ext a b
  change ρ (w.ric a b) = _
  rw [ric, map_sum]
  calc
    _ = ∑ c, ∑ d, ∑ i, ρ (w.up c b a d) * R d i * R⁻¹ i c := by
          tensor_linear [(q.frame s).rf]
    _ = _ := by tensor_linear unfolding [ricci] [q.up_pull s, (q.frame s).fr]

lemma vacuum (h : w.ric = 0) : ricci t z = 0 := by
  apply (q.frame s).pull_zero
  rw [← q.ric_pull, h]
  ext
  exact map_zero ρ

lemma sc_pull : ρ w.sc = scalar t z := by
  simp only [sc, map_sum, map_mul]
  tensor_linear unfolding [scalar, evMatrix] [q.ric_pull s, (q.frame s).inverse]

lemma ein_pull (a b) :
    ρ (w.ein a b) = ∑ i, ∑ j, einstein t z i j * R a i * R b j := by
  have hal : ρ half = 1 / 2 := (e s).commutes _
  simp only [ein, map_sub, map_mul, hal, q.sc_pull]
  tensor_linear unfolding [einstein, evMatrix] [q.ric_pull s, q.gram s]

lemma sound : w.Sound := by
  refine ⟨q.toFits, ?_, ?_, ?_, ?_⟩
  · intro a b i j
    refine q.dense fun r => ?_
    rw [map_neg, q.lo_pull, q.lo_pull]
    tensor_linear [(q.met2 r).riemann_skew_right]
  · intro a b i j
    refine q.dense fun r => ?_
    rw [map_neg, q.lo_pull, q.lo_pull]
    tensor_linear [(q.met2 r).riemann_skew_left]
  · intro a b i j
    refine q.dense fun r => ?_
    rw [q.lo_pull, q.lo_pull]
    tensor_linear [(q.met2 r).riemann_swap, (q.met2 r).riemann_skew_left]
  · intro b
    refine q.dense fun r => ?_
    have pull := q.cov_pull r w.ein (einstein t) (fun _ _ _ => q.ein_pull ..)
      (((q.met r).einstein_contDiffAt (s := 1) (by decide)).differentiableAt (by decide))
    simp only [Web.div, map_sum, map_mul, map_zero]
    tensor_linear unfolding [evMatrix, Coord.div]
      [pull, (q.frame r).inverse, (q.met r).div_einstein]

end Projects
end Web

/-! ## Screen contractions -/

/-- Symmetry of a screen tensor. -/
def Sym {B : Type} (x : Two B) := ∀ i j, x i j = x j i

lemma sumD_as_sum {B : Type} [AddCommMonoid B] (x : Two B) :
    sumD x = ∑ i, x i i := by rw [Fin.sum_univ_two]; rfl

lemma Diff.rd (d : Diff A) (i j) : d (rd i j) = 0 := by
  unfold Cassette.rd
  split
  · exact d.one
  · exact map_zero _

meta section
open Lean TensorLinear

/-- Shorthand for screen tensor calculations.

`lace [expansions] [rules]` expands the goal and listed rule terms with simp, to
scalar equations (including basic contractions and Diff through products); then
`tensor_linear`, using those rules and recognizing the Kronecker deltas and 1/2.
Both lists optional trailing; optional `degree` before expansions as in tensor_linear. -/
scoped syntax "lace" (&" degree " num)?
  (" [" term,* "]" (" [" triggerRule,* "]")?)? : tactic

macro_rules
| `(tactic| lace $[degree $deg]? $[[$lem,*] $[[$rs,*]]?]?) => do
  let ls := (lem.map (·.getElems)).getD #[]
  let mut hs := #[]
  let mut names := #[]
  let mut rules := #[]
  for r in (rs.join.map (·.getElems)).getD #[] do
    let `(triggerRule| $t $[=> [$ts,*]]?) := r | Macro.throwUnsupported
    let n := mkIdent (← MonadQuotation.addMacroScope (Name.mkSimple s!"rule{hs.size}"))
    hs := hs.push (← `(tactic| have $n:ident := $t))
    names := names.push n
    rules := rules.push (← `(triggerRule| $n:ident $[=> [$ts,*]]?))
  let finish ← `(tactic|(
    simp (config := {failIfUnchanged := false}) only [
      funext_iff, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, sumD_as_sum, flp, rows, innerR, dotR, outer, contract,
      mv, mm, Sym, map_sum, map_add, map_sub, map_neg, map_zero, Diff.mul, Diff.one,
      Diff.nat, Diff.rd, Diff.half, $[$ls:term],*
    ] at $[$names:ident]* ⊢
    <;> tensor_linear over ℝ $[degree $deg]? unfolding [rd, half, id4] [$rules,*]))
  return ← hs.foldrM (fun h tac => `(tactic| ($h:tactic; $tac:tactic))) finish

end

section Surface

variable {H x y : Two A}

lemma sym_symB (x : Two A) : Sym (symB x) := by lace [symB]

lemma Sym.symB (s : Sym x) : symB x = x := by lace [Cassette.symB] [s]

lemma Sym.adjB (s : Sym H) : Sym (adjB H) := by lace [Cassette.adjB] [s]

lemma sym_rd : Sym (rd : Two A) := by lace

lemma sym_tf (H x : Two A) : Sym (tf H x) := by
  lace [tf] [sym_symB H, sym_symB x]

lemma adjB_rd : adjB (rd : Two A) = rd := by lace [adjB]
lemma detB_rd : detB (rd : Two A) = 1 := by lace [detB, adjB]

lemma trace_det (s : Sym H) :
    contract (adjB H) H = 2 * detB H := by lace [detB] [s]

lemma trace_tf (s : Sym H) (x : Two A) :
    contract (adjB H) (tf H x) = 0 := by lace [tf] [s.symB, trace_det s]

lemma det_pair (x y : Two A) :
    (∑ i, ∑ j, adjB x i j * y j i) = ∑ i, ∑ j, x i j * adjB y j i := by lace [adjB]

lemma det_deriv (d : Diff A) (x : Two A) :
    d (detB x) = ∑ i, ∑ j, adjB x i j * d (x j i) := by lace [detB, adjB]

lemma det_deriv_sym (d : Diff A) (s : Sym H) :
    d (detB H) = ∑ i, ∑ j, adjB H i j * d (H i j) := by
  lace [] [det_deriv d H, s.adjB]

lemma two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · left; rfl
  · right; rfl

omit [Algebra ℝ A] in
lemma adj_entries (x : Two A) :
    adjB x 0 0 = x 1 1 ∧ adjB x 0 1 = - x 0 1 ∧ adjB x 1 0 = - x 1 0 ∧ adjB x 1 1 = x 0 0 := by
  simp only [adjB, rd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ite_eq_right (by decide : (1:Fin 2) ≠ 0),
    ite_eq_right (by decide : (0:Fin 2) ≠ 1), ↓reduceIte, mul_one, sumD, add_sub_cancel_left,
    add_sub_cancel_right, mul_zero, zero_sub, and_self]

omit [Algebra ℝ A] in
lemma mul_adj' (x : Two A) (i j) :
    mm x (adjB x) i j = (x 0 0 * x 1 1 - x 0 1 * x 1 0) * rd i j := by
  change (x i 0 * adjB x 0 j + x i 1 * adjB x 1 j = _)
  rcases two_cases i with rfl|rfl <;> rcases two_cases j with rfl|rfl <;>
    simp only [adj_entries, rd, ite_eq_right (by decide : (1:Fin 2) ≠ 0),
      ite_eq_right (by decide : (0:Fin 2) ≠ 1), ↓reduceIte] <;>
    ring

lemma det_formula (x : Two A) : detB x = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
  lace [detB] [mul_adj' x]

lemma mul_adj (x : Two A) : mm x (adjB x) = detB x • rd := by
  rw [det_formula]
  exact funext fun _ => funext (mul_adj' x _)

/-- Unimodular screen metric; positivity not needed for the calculations. -/
structure Surface (H : Two A) : Prop where
  symm : Sym H
  det : detB H = 1

lemma surface_rd : Surface (rd : Two A) := ⟨sym_rd, detB_rd⟩

namespace Surface

variable (h : Surface H)
include h

lemma invsym : Sym (adjB H) := h.symm.adjB

lemma inv : mm H (adjB H) = rd := by rw [mul_adj, h.det, one_smul]

lemma trace : contract (adjB H) H = 2 := by rw [trace_det h.symm, h.det, mul_one]

lemma tf_eq (x : Two A) :
    tf H x = symB x - (half * contract (adjB H) x) • H := by
  rw [tf, h.symm.symB, h.det]
  lace [symB] [h.invsym]

lemma dtrace (d : Diff A) : ∑ i, ∑ j, adjB H i j * d (H i j) = 0 := by
  rw [← det_deriv_sym d h.symm, h.det, d.one]

/-- Derivative of inverse. -/
lemma dinv (d : Diff A) (i j) :
    d (adjB H i j) = -∑ a, ∑ b, adjB H i a * adjB H b j * d (H a b) := by
  have eq (i j) : d (mm H (adjB H) i j) = d (rd i j) := by rw [h.inv]
  lace [] [h.symm, h.invsym, h.inv, eq]

end Surface

/-! Two-dimensional identities. -/

lemma cycle (x : Two A) (s : ∀ i j, x i j = -x j i) (v : Row A) (i j k) :
    x i j * v k + x j k * v i + x k i * v j = 0 := by
  obtain h|h|h : i = j ∨ j = k ∨ k = i := by omega
  all_goals subst_vars; lace [] [s]

/-- A skew tensor in the first two slots is determined by a trace. -/
lemma Surface.skew (h : Surface H) (t : Three A) (s : ∀ i j k, t i j k = -t j i k)
    (i j k) : t i j k =
      (∑ a, ∑ b, t a j b * adjB H a b) * H i k -
      (∑ a, ∑ b, t a i b * adjB H a b) * H j k := by
  have eq (i j a k b) :
      t i j b * H a k + t j a b * H i k + t a i b * H j k = 0 :=
    cycle (fun i j => t i j b) (fun _ _ => s _ _ b) (fun i => H i k) ..
  lace [] [eq => [2], s, h.symm, h.inv]

/-- A curvature-type tensor (skew pairs suffice) has Ricci proportional to the metric. -/
lemma Surface.gauss_trace (h : Surface H) (t : Two (Two A))
    (s : ∀ i j k l, t i j k l = -t j i k l)
    (r : ∀ i j k l, t i j k l = -t i j l k)
    (x : Two A)
    (hx : ∀ i j, (∑ a, ∑ b, t a i j b * adjB H a b) = x i j) :
    x = (half * contract (adjB H) x) • H := by
  have eq (i j k l) : t i j k l = x j k * H i l - x i k * H j l := by
    rw [← hx, ← hx]
    exact h.skew (fun i j l => t i j k l) (fun _ _ _ => s ..) ..
  -- Trace a permutation instead, using the other antisymmetry.
  lace [] [eq => [0,2], s, r, h.symm, h.invsym, h.inv, hx]

lemma Surface.shear_product (h : Surface H) (sx : Sym x) (sy : Sym y)
    (tx : contract (adjB H) x = 0) (ty : contract (adjB H) y = 0) :
    mm x (mm (adjB H) y) + mm y (mm (adjB H) x) = contract (raise H x) y • H := by
  -- Apply Gauss to a Kulkarni-Nomizu product.
  let t (a i j b) := x i b * y a j + y i b * x a j -
    (x i j * y a b + y i j * x a b)
  refine (h.gauss_trace t ?_ ?_ _ ?_).trans ?_
  · lace [t]
  · lace [t]
  · lace [t] [tx, ty, h.invsym]
  · lace [raise] [h.invsym, sx, sy]

lemma shear_square (s : Sym x) (t : sumD x = 0) :
    mm x x = (half * contract x x) • rd := by
  have t' : contract (adjB rd) x = 0 := by lace [adjB_rd] [t]
  lace [raise, adjB_rd] [surface_rd.shear_product s s t' t']

end Surface

/-! ## Null frame calculations

Now specialize to null directions L,N with L affine geodesic, and a
two-dimensional screen, indices i,j,k, with metric H.

We'll get the Ricci tensor in this generality. In particular:
* `ric_LL` (Raychaudhuri), `ric_LE` and the corresponding N equations.
* `ric_EE`, including Gauss curvature with a round-curvature term in the
  application (here more generally an arbitrary rotation term).
* Bianchi in a form for propagating the supplementary equations.

Later we'll interpret these in the Bondi hierarchy. -/

section Indices

def L : Fin 4 := 0
def N : Fin 4 := 1
def E (i : Fin 2) : Fin 4 := i.succ.succ

variable {B : Type}

def cells (a b : B) (x : Row B) : Vct B :=
  Fin.cons a (Fin.cons b x)

lemma cells_L (a b : B) (x : Row B) : cells a b x L = a := rfl
lemma cells_N (a b : B) (x : Row B) : cells a b x N = b := rfl
lemma cells_E (a b : B) (x : Row B) (i) : cells a b x (E i) = x i := rfl

@[elab_as_elim] lemma cases4 {motive : Fin 4 → Prop} (l : motive L) (n : motive N)
    (e : ∀ i, motive (E i)) : ∀ a, motive a :=
  Fin.cases l (Fin.cases n e)

lemma sum4 [AddCommMonoid B] (f : Vct B) : ∑ a, f a = f L + f N + ∑ i, f (E i) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, add_assoc]
  rfl

end Indices

/-- A 2+2 block matrix; specify by rows. -/
def blocks (ll ln : A) (le : Row A) (nl nn : A) (ne el en : Row A) (ee : Two A) : Sq A :=
  cells (cells ll ln le) (cells nl nn ne) (fun i => cells (el i) (en i) (ee i))

def nullMat (H : Two A) := blocks 0 (-1) 0 (-1) 0 0 0 0 H

omit [Algebra ℝ A] in
lemma id_blocks : (id4 : Sq A) = blocks 1 0 0 0 1 0 0 0 rd := by
  funext a b
  cases a using cases4 <;> cases b using cases4 <;> try rfl
  simp only [id4, blocks, cells_E, rd]
  simp only [E, Fin.succ_inj]

omit [Algebra ℝ A] in
lemma nullMat_symm {H : Two A} (s : Sym H) (a b) : nullMat H a b = nullMat H b a := by
  cases a using cases4 <;> cases b using cases4 <;> try rfl
  exact s ..

lemma Surface.null_inv {H : Two A} (h : Surface H) (a b) :
    ∑ k, nullMat H a k * nullMat (adjB H) k b = id4 a b := by
  rw [sum4, id_blocks]
  cases a using cases4 <;> cases b using cases4 <;>
    simp only [nullMat, blocks, cells_L, cells_N, cells_E, Pi.zero_apply, zero_mul, mul_zero,
      Finset.sum_const_zero, neg_mul_neg, add_zero, zero_add, one_mul]
  lace [] [h.inv]

/-- Null connection coefficients for the calculations. See `web` for the table. -/
structure Wing (A : Type) [CommRing A] [Algebra ℝ A] where
  H : Two A
  d : Vct (Diff A)
  /-- Screen connection matrices (input, output). -/
  C : Vct (Two A)
  X : Two A
  Y : Two A
  Z : Row A
  W : Row A
  h : Row A
  κ : A
  /-- Rotation term on the screen. -/
  turn : Sq (Two A)

namespace Wing

variable (u : Wing A)

def alpha := cells 0 (-u.κ) u.Z
def chi := cells 0 (-u.Z) u.X
def tau := cells u.W u.h u.Y

/-- Connection:
* ∇ₐL = αₐ L + (χₐ)♯
* ∇ₐN = −αₐ N + (τₐ)♯
* ∇ₐEᵢ = (τₐ)ᵢ L + (χₐ)ᵢ N + (Cₐ)ᵢʲ Eⱼ
where χ on (L,N,screen) is (0,−Z,X), τ is (W,h,Y), α is (0,−κ,Z). -/
def web : Web A where
  d := u.d
  g := nullMat u.H
  h := nullMat (adjB u.H)
  c a := blocks (u.alpha a) 0 (mv (adjB u.H) (u.chi a))
    0 (-u.alpha a) (mv (adjB u.H) (u.tau a))
    (u.tau a) (u.chi a) (u.C a)
  rot a b := blocks 0 0 0 0 0 0 0 0 (u.turn a b)

lemma web_table :
    u.web.d = u.d ∧
    u.web.g = nullMat u.H ∧
    u.web.h = nullMat (adjB u.H) ∧
    u.web.c = (fun a => blocks (u.alpha a) 0 (mv (adjB u.H) (u.chi a))
      0 (-u.alpha a) (mv (adjB u.H) (u.tau a))
      (u.tau a) (u.chi a) (u.C a)) ∧
    u.web.rot = fun a b => blocks 0 0 0 0 0 0 0 0 (u.turn a b) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

structure Fits : Prop extends Surface u.H where
  xs : Sym u.X
  ys : Sym u.Y
  cs (i j k) : u.C (E i) j k = u.C (E j) i k
  metric (a i j) : u.d a (u.H i j) = mm (u.C a) u.H i j + mm (u.C a) u.H j i

structure Sound : Prop extends u.Fits where
  good : u.web.Sound

meta section
open TensorLinear

/-- `lace` with 4-sums split and null tables opened. -/
scoped macro "fan" " [" ls:term,* "]" " [" rs:triggerRule,* "]" : tactic =>
  `(tactic| lace [sum4, cells_L, cells_N, cells_E, blocks, nullMat, web_table,
      alpha, chi, tau, mul_zero, zero_mul, mul_one, one_mul, sub_zero, zero_sub,
      add_zero, zero_add, neg_zero, neg_neg, Finset.sum_const_zero, $ls,*]
    [$rs,*])

end

namespace Fits
variable {u} (p : u.Fits)
include p

lemma lc (a) : u.web.lc a =
    blocks 0 (-u.alpha a) (u.chi a)
      (u.alpha a) 0 (u.tau a)
      (-u.chi a) (-u.tau a) (mm (u.C a) u.H) := by
  funext b c
  cases b using cases4 <;> cases c using cases4 <;>
    fan [Web.lc] [p.inv, p.symm]

lemma fits : u.web.Fits := by
  refine ⟨nullMat_symm p.symm, nullMat_symm p.invsym, p.null_inv, ?_⟩
  intro a b c
  cases b using cases4 <;> cases c using cases4 <;> fan [p.lc] [p.metric]

end Fits

lemma br_LE (i) : u.web.br L (E i) =
    cells (u.W i - u.Z i) 0 (u.C L i - mv (adjB u.H) (u.X i)) := by
  funext a; cases a using cases4 <;> fan [Web.br] []

lemma br_NE (i) : u.web.br N (E i) =
    cells (u.h i) 0 (u.C N i - mv (adjB u.H) (u.Y i)) := by
  funext a; cases a using cases4 <;> fan [Web.br] []

lemma br_LN : u.web.br L N =
    cells u.κ 0 (mv (adjB u.H) (u.W + u.Z)) := by
  funext a; cases a using cases4 <;> fan [Web.br] []

lemma Fits.br_EE {u : Wing A} (p : u.Fits) (i j) : u.web.br (E i) (E j) = 0 := by
  funext a; cases a using cases4 <;> fan [Web.br] [p.xs, p.ys, p.cs]

end Wing

section Screen

/-- Covariant derivative on screen covectors, in one direction. -/
def covR (d : Diff A) (C : Two A) (x : Row A) : Row A :=
  fun i => d (x i) - mv C x i

def covB (d : Diff A) (C x : Two A) : Two A :=
  fun i j => d (x i j) - mm C x i j - mm C (flp x) j i

def tr (H x : Two A) := contract (adjB H) x
def dot (H : Two A) (x y : Row A) := innerR x (mv (adjB H) y)
def prod (H x y : Two A) := mm x (mm (adjB H) y)
def both (H x y : Two A) := contract (raise H x) y

lemma Surface.trace_cov {H : Two A} (p : Surface H) {d : Diff A} {C : Two A}
    (met : ∀ i j, d (H i j) = mm C H i j + mm C H j i)
    (x : Two A) : tr H (covB d C x) = d (tr H x) := by
  lace [tr, covB] [p.dinv d, met, p.inv, p.symm, p.invsym]

end Screen

namespace Wing

variable (u : Wing A)

def nab (a) := covR (u.d a) (u.C a)
def nabB (a) := covB (u.d a) (u.C a)
def trX := tr u.H u.X
def trY := tr u.H u.Y
def divX (x : Two A) (i) := ∑ j, ∑ k, adjB u.H j k * u.nabB (E j) x i k

local notation "R" => u.web.lo

namespace Fits

variable {u} (p : u.Fits)
include p

lemma trace_nabB (a) (x) :
    tr u.H (u.nabB a x) = u.d a (tr u.H x) :=
  p.trace_cov (p.metric a) x

/-! Master formulas: exterior structure equations for the normal connection and
normal-screen coefficients. -/

lemma normal (a b) :
    -R a b L N =
    u.d a (u.alpha b) - u.d b (u.alpha a) -
    (∑ c, u.web.br a b c * u.alpha c) +
    dot u.H (u.tau a) (u.chi b) - dot u.H (u.tau b) (u.chi a) := by
  rw [p.fits.lo_formula]
  fan [Web.halfLo, p.lc, dot] []

lemma screen_L (a b j) :
    R a b L (E j) = u.nab a (u.chi b) j - u.nab b (u.chi a) j -
      (∑ c, u.web.br a b c * u.chi c j) +
      u.alpha b * u.chi a j - u.alpha a * u.chi b j := by
  rw [p.fits.lo_formula]
  fan [Web.halfLo, p.lc, nab, covR] [p.inv]

lemma screen_N (a b j) :
    R a b N (E j) = u.nab a (u.tau b) j - u.nab b (u.tau a) j -
      (∑ c, u.web.br a b c * u.tau c j) -
      u.alpha b * u.tau a j + u.alpha a * u.tau b j := by
  rw [p.fits.lo_formula]
  fan [Web.halfLo, p.lc, nab, covR] [p.inv]

lemma ray_L (i j) :
    R L (E i) L (E j) = u.nabB L u.X i j + prod u.H u.X u.X i j := by
  rw [p.screen_L]
  fan [br_LE, nab, nabB, covR, covB, prod] [p.invsym]

lemma ray_N (i j) :
    R N (E i) N (E j) =
      u.nabB N u.Y i j + prod u.H u.Y u.Y i j - u.κ * u.Y i j -
      u.nab (E i) u.h j - u.h i * u.W j - u.Z i * u.h j := by
  rw [p.screen_N]
  fan [br_NE, nab, nabB, covR, covB, prod] [p.invsym]

lemma cross (i j) :
    R L (E i) N (E j) = u.nabB L u.Y i j + prod u.H u.X u.Y i j -
      u.nab (E i) u.W j - u.W i * u.W j := by
  rw [p.screen_N]
  fan [br_LE, nab, nabB, covR, covB, prod] [p.invsym]

lemma codazzi_L (i j k) :
    R (E i) (E j) L (E k) =
      u.nabB (E i) u.X j k - u.nabB (E j) u.X i k + u.Z j*u.X i k - u.Z i*u.X j k := by
  rw [p.screen_L]
  fan [p.br_EE, nab, nabB, covR, covB] [p.cs]

lemma codazzi_N (i j k) :
    R (E i) (E j) N (E k) =
      u.nabB (E i) u.Y j k - u.nabB (E j) u.Y i k - u.Z j*u.Y i k + u.Z i*u.Y j k := by
  rw [p.screen_N]
  fan [p.br_EE, nab, nabB, covR, covB] [p.cs]

lemma normal_L (i) :
    -R L (E i) L N =
      u.nab L u.Z i + dot u.H (u.X i) (u.Z + u.W) := by
  rw [p.normal]
  fan [br_LE, nab, covR, dot] [p.invsym]

lemma normal_N (i) :
    -R N (E i) L N =
      u.nab N u.Z i + u.d (E i) u.κ + 2 * dot u.H (u.Y i) u.Z + dot u.H (u.X i) u.h := by
  rw [p.normal]
  fan [br_NE, nab, covR, dot] [p.invsym]

end Fits

/-- Screen intrinsic curvature half (to antisymmetrize in i,j). -/
def halfScreen (i j k l) :=
  u.d (E i) (u.C (E j) k l) + ∑ m, u.C (E j) k m * u.C (E i) m l

def intrinsic (j k) :=
  ∑ i, (u.halfScreen i j k i - u.halfScreen j i k i - u.turn (E i) (E j) k i)

def K := half * tr u.H u.intrinsic

/-- Screen part of spacetime Ricci on screen slots. -/
def gauss (j k) := ∑ i, ∑ l, R (E i) (E j) (E k) (E l) * adjB u.H i l

namespace Fits

variable {u} (p : u.Fits)
include p

lemma gauss_up (j k) :
    u.gauss j k = ∑ i, u.web.up (E i) (E j) (E k) (E i) := by
  unfold gauss
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← p.fits.lo_up]
  fan [] [p.invsym]

lemma gauss_intrinsic :
    u.gauss = u.intrinsic + (u.trX • u.Y + u.trY • u.X) -
      (prod u.H u.X u.Y + prod u.H u.Y u.X) := by
  funext j k
  rw [p.gauss_up]
  fan [Web.up, p.br_EE, Web.halfUp, intrinsic, halfScreen, trX, trY, tr, prod]
    [p.invsym, p.xs, p.ys]

lemma gauss_tr :
    half * tr u.H u.gauss = u.K + u.trX * u.trY - both u.H u.X u.Y := by
  rw [p.gauss_intrinsic]
  lace [K, trX, trY, tr, prod, both, raise] [p.invsym, p.xs, p.ys]

end Fits

namespace Sound
variable {u} (p : u.Sound)
include p

lemma gauss_eq :
    u.gauss = (u.K + u.trX * u.trY - both u.H u.X u.Y) • u.H := by
  rw [← p.gauss_tr]
  exact p.gauss_trace (fun i j k l => R (E i) (E j) (E k) (E l))
    (fun _ _ _ _ => p.good.left ..) (fun _ _ _ _ => p.good.right ..) _ (fun _ _ => rfl)

lemma ric_split (a b) :
    u.web.ric a b = -R L b a N - R N b a L + ∑ i, ∑ j, R (E i) b a (E j) * adjB u.H i j := by
  rw [p.good.ric_lo]
  fan [] [p.invsym]

lemma ric_EE (i j) :
    u.web.ric (E i) (E j) =
      R L (E i) N (E j) + R L (E j) N (E i) + u.gauss i j := by
  rw [p.good.ric_symm, p.ric_split, p.good.right L (E i) (E j) N,
      p.good.pair N (E i) (E j) L, p.good.left (E j) L]
  rw [neg_neg, sub_neg_eq_add]
  rfl

lemma ric_L (a) :
    u.web.ric L a = -R L a L N + ∑ i, ∑ j, R (E i) a L (E j) * adjB u.H i j := by
  rw [p.ric_split]
  have h : R N a L L = 0 := by tensor_linear over ℝ [p.good.right N a L L]
  rw [h, sub_zero]

lemma ric_N (a) :
    u.web.ric N a = R N a L N + ∑ i, ∑ j, R (E i) a N (E j) * adjB u.H i j := by
  rw [p.ric_split]
  have h : R L a N N = 0 := by tensor_linear over ℝ [p.good.right L a N N]
  rw [h, neg_zero, zero_sub, p.good.right N a N L, neg_neg]

lemma ric_LL : u.web.ric L L = -u.d L u.trX - both u.H u.X u.X := by
  rw [p.ric_L]
  unfold trX
  rw [← p.trace_nabB]
  lace [tr, prod, both, raise]
    [p.good.left L L L N, fun i j => p.good.left (E i) L L (E j),
      p.ray_L, p.xs, p.invsym]

lemma ric_NN :
    u.web.ric N N = -u.d N u.trY - both u.H u.Y u.Y + u.κ*u.trY +
      tr u.H (fun i => u.nab (E i) u.h) + dot u.H u.h (u.W + u.Z) := by
  rw [p.ric_N]
  unfold trY
  rw [← p.trace_nabB]
  lace [tr, prod, both, raise, dot]
    [p.good.left N N L N, fun i j => p.good.left (E i) N N (E j),
      p.ray_N, p.ys, p.invsym]

lemma ric_LE (i) :
    u.web.ric L (E i) =
      u.nab L u.Z i + dot u.H (u.X i) u.W + u.divX u.X i -
      u.d (E i) u.trX + u.Z i * u.trX := by
  rw [p.ric_L, p.normal_L]
  unfold trX
  rw [← p.trace_nabB]
  lace [tr, dot, divX] [p.codazzi_L, p.invsym]

lemma ric_NE (i) :
    u.web.ric N (E i) =
      -u.nab N u.Z i - u.d (E i) u.κ - dot u.H (u.Y i) u.Z - dot u.H (u.X i) u.h +
      u.divX u.Y i - u.d (E i) u.trY - u.Z i * u.trY := by
  rw [p.ric_N]
  unfold trY
  rw [← p.trace_nabB]
  lace [tr, dot, divX] [p.normal_N, p.codazzi_N, p.invsym]

end Sound

/-! ### Supplementary equations -/

lemma trace4 (x : Sq A) :
    (∑ a, ∑ b, u.web.h a b * x a b) =
    -x L N - x N L + ∑ i, ∑ j, adjB u.H i j * x (E i) (E j) := by
  fan [] []

lemma div_split (x : Sq A) (a) :
    u.web.div x a =
      -u.web.cov x L N a - u.web.cov x N L a +
      ∑ i, ∑ j, adjB u.H i j * u.web.cov x (E i) (E j) a :=
  u.trace4 (fun i j => u.web.cov x i j a)

/-- Solutions of the main Ricci equations. -/
structure Main : Prop extends u.Sound where
  ll : u.web.ric L L = 0
  le_ (i) : u.web.ric L (E i) = 0
  ee (i j) : u.web.ric (E i) (E j) = 0

def ln := u.web.ric L N
def nn := u.web.ric N N
def ne (i) := u.web.ric N (E i)

namespace Main

variable {u} (p : u.Main)
include p

lemma sc : u.web.sc = -(2 * u.ln) := by
  rw [Web.sc, trace4, p.good.ric_symm N L]
  simp only [p.ee, mul_zero, Finset.sum_const_zero, ln]
  ring

lemma ric : u.web.ric = blocks 0 u.ln 0 u.ln u.nn u.ne 0 u.ne 0 := by
  funext a b
  cases a using cases4 <;> cases b using cases4 <;> try rfl
  · exact p.ll
  · exact p.le_ _
  · exact p.good.ric_symm ..
  · rw [p.good.ric_symm, p.le_]; rfl
  · exact p.good.ric_symm ..
  · exact p.ee ..

lemma ein : u.web.ein = blocks 0 0 0 0 u.nn u.ne 0 u.ne (u.ln • u.H) := by
  funext a b
  rw [Web.ein, p.sc, p.ric]
  have hal : half * -(2 * u.ln) = -u.ln := by lace
  rw [hal, neg_mul, sub_neg_eq_add]
  cases a using cases4 <;> cases b using cases4 <;>
    simp only [web_table, nullMat, blocks, cells_L, cells_N, cells_E,
      Pi.zero_apply, Pi.smul_apply, mul_zero, mul_neg_one, add_zero, add_neg_cancel, zero_add,
      smul_eq_mul]

lemma transport_L : u.trX * u.ln = 0 := by
  rw [← neg_eq_zero, ← p.good.div_ein L, p.ein, div_split]
  fan [Web.cov, trX, tr] [p.inv, p.symm, p.invsym]

lemma transport_E (hl : u.ln = 0) (i) :
    u.nab L u.ne i + dot u.H (u.X i) u.ne + u.trX * u.ne i = 0 := by
  rw [← neg_eq_zero, ← p.good.div_ein (E i), p.ein, hl, zero_smul, div_split]
  fan [Web.cov, trX, tr, nab, covR, dot] [p.invsym, p.xs]

lemma transport_N (hl : u.ln = 0) (he : u.ne = 0) :
    u.d L u.nn + u.trX * u.nn = 0 := by
  rw [← neg_eq_zero, ← p.good.div_ein N, p.ein, hl, zero_smul, he, div_split]
  fan [Web.cov, trX, tr] []

lemma vacuum (hl : u.ln = 0) (he : u.ne = 0) (hn : u.nn = 0) : u.web.ric = 0 := by
  rw [p.ric, hl, he, hn]
  funext a b
  cases a using cases4 <;> cases b using cases4 <;> rfl

end Main
end Wing

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Ric
