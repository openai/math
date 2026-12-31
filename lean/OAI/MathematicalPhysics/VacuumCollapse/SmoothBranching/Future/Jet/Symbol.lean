module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Jets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Jet.Frame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureJDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curvature jet variations and the spin-two span calculation

This file proves the static calculation inputs `JetAPI` to the prescription
theorem. The naturality and completeness of the readings as intrinsic jet
coordinates are handled separately (in `Future.Jet.Frame`).

The central task is to prove rank by giving a spanning set of tests for
the linearized readings. This is the **single-event** calculation. We test
on metric variations vanishing to some high order like a plane wave with
null wave covector, with aperture as small as desired; this is because
elsewhere one has to arrange that the wave is realizable, that it misses
other world lines, and that position/frame variations are negligible.

This marker of rank is a principal-symbol condition. It only depends on
the top derivatives of the readings. Testing on vanishing-order `q+2`
gives a universal formula at order `q`, zero at lower orders; higher orders
need not be controlled here (triangularity).

We first do the pure algebra, a lowering/sliding calculation
on rotations. Then we connect it to the jet derivatives.

## Span calculation (`Rotation`)

The angular dependence of plane-wave symbols at any one derivative order.
This is the finite-dimensional heart of the one-event curvature-jet rank
lemma used for the prescription theorem (Part 2 of "Smooth futures").

We use an elementary real lowering argument. Here is the core calculation.
Take plane waves with null covectors proportional to `(1,n)`, for unit spatial
directions `n` in an arbitrary open patch. Work on screens, meaning oriented
orthonormal frames `(n,a,b)`. For a spatial STF tensor `T` of rank `l+2`, let

    P(T) = T(n^l,a,a) - T(n^l,b,b)
    C(T) = 2 T(n^l,a,b)
    S(T) = (P(T), C(T))

on these screens; powers denote repetition.

Test against the two transverse polarizations `aa-bb` and `ab+ba` (last two
slots). The values of an annihilating functional on the two tests are, up to
an overall scalar,

    ∑_l (S(E_l) + J S(M_l))     with J(u,v) = (v,-u),

where `E_l,M_l` are the STF tensor components of the functional at this order.
Indeed the spatial derivative slots give `n`, the electric part copies the
polarization, and the magnetic part exchanges the two polarizations with
a sign. The STF projection can be dropped since we pair with STF tensors.
See `test_screen`.

We prove in `mixed` that if this vanishes, all `E_l,M_l` vanish. Write `X,Y` for
rotation derivatives (tilt `n` towards `a,b`, respectively). Use spin lowering

    L(u,v) = (X u + Y v, X v - Y u),

which commutes with `J`. Then

    L S(T)   = -(l+4) (T(n^{l+1},a), T(n^{l+1},b)),
    L^2 S(T) = (l+4)(l+3) (T(n^{l+2}), 0).

These are product rules plus tracelessness (for example, in `XP+YC`, when
the derivative hits any of the `l` slots, we get a sum with `aaa` and `abb`
slots; they add up to minus the component with `ann`). Thus applying `L^2`
to our vanishing sum separates the electric and magnetic terms, and leaves
only scalar spherical harmonics `T(n^{l+2})`. The degrees now separate as
well: these are eigenvectors (or zero) for `X^2+Y^2` with eigenvalues
`-(l+2)(l+3)`, all distinct. So all the tensors vanish by homogeneity and
polarization, working entirely on the open patch.

`span` gives the criterion in the form needed for the jet API. Instead of
evaluating one order in isolation, allow arbitrary higher-order readings for
the same test. This doesn't affect the argument by triangularity (the dual
at higher orders being already detected). Also the aperture for the null
covectors may be given relative to the coordinates, not the chosen observer
frame; these are easily related.

## Metric variations (`Variation`)

We show smooth dependence and secant convergence for the coordinate
expressions (allowing arbitrary smooth variations).

Then we apply the phase-vanishing calculus `PhaseAux.Var`.
When varying the metric by `φ^(q+2) A`, take a vanishing phase with null
gradient at the point and transverse trace-free polarization there. The
Ricci symbol vanishes and thus Weyl has the same symbol as Riemann.
Weyl starts varying at order `q`; each covariant derivative drops one
phase factor and inserts a wave-covector slot (`iterate`). So readings
of order less than `q` are unchanged, while at that order the change is
linear in the polarization. In particular this gives the effect for
the linearized operator (`profile`), completing the rank criterion.

Similarly, readings through order `m` are unchanged by perturbations of
order `m+3` (no symbol hypotheses needed).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Jet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix TensorRing.Gen

/-- Wrapper for STF tensors, for simpler instances. -/
def STF (l : ℕ) := ↥(stf l)

instance (l : ℕ) : NormedAddCommGroup (STF l) :=
  (inferInstance : NormedAddCommGroup (stf l))

instance (l : ℕ) : InnerProductSpace ℝ (STF l) :=
  (inferInstance : InnerProductSpace ℝ (stf l))

def tracefree (l : ℕ) : Tensor l →L[ℝ] STF l := project l

abbrev Space' (m : ℕ) := PiLp 2 (fun i : Index m => STF i.2.1.val)

def decode' (m : ℕ) : Readings m ≃ₗᵢ[ℝ] Space' m := LinearIsometryEquiv.refl ..

lemma projected_eq (m : ℕ) (c : Word → T4 4) :
    projected m c = (decode' m).symm (WithLp.toLp 2 fun i =>
      tracefree _ (raw c i.1.val i.2.1.val i.2.2)) := rfl

section
namespace Rotation
open scoped RealArith

open _root_.Set _root_.Filter
open scoped _root_.Matrix Topology

/-! ## Radial polynomials -/

abbrev Coeff (d : ℕ) := (Fin d → Fin 3) → ℝ

variable {d l : ℕ}

def Sym (T : Coeff d) : Prop :=
  ∀ i j s, T (s ∘ Equiv.swap i j) = T s

def cut (T : Coeff (d + 1)) (i : Fin 3) : Coeff d := fun s => T (Fin.cons i s)

lemma Sym.cut {T : Coeff (d + 1)} (h : Sym T) (i) : Sym (Rotation.cut T i) := by
  intro j k s
  unfold Rotation.cut
  rw [← h j.succ k.succ (Fin.cons i s)]
  congr 1
  funext z
  cases z using Fin.cases
  · simp [Equiv.swap_apply_def, Ne.symm (Fin.succ_ne_zero _)]
  · simp [Equiv.swap_apply_def]
    split_ifs <;> rfl

lemma cut_swap {T : Coeff (d + 2)} (h : Sym T) (i j) :
    cut (cut T i) j = cut (cut T j) i := by
  funext s
  unfold cut
  rw [← h 0 1 (Fin.cons j (Fin.cons i s))]
  congr 1
  funext z
  cases z using Fin.cases
  · simp
  · rename_i z; cases z using Fin.cases
    · simp
    · rename_i z
      have hz : z.succ.succ ≠ 1 := Fin.succ_injective _ |>.ne (Fin.succ_ne_zero _)
      simp [Equiv.swap_apply_def, hz]

def coef (T : STF l) : Coeff (l + 2) := T.val

lemma coef_sym (T : STF l) : Sym (coef T) := by
  have h : ∀ s i, coef T (s ∘ Equiv.swap i 1) = coef T s := T.property.1
  intro i j s
  by_cases hj : j = 1
  · rw [hj, h]
  by_cases hij : j = i
  · simp [hij]
  rw [← Equiv.swap_mul_swap_mul_swap hj hij, Equiv.swap_comm (1 : Fin (l + 2)) i]
  change coef T (((s ∘ Equiv.swap i 1) ∘ Equiv.swap j 1) ∘ Equiv.swap i 1) = _
  rw [h, h, h]

def poly (T : Coeff d) (n : V 3) : ℝ := ∑ v, T v * ∏ i, n (v i)

lemma poly_smul (T : Coeff d) (n : V 3) (r : ℝ) :
    poly T (r • n) = r ^ d * poly T n := by
  unfold poly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact mul_left_comm ..

lemma poly_zero (T : Coeff 0) (n : V 3) (v : Fin 0 → Fin 3) :
    poly T n = T v := by
  simp [poly]
  exact congrArg T (Subsingleton.elim _ _)

lemma poly_succ (T : Coeff (d + 1)) (n : V 3) :
    poly T n = ∑ i, n i * poly (cut T i) n := by
  unfold poly
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  exact mul_left_comm ..

lemma poly_deriv {T : Coeff (d + 1)} (h : Sym T) {n : ℝ → V 3} {m : V 3}
    (hn : HasDerivAt n m 0) :
    HasDerivAt (fun t => poly T (n t)) ((d + 1 : ℝ) * ∑ i, m i * poly (cut T i) (n 0)) 0 := by
  induction d with
  | zero =>
    simp only [poly_succ, poly_zero (v := default), Nat.cast_zero, zero_add, one_mul]
    refine HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hn i).mul_const _
  | succ d ih =>
    simp only [poly_succ T]
    refine (HasDerivAt.fun_sum fun i _ =>
      (hasDerivAt_pi.mp hn i).mul (ih (h.cut i))).congr_deriv ?_
    have s i j : poly (cut (cut T i) j) (n 0) = poly (cut (cut T j) i) (n 0) := by
      rw [cut_swap h]
    simp only [poly_succ, Nat.cast_add, Nat.cast_one]
    tensor_ring [s]

lemma poly_inj {T : Coeff d} (h : Sym T) {n : V 3} (e : ∀ᶠ x in 𝓝 n, poly T x = 0) :
    ∀ v, T v = 0 := by
  induction d with
  | zero => exact fun v => (poly_zero T n v).symm.trans e.self_of_nhds
  | succ d ih =>
    intro v
    obtain ⟨⟨i, u⟩, rfl⟩ := (Fin.consEquiv _).surjective v
    refine ih (h.cut i) ?_ u
    filter_upwards [e.eventually_nhds] with x hx
    have hl : HasDerivAt (fun r : ℝ => x + r • Pi.single i 1) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i 1 : V 3)).const_add x
    have a := hl.continuousAt.tendsto
    simp only [zero_smul, add_zero] at a
    have b := (poly_deriv h hl).unique
      ((hasDerivAt_const _ 0).congr_of_eventuallyEq (a.eventually hx))
    simpa [Pi.single_apply, show (d : ℝ) + 1 ≠ 0 by positivity] using b

/-! ## Oriented screen frames -/

@[ext] structure Screen where
  n : V 3
  a : V 3
  b : V 3
  nn : n ⬝ᵥ n = 1
  aa : a ⬝ᵥ a = 1
  na : n ⬝ᵥ a = 0
  orient : n ⨯₃ a = b

namespace Screen

lemma complete {n : V 3} (hn : n ⬝ᵥ n = 1) : ∃ s : Screen, s.n = n := by
  have : ∃ i, Pi.single i 1 - n i • n ≠ 0 := by
    by_contra! he
    have h i : n i * n i = 1 := by
      simpa using congrFun (sub_eq_zero.mp (he i)).symm i
    simp [dotProduct, h] at hn
  obtain ⟨i, hi⟩ := this
  refine ⟨⟨n, _, _, hn, rad_eq_one.mp (rad_dir hi), ?_, rfl⟩, rfl⟩
  simp [dir, dotProduct_smul, dotProduct_sub, hn]

variable (s : Screen)

lemma nb : s.n ⬝ᵥ s.b = 0 := by rw [← s.orient, dot_self_cross]

lemma ab : s.a ⬝ᵥ s.b = 0 := by rw [← s.orient, dot_cross_self]

lemma bb : s.b ⬝ᵥ s.b = 1 := by
  rw [← s.orient, cross_dot_cross, s.nn, s.na, s.aa]
  ring

lemma orient' : s.n ⨯₃ s.b = -s.a := by
  rw [← s.orient, cross_cross_eq_smul_sub_smul', s.nn, s.na]
  simp

lemma resolution (i j) :
    s.a i * s.a j + s.b i * s.b j + s.n i * s.n j = if i = j then 1 else 0 := by
  let M : Mat 3 3 := Matrix.of ![s.a, s.b, s.n]
  have e : M * Mᵀ = 1 := by
    ext k l
    rw [Matrix.one_apply]
    change ![s.a, s.b, s.n] k ⬝ᵥ ![s.a, s.b, s.n] l = _
    fin_cases k <;> fin_cases l
    · exact s.aa
    · exact s.ab
    · rw [dotProduct_comm]; exact s.na
    · rw [dotProduct_comm]; exact s.ab
    · exact s.bb
    · rw [dotProduct_comm]; exact s.nb
    · exact s.na
    · exact s.nb
    · exact s.nn
  rw [← Matrix.one_apply, ← mul_eq_one_comm.mp e, Matrix.mul_apply, Fin.sum_univ_three]
  rfl

def quarter : Screen := ⟨s.n, s.b, -s.a, s.nn, s.bb, s.nb, s.orient'⟩
def back : Screen := ⟨s.n, -s.b, s.a, s.nn,
  by rw [dotProduct_neg, neg_dotProduct, neg_neg, s.bb],
  by rw [dotProduct_neg, s.nb, neg_zero],
  by rw [map_neg, s.orient', neg_neg]⟩

open Real

def roll (t : ℝ) : Screen where
  n := cos t • s.n + sin t • s.a
  a := cos t • s.a - sin t • s.n
  b := s.b
  nn := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [smul_dotProduct, dotProduct_smul, dotProduct_comm s.a s.n, s.na, s.aa, s.nn,
      smul_eq_mul]
    rarith [sin_sq_add_cos_sq t]
  aa := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
    simp only [smul_dotProduct, dotProduct_smul, dotProduct_comm s.a s.n, s.na, s.aa, s.nn,
      smul_eq_mul]
    rarith [sin_sq_add_cos_sq t]
  na := by
    rw [add_dotProduct, dotProduct_sub, dotProduct_sub]
    simp only [smul_dotProduct, dotProduct_smul, dotProduct_comm s.a s.n, s.na, s.aa, s.nn,
      smul_eq_mul]
    rarith
  orient := by
    have h : s.a ⨯₃ s.n = -s.b := by rw [← s.orient, neg_cross]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      s.orient, cross_self, h, smul_zero]
    simp [smul_smul, ← add_smul, ← sq, cos_sq_add_sin_sq]

end Screen

/-! ## Contracting into a pair

`pair T n x y` plugs `n` into `l` slots. Its derivative in `n` gives a
symmetric, trace-free, degree-three tensor `triple` on `x,y,z`. (Degree here
means number of slots.) -/

def field (T : STF l) (n : V 3) (i j : Fin 3) : ℝ :=
  poly (cut (cut (coef T) i) j) n

def field' : {l : ℕ} → STF l → V 3 → Fin 3 → Fin 3 → Fin 3 → ℝ
  | 0, _, _, _, _, _ => 0
  | d + 1, T, n, i, j, k => ((d : ℝ) + 1) * poly (cut (cut (cut (coef T) i) j) k) n

section
variable (T : STF l) (n x y z : V 3)

def pair (x y : V 3) : ℝ := ∑ i, ∑ j, field T n i j * x i * y j

def triple (x y z : V 3) : ℝ := ∑ i, ∑ j, ∑ k, field' T n i j k * x i * y j * z k

lemma field_sym (i j) : field T n i j = field T n j i := by
  rw [field, field, cut_swap (coef_sym T)]

lemma field_trace : ∑ i, field T n i i = 0 := by
  change ∑ i, ∑ v, T.val (slots i i v) * ∏ k, n (v k) = _
  simp_rw [Finset.sum_comm (f := fun i v => T.val (slots i i v) * ∏ k, n (v k)),
    ← Finset.sum_mul, T.property.2]
  simp

lemma pair_sym : pair T n x y = pair T n y x := by
  unfold pair
  tensor_ring [field_sym T n]

lemma pair_trace (s : Screen) :
    pair T n s.a s.a + pair T n s.b s.b + pair T n s.n s.n = 0 := by
  unfold pair
  simp only [← Finset.sum_add_distrib, mul_assoc, ← mul_add, s.resolution]
  tensor_ring [field_trace T n]

lemma pair_poly : pair T n n n = poly (coef T) n := by
  simp only [pair, field, poly_succ]
  tensor_ring

lemma triple_12 : triple T n x y z = triple T n y x z := by
  have e i j k : field' T n i j k = field' T n j i k := by
    cases l
    · rfl
    · rw [field', field', cut_swap (coef_sym T)]
  unfold triple
  tensor_ring [e]

lemma triple_23 : triple T n x y z = triple T n x z y := by
  have e i j k : field' T n i j k = field' T n i k j := by
    cases l
    · rfl
    · rw [field', field', cut_swap ((coef_sym T).cut _)]
  unfold triple
  tensor_ring [e]

lemma triple_n : triple T n x y n = l * pair T n x y := by
  cases l
  · simp [triple, field']
  · simp only [pair, triple, field', field, poly_succ, Nat.cast_add, Nat.cast_one]
    tensor_ring

lemma field_deriv {v : ℝ → V 3} {v' : V 3} (h : HasDerivAt v v' 0) (i j) :
    HasDerivAt (fun t => field T (v t) i j) (∑ k, field' T (v 0) i j k * v' k) 0 := by
  cases l
  · simp [field, poly_zero (v := default), field', hasDerivAt_const]
  · refine (poly_deriv (((coef_sym T).cut i).cut j) h).congr_deriv ?_
    simp only [field', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma pair_deriv {v g h : ℝ → V 3} {v' g' h' : V 3}
    (hv : HasDerivAt v v' 0) (hg : HasDerivAt g g' 0) (hh : HasDerivAt h h' 0) :
    HasDerivAt (fun t => pair T (v t) (g t) (h t))
      (triple T (v 0) (g 0) (h 0) v' + pair T (v 0) g' (h 0) + pair T (v 0) (g 0) h') 0 := by
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    ((field_deriv T hv i j).mul (hasDerivAt_pi.mp hg i)).mul (hasDerivAt_pi.mp hh j)).congr_deriv ?_
  simp only [triple, pair, Pi.mul_apply]
  tensor_ring

@[simp] lemma pair_zero_left : pair T n 0 y = 0 := by simp [pair]
@[simp] lemma pair_zero_right : pair T n x 0 = 0 := by simp [pair]
@[simp] lemma pair_neg_left : pair T n (-x) y = -pair T n x y := by simp [pair]
@[simp] lemma pair_neg_right : pair T n x (-y) = -pair T n x y := by simp [pair]

lemma triple_trace (s : Screen) :
    triple T n s.a s.a z + triple T n s.b s.b z + triple T n s.n s.n z = 0 := by
  have hv : HasDerivAt (fun r : ℝ => n + r • z) z 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add n
  have h (x) := pair_deriv T hv (hasDerivAt_const _ x) (hasDerivAt_const _ x)
  have e := ((h s.a).fun_add (h s.b)).fun_add (h s.n)
  simp only [pair_trace, zero_smul, add_zero, pair_zero_left, pair_zero_right] at e
  exact e.unique (hasDerivAt_const ..)

end

/-! ## Infinitesimal rotations as operators

To keep bookkeeping down we allow all functions on screens in an open aperture.
Use that ordinary differentiation (here at 0) extends to a linear functional on
all real functions; the choice is irrelevant on the inputs of interest. -/

lemma extend : ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ f d, HasDerivAt f d 0 → L f = d := by
  let S : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | DifferentiableAt ℝ f 0}
      zero_mem' := differentiableAt_const _
      add_mem' := fun hf hg => DifferentiableAt.add hf hg
      smul_mem' := fun c _ hf => DifferentiableAt.const_smul hf _ }
  let l : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => deriv f.val 0
      map_add' := fun f g => deriv_add f.property g.property
      map_smul' := fun c f => deriv_const_smul c f.property }
  obtain ⟨L, hL⟩ := l.exists_extend
  refine ⟨L, fun f d h => Eq.trans ?_ h.deriv⟩
  exact DFunLike.congr_fun hL ⟨f, h.differentiableAt⟩

inductive Axis where | N | A | B
inductive Roll where | towardA | towardB

open Axis Roll

def vec (s : Screen) : Axis → V 3
  | N => s.n
  | A => s.a
  | B => s.b

def curve (s : Screen) (r : Roll) (t : ℝ) : Screen :=
  match r with
  | towardA => s.roll t
  | towardB => (s.quarter.roll t).back

lemma curve_zero (s : Screen) (r : Roll) : curve s r 0 = s := by
  cases r <;> apply Screen.ext <;> simp [curve, Screen.roll, Screen.quarter, Screen.back]

def velocity (s : Screen) : Roll → Axis → V 3
  | towardA, N => s.a
  | towardA, A => -s.n
  | towardA, B => 0
  | towardB, N => s.b
  | towardB, A => 0
  | towardB, B => -s.n

lemma curve_deriv (s : Screen) (r : Roll) (i : Axis) :
    HasDerivAt (fun t => vec (curve s r t) i) (velocity s r i) 0 := by
  have hn (z : Screen) : HasDerivAt (fun t => (z.roll t).n) z.a 0 := by
    simpa using!
      ((Real.hasDerivAt_cos 0).smul_const z.n).add ((Real.hasDerivAt_sin 0).smul_const z.a)
  have ha (z : Screen) : HasDerivAt (fun t => (z.roll t).a) (-z.n) 0 := by
    simpa using!
      ((Real.hasDerivAt_cos 0).smul_const z.a).sub ((Real.hasDerivAt_sin 0).smul_const z.n)
  cases r <;> cases i
  · exact hn s
  · exact ha s
  · exact hasDerivAt_const _ s.b
  · exact hn s.quarter
  · exact hasDerivAt_const _ (- -s.a)
  · exact ha s.quarter

abbrev Aperture := TopologicalSpace.Opens (V 3)
abbrev Seen (U : Aperture) := {s : Screen // s.n ∈ U}
abbrev Obs (U : Aperture) := Seen U → ℝ

variable {U : Aperture}

open Classical in
def clip (s : Seen U) (r : Roll) (t : ℝ) : Seen U :=
  if h : (curve s.val r t).n ∈ U then ⟨curve s.val r t, h⟩ else s

def op (r : Roll) : Module.End ℝ (Obs U) where
  toFun f s := extend.choose (fun t => f (clip s r t))
  map_add' f g := funext fun _ => extend.choose.map_add (f ∘ _) (g ∘ _)
  map_smul' c f := funext fun _ => extend.choose.map_smul c (f ∘ _)

def component (T : STF l) (i j : Axis) : Obs U :=
  fun s => pair T s.val.n (vec s.val i) (vec s.val j)

lemma op_component (s : Seen U) (r : Roll) (T : STF l) (i j : Axis) :
    op r (component T i j) s =
      triple T s.val.n (vec s.val i) (vec s.val j) (velocity s.val r N)
        + pair T s.val.n (velocity s.val r i) (vec s.val j)
        + pair T s.val.n (vec s.val i) (velocity s.val r j) := by
  have d := curve_deriv s.val r
  have h := pair_deriv T (d N) (d i) (d j)
  rw [curve_zero] at h
  refine extend.choose_spec (fun t => component T i j (clip s r t)) _ (h.congr_of_eventuallyEq ?_)
  have a : ∀ᶠ t in 𝓝 0, (curve s.val r t).n ∈ U :=
    (d N).continuousAt (U.isOpen.mem_nhds (by rw [curve_zero]; exact s.property))
  filter_upwards [a] with t ht
  rw [clip, dite_eq_left ht]
  rfl

/-! ## Spin lowering and angular eigenvalues -/

variable (U)

def plus (T : STF l) : Obs U := component T A A - component T B B

def cross (T : STF l) : Obs U := (2 : ℝ) • component T A B

def tangent (T : STF l) (i : Axis) : Obs U := component T N i

def scalar (T : STF l) : Obs U := component T N N

abbrev X {U : Aperture} : Module.End ℝ (Obs U) := op towardA
abbrev Y {U : Aperture} : Module.End ℝ (Obs U) := op towardB

lemma triple_n₁ (T : STF l) (n x y) :
    triple T n n x y = l * pair T n x y := by rw [triple_12, triple_23, triple_n]

lemma lower2 (T : STF l) :
    X (plus U T) + Y (cross U T) = (-(l : ℝ) - 4) • tangent U T A ∧
    X (cross U T) - Y (plus U T) = (-(l : ℝ) - 4) • tangent U T B := by
  constructor <;> funext s <;>
    simp only [plus, cross, tangent, map_sub, map_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, X, Y, op_component] <;>
    simp [component, velocity, vec]
  · rw [← sub_eq_zero, ← triple_trace T s.val.n s.val.a s.val, triple_n₁]
    tensor_ring [triple_12 T, triple_23 T, pair_sym T]
  · rw [← sub_eq_zero, ← triple_trace T s.val.n s.val.b s.val, triple_n₁]
    tensor_ring [triple_12 T, triple_23 T, pair_sym T]

lemma lower1 (T : STF l) :
    X (tangent U T A) + Y (tangent U T B) = (-(l : ℝ) - 3) • scalar U T ∧
    X (tangent U T B) - Y (tangent U T A) = 0 := by
  constructor <;> funext s <;>
    simp only [tangent, scalar, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, X, Y, op_component] <;>
    simp [component, velocity, vec, triple_n₁]
  · linear_combination ((l : ℝ) + 1) * pair_trace T s.val.n s.val
  · tensor_ring [pair_sym T]

lemma raise (T : STF l) :
    X (scalar U T) = (l + 2 : ℝ) • tangent U T A ∧
    Y (scalar U T) = (l + 2 : ℝ) • tangent U T B := by
  constructor <;> funext s <;>
    simp only [tangent, scalar, Pi.smul_apply, smul_eq_mul, X, Y, op_component] <;>
    simp [component, velocity, vec, triple_n₁] <;>
    tensor_ring [pair_sym T]

def lower : Module.End ℝ (Obs U × Obs U) where
  toFun f := (X f.1 + Y f.2, X f.2 - Y f.1)
  map_add' f g := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    congr 1 <;> abel
  map_smul' c f := by simp [smul_add, smul_sub]

def dual (f : Obs U × Obs U) := (f.2, -f.1)

lemma lower_dual (f) : lower U (dual U f) = dual U (lower U f) := by
  change (X f.2 + Y (-f.1), X (-f.1) - Y f.2) = (X f.2 - Y f.1, -(X f.1 + Y f.2))
  rw [map_neg, map_neg, sub_eq_add_neg, neg_add, sub_eq_add_neg]

def spin (T : STF l) := (plus U T, cross U T)

def weight (l : ℕ) : ℝ := (-(l : ℝ) - 4) * (-l - 3)

lemma lowered (T : STF l) :
    lower U (lower U (spin U T)) = (weight l • scalar U T, 0) := by
  have e : lower U (spin U T) = (-(l : ℝ) - 4) • (tangent U T A, tangent U T B) :=
    Prod.ext (lower2 U T).1 (lower2 U T).2
  have f : lower U (tangent U T A, tangent U T B) = ((-(l : ℝ) - 3) • scalar U T, 0) :=
    Prod.ext (lower1 U T).1 (lower1 U T).2
  rw [e, map_smul, f]
  simp [smul_smul, weight]

def laplace : Module.End ℝ (Obs U) := X * X + Y * Y

def eigenvalue (l : ℕ) : ℝ := (l + 2) * (-l - 3)

lemma eigen (T : STF l) : scalar U T ∈ (laplace U).eigenspace (eigenvalue l) := by
  rw [Module.End.mem_eigenspace_iff]
  change X (X _) + Y (Y _) = _
  rw [(raise U T).1, (raise U T).2, map_smul, map_smul, ← smul_add, (lower1 U T).1, smul_smul]
  rfl

lemma eigenvalue_inj : Function.Injective eigenvalue := by
  intro l k h
  unfold eigenvalue at h
  have hn : ((l : ℝ) - k) * (l + k + 5) = 0 := by rarith [h]
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right (by positivity))

variable {q : ℕ}

lemma scalar_inj {n : V 3} (hn : n ⬝ᵥ n = 1) (hnU : n ∈ U)
    {T : STF l} (e : scalar U T = 0) : T = 0 := by
  apply Subtype.ext
  ext v
  refine poly_inj (coef_sym T) (n := n) ?_ v
  have hr := rad_eq_one.mpr hn
  have hne : n ≠ 0 := rad_pos_iff.mp (by rw [hr]; exact zero_lt_one)
  have hU : ∀ᶠ x in 𝓝 n, dir x ∈ U :=
    (differentiableAt_dir hne).continuousAt (U.isOpen.mem_nhds ((dir_eq hr).symm ▸ hnU))
  filter_upwards [hU, eventually_ne_nhds hne] with x hx hne'
  obtain ⟨s, hs⟩ := Screen.complete (rad_eq_one.mp (rad_dir hne'))
  rw [← rad_smul_dir x, poly_smul, ← hs, ← pair_poly]
  refine mul_eq_zero_of_right _ ?_
  exact congrFun e ⟨s, hs.symm ▸ hx⟩

lemma separate {n : V 3} (hn : n ⬝ᵥ n = 1) (hnU : n ∈ U)
    (T : (i : Fin q) → STF i.val)
    (h : ∑ i, weight i.val • scalar U (T i) = 0) (i) : T i = 0 := by
  have hi := (laplace U).eigenspaces_iSupIndep.comp
    (eigenvalue_inj.comp (Fin.val_injective (n := q)))
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hi
  have e := hi _ _ (fun i _ => Submodule.smul_mem _ _ (eigen U (T i))) h i (Finset.mem_univ _)
  have hw : weight i.val ≠ 0 := by
    rw [weight, mul_ne_zero_iff]
    constructor <;> linarith
  exact scalar_inj U hn hnU ((smul_eq_zero.mp e).resolve_left hw)

lemma mixed {n : V 3} (hn : n ⬝ᵥ n = 1) (hnU : n ∈ U)
    (E M : (i : Fin q) → STF i.val)
    (h : ∑ i, (spin U (E i) + dual U (spin U (M i))) = 0)
    (i) : E i = 0 ∧ M i = 0 := by
  have e := congrArg (lower U) (congrArg (lower U) h)
  simp only [map_sum, map_add, lower_dual, lowered, map_zero] at e
  constructor
  · exact separate U hn hnU E (by simpa [dual, Prod.fst_sum] using congrArg Prod.fst e) i
  · exact separate U hn hnU M (by simpa [dual, Prod.snd_sum] using congrArg Prod.snd e) i

/-! ## Pairing against plane-wave symbols -/

open scoped RealInnerProductSpace

variable {m : ℕ}

section

/-- Projection onto a reading. -/
def channel (i : Index m) : Readings m →L[ℝ] STF i.2.1.val :=
  (PiLp.proj _ _ i).comp (decode' m).toContinuousLinearEquiv.toContinuousLinearMap

/-- Plane-wave symbol of curvature with leading polarization `M`, wave covector `k`.
The factor `-1/2` is separated out. -/
def wedge (k : V 4) (M : Mat 4 4) : T4 4 :=
  fun i j a b =>
    k i * k a * M b j - k i * k b * M a j - k j * k a * M b i + k j * k b * M a i

def symbol (k : V 4) (M : Mat 4 4) (v : Word) : T4 4 :=
  ((v.map k).prod) • wedge k M

/-- A vector of readings, zero at lower orders and given by a nonzero multiple
of the plane-wave symbol at order q. -/
def Profile (q : ℕ) (k : V 4) (M : Mat 4 4) (y : Readings m) : Prop :=
  (∀ i : Index m, i.1.val < q → channel i y = 0) ∧
  ∃ c : ℝ, c ≠ 0 ∧ ∀ i : Index m, i.1.val = q →
    channel i y = c • channel i (projected m (symbol k M))

end

lemma channel_projected (i : Index m) (f : Word → T4 4) :
    channel i (projected m f) = tracefree _ (raw f i.1.val i.2.1.val i.2.2) := rfl

lemma channel_ext {y z : Readings m} (h : ∀ i, channel i y = channel i z) : y = z :=
  (decode' m).injective (PiLp.ext h)

lemma inner_channel (y z : Readings m) : ⟪y, z⟫ = ∑ i : Index m, ⟪channel i y, channel i z⟫ :=
  ((decode' m).inner_map_map y z).symm.trans (PiLp.inner_apply ..)

def part (b : Bool) (n : V 3) (M : Mat 4 4) (i j : Fin 3) : ℝ :=
  wedge (tx 1 n) M (Jet.pair b i).1 (Jet.pair b i).2 0 j.succ

lemma raw_symbol (hl : l ≤ q) (r : ℝ) (n : V 3) (M : Mat 4 4) (b : Bool) (i j v) :
    raw (symbol (r • tx 1 n) M) q l b (slots i j v) =
      r ^ (q + 2) * part b n M i j * ∏ t, n (v t) := by
  simp [raw, slots, word, symbol, List.prod_ofFn, Finset.prod_mul_distrib]
  rw [pow_add, show r ^ q = r ^ l * r ^ (q - l) by rw [← pow_add, Nat.add_sub_of_le hl]]
  simp only [part, wedge, Pi.smul_apply, smul_eq_mul]
  ring

lemma test (hl : l ≤ q) (r : ℝ) (n : V 3) (M : Mat 4 4) (b : Bool) (T : STF l) :
    ⟪tracefree l (raw (symbol (r • tx 1 n) M) q l b), T⟫ =
      r ^ (q + 2) * ∑ i, ∑ j, part b n M i j * field T n i j := by
  change ⟪project _ _, (T : stf l)⟫ = _
  erw [project, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, PiLp.inner_apply]
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ∑ v, ⟪raw (symbol (r • tx 1 n) M) q l b (slots i j v), T.val (slots i j v)⟫ =
    _ * (_ * ∑ v, T.val (slots i j v) * ∏ t, n (v t))
  simp only [raw_symbol hl, Real.inner_apply]
  tensor_ring

namespace Screen

variable (s : Screen)

def polarization (mode : Bool) : Mat 4 4 :=
  let x := tx 0 s.a
  let y := tx 0 s.b
  Matrix.of fun i j =>
    if mode then x i * y j + y i * x j else x i * x j - y i * y j

lemma transverse (r : ℝ) (mode) :
    (s.polarization mode).IsSymm ∧
    s.polarization mode *ᵥ (eta 4 *ᵥ (r • tx 1 s.n)) = 0 ∧
    (eta 4 * s.polarization mode).trace = 0 := by
  have na := s.na
  have nb := s.nb
  have aa := s.aa
  have bb := s.bb
  have ab := s.ab
  unfold dotProduct at na nb aa bb ab
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    cases mode <;> simp [polarization] <;> ring
  · funext i
    simp [eta, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [Fin.sum_univ_succ]
    cases mode <;> simp [polarization] <;> tensor_ring [na, nb]
  · simp [eta, Matrix.trace]
    rw [Fin.sum_univ_succ]
    cases mode <;> simp [polarization] <;> tensor_ring [aa, bb, ab]

lemma part_e (mode i j) :
    part false s.n (s.polarization mode) i j =
      if mode then s.a i * s.b j + s.b i * s.a j
      else s.a i * s.a j - s.b i * s.b j := by
  cases mode <;> simp [part, wedge, Jet.pair, polarization] <;> ring

lemma part_m (mode i j) :
    part true s.n (s.polarization mode) i j =
      if mode then s.b i * s.b j - s.a i * s.a j
      else s.a i * s.b j + s.b i * s.a j := by
  have e (x y : V 3) :
      (x ⨯₃ y) i = x (i + 1) * y (i + 2) - x (i + 2) * y (i + 1) := by
    fin_cases i <;> rfl
  have a := e s.n s.a
  have b := e s.n s.b
  rw [s.orient] at a
  rw [s.orient', Pi.neg_apply] at b
  cases mode <;> simp [part, wedge, Jet.pair, polarization]
  all_goals rw [a, neg_eq_iff_eq_neg.mp b]; ring

end Screen

variable {U}

lemma test_screen (hl : l ≤ q) (r : ℝ) (s : Seen U) (mode : Bool) (T : Bool → STF l) :
    let F := spin U (T false) + dual U (spin U (T true))
    let f := symbol (r • tx 1 s.val.n) (s.val.polarization mode)
    ∑ b, ⟪tracefree l (raw f q l b), T b⟫ =
      r ^ (q + 2) * (if mode then F.2 else F.1) s := by
  dsimp only
  rw [Fintype.sum_bool, test hl, test hl, ← mul_add]
  congr 1
  cases mode <;>
    simp [spin, dual, cross, plus, component, pair, vec, Screen.part_e, Screen.part_m] <;>
    tensor_ring [field_sym (T false), field_sym (T true)]

/-! ## Triangular argument, descending on order -/

variable {W : Submodule ℝ (Readings m)}

/-- Isolate the order-q block in an inner product. -/
lemma triangular {E : Index m → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    (q : Fin (m + 1)) (a y z : ∀ i, E i) {c : ℝ} (hc : c ≠ 0)
    (lo : ∀ i, i.1.val < q.val → y i = 0)
    (eq : ∀ i, i.1.val = q.val → y i = c • a i)
    (hz : ∀ i, q < i.1 → z i = 0)
    (e : ∑ i, ⟪y i, z i⟫ = 0) :
    ∑ l : Fin (q.val + 1), ∑ b, ⟪a ⟨q, l, b⟩, z ⟨q, l, b⟩⟫ = 0 := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single q, Fintype.sum_prod_type] at e
  · rw [← mul_eq_zero_iff_left hc, ← e]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
    rw [eq _ rfl]
    exact (real_inner_smul_left ..).symm
  · intro p _ hne
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases lt_or_gt_of_ne hne with lt|gt
    · rw [lo _ lt, inner_zero_left]
    · rw [hz _ gt, inner_zero_right]
  · simp

lemma isolate (q : Fin (m + 1)) {k : V 4} {M : Mat 4 4} {y z : Readings m}
    (hy : Profile q.val k M y) (hz : ∀ i, q < i.1 → channel i z = 0)
    (e : ⟪y, z⟫ = 0) :
    ∑ l : Fin (q.val + 1), ∑ b,
      ⟪tracefree _ (raw (symbol k M) q.val l.val b), channel ⟨q, l, b⟩ z⟫ = 0 := by
  obtain ⟨lo, c, hc, eq⟩ := hy
  rw [inner_channel] at e
  exact triangular q (fun i => channel i (projected m (symbol k M)))
    (fun i => channel i y) (fun i => channel i z) hc lo eq hz e

lemma span_screen {n : V 3} (hn : n ⬝ᵥ n = 1) (hnU : n ∈ U)
    {r : ℝ} (hr : r ≠ 0)
    (h : ∀ (q : Fin (m + 1)) (s : Seen U) (mode : Bool),
      ∃ y ∈ W, Profile q.val (r • tx 1 s.val.n) (s.val.polarization mode) y) :
    W = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro z hz
  change z = 0
  suffices ∀ (q : Fin (m + 1)) l b, channel ⟨q, l, b⟩ z = 0 from
    channel_ext fun ⟨q, l, b⟩ => (this q l b).trans (map_zero _).symm
  intro q
  induction q using (wellFounded_gt (α := Fin (m + 1))).induction with
  | h q ih =>
    let T (b) (l : Fin (q.val + 1)) := channel ⟨q, l, b⟩ z
    let F (l) := spin U (T false l) + dual U (spin U (T true l))
    have e (s : Seen U) (mode : Bool) :
        ∑ l, (if mode then (F l).2 else (F l).1) s = 0 := by
      obtain ⟨y, hy, hp⟩ := h q s mode
      have a := isolate q hp (fun i hi => ih _ hi _ _) (hz y hy)
      rw [← mul_eq_zero_iff_left (pow_ne_zero (q.val + 2) hr), Finset.mul_sum, ← a]
      exact Finset.sum_congr rfl fun l _ =>
        (test_screen (Nat.lt_succ_iff.mp l.isLt) r s mode (fun b => T b l)).symm
    have hF : ∑ l, F l = 0 := by
      apply Prod.ext <;> funext s
      · simpa [Prod.fst_sum] using e s false
      · simpa [Prod.snd_sum] using e s true
    intro l b
    have t := mixed U hn hnU (T false) (T true) hF l
    cases b
    · exact t.1
    · exact t.2

/-! ## Changing frame and restriction to an open aperture -/

lemma null_repr {v : V 4} (hv : v ≠ 0) (h : bil (eta 4) v v = 0) :
    ∃ (r : ℝ) (n : V 3), r ≠ 0 ∧ n ⬝ᵥ n = 1 ∧ r • tx 1 n = v := by
  rw [bil_eta, neg_add_eq_zero, ← sq] at h
  have hn : v 0 ≠ 0 := by
    intro e
    rw [e, ← rad_sq] at h
    replace h := h.symm
    simp at h
    apply hv
    rw [← tx_sp v, e, h]
    ext i
    cases i using Fin.cases <;> simp
  refine ⟨v 0, (v 0)⁻¹ • sp v, hn, ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, ← h]
    simp [sq, hn]
  · ext i
    cases i using Fin.cases <;> simp [sp, hn]

variable {G F : Mat 4 4}

/-- Pass an open aperture to the observer frame. The scale and sign `r`
can be arbitrary nonzero as far as `span_screen` is concerned. -/
lemma aperture (hG : Sliced G) (hf : pull G F = eta 4) {p : V 3} (hp : p ≠ 0)
    {P : V 3 → Prop} (hP : ∀ᶠ u in 𝓝 p, P u) :
    ∃ (r : ℝ) (U : Aperture) (n : V 3), r ≠ 0 ∧ n ⬝ᵥ n = 1 ∧ n ∈ U ∧
      ∀ s : Seen U, ∃ u, P u ∧ Fᵀ *ᵥ Bichar.wav G u = r • tx 1 s.val.n := by
  have hd := det_ne_of_pull_eta hf
  have ht : Fᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have bilEq (k : V 4) := bil_inv_pull G hd k k
  simp only [hf, inv_eta] at bilEq
  have hw := Bichar.wav_spec hG hp
  have ne : Fᵀ *ᵥ Bichar.wav G p ≠ 0 := by
    intro e
    apply hw.ne
    rw [← inv_mulVec_mulVec₀ ht (Bichar.wav G p), e, Matrix.mulVec_zero]
  obtain ⟨r, n, hr, hn, e⟩ := null_repr ne ((bilEq _).trans hw.null)
  let k x := Fᵀ⁻¹ *ᵥ r • tx 1 x
  have hk : Continuous k := by
    have htx : Continuous (fun x : V 3 => tx 1 x) := continuous_const.tx continuous_id
    unfold k
    fun_prop
  have kn : k n = Bichar.wav G p := by unfold k; rw [e, inv_mulVec_mulVec₀ ht]
  have neg : ∀ᶠ x in 𝓝 n, (G⁻¹ *ᵥ k x) 0 < 0 :=
    show ContinuousAt (fun x => (G⁻¹ *ᵥ k x) 0) n by fun_prop
    |>.eventually (gt_mem_nhds (by dsimp only; rw [kn]; exact hw.neg))
  have tr : Tendsto (fun x => sp (k x)) (𝓝 n) (𝓝 p) := by
    simpa [kn] using! (continuous_sp.comp hk).continuousAt (x := n) |>.tendsto
  obtain ⟨U, hU, ho, hnU⟩ := mem_nhds_iff.mp ((tr.eventually hP).and neg)
  refine ⟨r, ⟨U, ho⟩, n, hr, hn, hnU, fun s => ?_⟩
  obtain ⟨hP', hneg⟩ := hU s.property
  have head : Fᵀ *ᵥ k s.val.n = r • tx 1 s.val.n := mulVec_inv_mulVec₀ ht _
  have w : Bichar.Wav G (k s.val.n) := by
    refine ⟨?_, hneg⟩
    rw [← bilEq, head, bil_smul_smul, bil_eta]
    simp [s.val.nn]
  exact ⟨_, hP', by rw [← w.eq hG, head]⟩

/-- Triangular span criterion, in a general orthonormal frame.
Here `G` is the (rescaled) metric at the point. -/
theorem span (hG : Sliced G) (hf : pull G F = eta 4)
    {p : V 3} (hp : p ≠ 0)
    (h : ∀ᶠ u in 𝓝 p, ∀ (q : Fin (m + 1)) (M : Mat 4 4),
      M.IsSymm → M *ᵥ G⁻¹ *ᵥ Bichar.wav G u = 0 → (G⁻¹ * M).trace = 0 →
      ∃ y ∈ W, Profile q.val (Fᵀ *ᵥ Bichar.wav G u) (pull M F) y) :
    W = ⊤ := by
  obtain ⟨r, U, n, hr, hn, hnU, hU⟩ := aperture hG hf hp h
  refine span_screen hn hnU hr fun q s mode => ?_
  obtain ⟨u, hq, e⟩ := hU s
  obtain ⟨sym, trans, tr⟩ := s.val.transverse r mode
  have hd := det_ne_of_pull_eta hf
  rw [← pull_inv_pull (s.val.polarization mode) hd, ← e]
  refine hq q _ (sym.pull _) ?_ ?_
  · rw [pull_mulVec, ← raise_pull G hd, hf, inv_eta,
      inv_mulVec_mulVec₀ hd, e, trans, Matrix.mulVec_zero]
  · rw [← push_inv_pull G hd, hf, inv_eta, mul_assoc, mul_assoc, Matrix.trace_mul_comm F,
      mul_assoc]
    change (eta 4 * pull (pull (s.val.polarization mode) F⁻¹) F).trace = 0
    rwa [pull_inv_pull _ hd]

end Rotation
end

sb_fix_matrix

section

open _root_.Filter Coord
open scoped _root_.Matrix Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Smooth dependence and secant slopes -/

variable {m : ℕ} {p : Phase} {c : ℝ} {g h : Fld} {ι : Type} {l : Filter ι}

namespace Variation

lemma coordJet_eq (m : ℕ) (c : ℝ) (g : Fld) (p : Phase) :
    coordJet m c g p = projected m (fun v => weylD (c • g) v p) := by
  unfold coordJet curvatureJet components
  rw [Mfd.inChart_flat]
  rfl

lemma scale_det {G : Mat 4 4} (hc : 0 < c) (h : G.det ≠ 0) :
    (c • G).det ≠ 0 := by
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc.ne') h

lemma lp {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {J : Type} [Fintype J]
    {E : J → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    {f : ι → X → (j : J) → E j} {f₀ : X → (j : J) → E j} {x : X}
    (h : ∀ j, TendsCAt ∞ l (fun i y => f i y j) (fun y => f₀ y j) x) :
    TendsCAt ∞ l (fun i y => WithLp.toLp 2 (f i y)) (fun y => WithLp.toLp 2 (f₀ y)) x :=
  (TendsCAt.pi h).clm (PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap

section

abbrev Family := V 4 × ℝ → Mat 4 4

def slice (G : Family) (t : ℝ) : Fld := fun x => G (x, t)

variable {G : Family} {u : ι → Family}

lemma tends_weyl {x : V 4 × ℝ} (hu : TendsCAt ∞ l u G x) (hd : (G x).det ≠ 0)
    (a b d e : Fin 4) :
    TendsCAt ∞ l (fun i z => weyl (slice (u i) z.2) z.1 a b d e)
      (fun z => weyl (slice G z.2) z.1 a b d e) x := by
  have up := hu.riemannUp_slice (k := ∞) le_rfl hd
  have rm := hu.riemann_slice (k := ∞) le_rfl hd
  have iv := hu.post (contDiffAt_matrix_inv hd)
  have g i j := hu.clm (entryL i j)
  have ric i j := TendsCAt.sum (s := Finset.univ)
    (fun k _ => (((up.apply k).apply i).apply k).apply j)
  have sc := TendsCAt.sum (s := Finset.univ) (fun i _ => TendsCAt.sum (s := Finset.univ)
    (fun j _ => (iv.clm (entryL i j)).mul (ric i j)))
  have q := sc.post (contDiffAt_id.div_const 6)
  have sch i j := (tendsCAt_fixed (c := 1 / 2)).mul ((ric i j).sub (q.mul (g i j)))
  exact ((((rm.apply a).apply b).apply d).apply e).sub
    (((((g a d).mul (sch b e)).add ((sch a d).mul (g b e))).sub
      ((g a e).mul (sch b d))).sub ((sch a e).mul (g b d)))

lemma tends_component (hu : TendsCAt ∞ l u G (p.1, 0)) (hd : (G (p.1, 0)).det ≠ 0)
    (v : Word) (a b d e : Fin 4) :
    TendsCAt ∞ l (fun i z => weylD (slice (u i) z.2) v z.1 a b d e)
      (fun z => weylD (slice G z.2) v z.1 a b d e) (p, 0) := by
  have ht := tendsCAt_id (l := l) (n := ∞) (x := (p, (0 : ℝ)))
  have hx := ht.fst.fst.prodMk ht.snd
  have f i j := ht.fst.snd.clm (entryL i j)
  induction v with
  | nil =>
    unfold weylD DList
    simp only [List.foldr_nil, pull4, eval4]
    refine .sum fun i _ => .sum fun j _ => .sum fun k _ => .sum fun h _ => ?_
    have hw := hx.andThen (tends_weyl hu hd i j k h)
    exact (((hw.mul (f i a)).mul (f j b)).mul (f k d)).mul (f h e)
  | cons i v ih =>
    have hc := hx.andThen (hu.christ_slice (k := ∞) le_rfl hd)
    have hz : TendsCAt ∞ l (fun s z => hor (slice (u s) z.2) i z.1)
        (fun z => hor (slice G z.2) i z.1) (p, 0) := by
      refine .prodMk (.pi (f · i)) (.pi fun j => .pi fun k => .neg
        (.sum fun s _ => .sum fun t _ => ?_))
      exact ((((hc.apply j).apply s).apply t).mul (f s i)).mul (f t k)
    exact (ih.fderiv1 le_rfl).clm_apply hz

lemma tends_record (m : ℕ) (hc : 0 < c) (hu : TendsCAt ∞ l u G (p.1, 0))
    (hd : (G (p.1, 0)).det ≠ 0) :
    TendsCAt ∞ l (fun i z => coordJet m c (slice (u i) z.2) z.1)
      (fun z => coordJet m c (slice G z.2) z.1) (p, 0) := by
  have h := (tendsCAt_fixed (c := c)).smul hu
  simp only [coordJet_eq, projected_eq]
  refine .clm (lp fun i => ?_) (decode' m).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine .clm (lp fun s => ?_) (tracefree _)
  exact tends_component (p := p) h (scale_det hc hd) _ _ _ _ _

end

variable {u v : ι → Fld}

lemma smooth (hc : 0 < c) (hd : (g p.1).det ≠ 0) (hu : TendsCAt ∞ l u g p.1) :
    TendsCAt 1 l (fun i => coordJet m c (u i)) (coordJet m c g) p := by
  refine TendsCAt.of_le (n := ∞) ?_ (by simp)
  have hz := tendsCAt_id (n := ∞) (l := l) (x := (p.1, (0 : ℝ)))
  have ht := tends_record (p := p) m hc (hz.fst.andThen hu) hd
  have hx := tendsCAt_id (n := ∞) (l := l) (x := p)
  have result := (hx.prodMk (tendsCAt_fixed (c := (0 : ℝ)))).andThen ht
  exact result

lemma slope (hc : 0 < c) {p' : ι → Phase} {t : ι → ℝ}
    (hd : (g p.1).det ≠ 0) (hu : TendsCAt ∞ l u g p.1) (hv : TendsCAt ∞ l v h p.1)
    (hp : Tendsto p' l (𝓝 p)) (ht : Tendsto t l (𝓝 0)) (hne : ∀ᶠ i in l, t i ≠ 0) :
    Tendsto (fun i => (t i)⁻¹ • (coordJet m c (u i + t i • v i) (p' i) -
      coordJet m c (u i) (p' i))) l (𝓝 (dRec m c g p h)) := by
  have hz := tendsCAt_id (n := ∞) (l := l) (x := (p.1, (0 : ℝ)))
  have hj := tends_record (p := p) m hc
    ((hz.fst.andThen hu).add (hz.snd.smul (hz.fst.andThen hv)))
    (by simpa only [zero_smul, add_zero])
  have hs : TendsCAt ∞ l (fun i s => coordJet m c (u i + s • v i) (p' i))
      (fun s => coordJet m c (g + s • h) p) (0 : ℝ) :=
    ((tendsCAt_const hp).prodMk tendsCAt_id).andThen hj
  simpa only [zero_smul, add_zero, zero_add, smul_eq_mul, mul_one] using!
    (hs.of_le (by simp)).tendsto_slope tendsto_const_nhds (tendsto_const_nhds (x := (1 : ℝ)))
      (tendsto_nhdsWithin_iff.mpr ⟨ht, hne⟩)

/-! ## The plane-wave symbol

We extend the phase-vanishing calculation from
tidal jets to Weyl readings.
-/

open PhaseAux
open Rotation (Profile channel symbol wedge channel_projected)

abbrev Pulse := PhaseAux.Phase (V 4)
variable {s : Pulse} {G M F : Mat 4 4} {n : ℕ} {r : ℝ}

def k (s : Pulse) : V 4 := fun i => s.ξ (unit i)

/-- Vanishing Ricci symbol. -/
def Vacuum (s : Pulse) (G M : Mat 4 4) : Prop :=
  ∀ (n : ℕ) (r : ℝ) (j l : Fin 4), ∑ i, upSym s n G (r • M) i j i l = 0

lemma vacuum_zero : Vacuum s G 0 := by
  intro n r j l
  simp [upSym, christSym, lowered, Matrix.mulVec, dotProduct]

lemma vacuum_wave (hg : G.IsSymm) (hm : M.IsSymm)
    (null : bil G⁻¹ (k s) (k s) = 0)
    (trans : M *ᵥ G⁻¹ *ᵥ k s = 0) (tr : (G⁻¹ * M).trace = 0) :
    Vacuum s G M := by
  intro n r j l
  have t := congrFun trans
  simp only [bil, Matrix.mulVec, dotProduct, k, Finset.mul_sum, Pi.zero_apply] at null t
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] at tr
  simp only [upSym, christSym, lowered, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, smul_eq_mul]
  generalize ((n : ℝ) + 1) = a
  generalize ((↑(n + 1) : ℝ) + 1) = b
  tensor_ring! [hg.inv.apply, hm.apply, null, t, tr]

variable {g' : Fld}

lemma sub₀ {f f' h h' : V 4 → ℝ}
    (hf : Var s n f f' 0) (hh : Var s n h h' 0) :
    Var s n (fun x => f x - h x) (fun x => f' x - h' x) 0 :=
  (hf.sub hh).lead (sub_zero _)

lemma var_weyl (v : Var s (n + 2) g g' (r • M)) (hd : (g s.x).det ≠ 0)
    (hv : Vacuum s (g s.x) M) (a b d e : Fin 4) :
    Var s n (fun x => weyl g x a b d e) (fun x => weyl g' x a b d e)
      (riemannSym s n (r • M) a b d e) := by
  have ric i j : Var s n (fun x => ricci g x i j) (fun x => ricci g' x i j) 0 :=
    (Var.sum _ (fun k => v.upVar hd k i k j)).lead (hv n r i j)
  have g₀ := v.pred.pred
  have sc : Var s n (scalar g) (scalar g') 0 :=
    .sum₀ fun i => .sum₀ fun j => ((g₀.inv hd).entry i j).mul₀ (ric i j)
  have q : Var s n (fun x => scalar g x / 6) (fun x => scalar g' x / 6) 0 := by
    simp only [div_eq_mul_inv]
    exact sc.mul₀ (.refl contDiffAt_const)
  have sch i j : Var s n (fun x => schouten g x i j) (fun x => schouten g' x i j) 0 :=
    .mul₀ (.refl contDiffAt_const) (sub₀ (ric i j) (q.mul₀ (g₀.entry i j)))
  have ud := ((g₀.entry a d).mul₀ (sch b e)).add ((sch a d).mul₀ (g₀.entry b e))
  have uk := sub₀ (sub₀ (ud.lead (add_zero _)) ((g₀.entry a e).mul₀ (sch b d)))
    ((sch a e).mul₀ (g₀.entry b d))
  exact ((v.riemannVar hd a b d e).sub uk).lead (sub_zero _)

lemma covec (s : Pulse) (F : Mat 4 4) (i : Fin 4) :
    s.ξ (F.col i) = (Fᵀ *ᵥ k s) i := by
  rw [← PhaseAux.repr (F.col i), map_sum]
  simp only [map_smul]
  rfl

lemma entry (i j : Fin 4) :
    Var (s.prod F) n (fun p => p.2 i j) (fun p => p.2 i j) 0 :=
  .refl (contDiffAt_id.snd.matrix_elem i j)

lemma var_hor {M : Mat 4 4} (v : Var s (n + 2) g g' M) (hd : (g s.x).det ≠ 0)
    (a : Fin 4) :
    Var (s.prod F) n (hor g a) (hor g' a) 0 := by
  refine .pair (.pi fun i => entry i a) (.pi fun i => .pi fun j => ?_)
  rw [← neg_zero]
  refine .neg (.sum₀ (fun d => .sum₀ (fun e => ?_)))
  have h := (v.christVar hd).pred.lift F
  exact ((((h.coord i).coord d).coord e).mul₀ (entry d a)).mul₀ (entry e j)

lemma iterate (hv : Vacuum s (g s.x) M) (hd : (g s.x).det ≠ 0)
    (w : Word) (v : Var s (n + w.length + 2) g g' (r • M)) (a b d e : Fin 4) :
    Var (s.prod F) n (fun p => weylD g w p a b d e) (fun p => weylD g' w p a b d e)
      (-((n + 1).ascFactorial (w.length + 2) : ℝ) * r / 2 *
        symbol (Fᵀ *ᵥ k s) (pull M F) w a b d e) := by
  induction w generalizing n with
  | nil =>
    let r₀ := pull4 (riemannSym s n (r • M)) F a b d e
    refine Var.lead (a := r₀) ?_ ?_
    · unfold weylD DList r₀
      simp only [List.foldr_nil, pull4, eval4]
      refine .sum _ fun i => .sum _ fun j => .sum _ fun k => .sum _ fun l => ?_
      have h := (var_weyl (n := n) v hd hv i j k l).lift F
      exact (((h.mul_right (entry i a)).mul_right (entry j b)).mul_right
        (entry k d)).mul_right (entry l e)
    · unfold r₀ pull4
      rw [contract, smul_bil]
      simp only [Z, pref, covec, bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right,
        symbol, List.map_nil, List.prod_nil, one_smul, wedge, pull_apply,
        List.length_nil, Nat.zero_add, Nat.ascFactorial]
      push_cast
      ring
  | cons i w ih =>
    rw [List.length_cons, add_comm w.length 1, ← add_assoc] at v
    have h := var_hor (F := F) (n := n) (v.lower (by omega)) hd i
    refine ((ih v).dir h).lead ?_
    have hz : (n + 1).ascFactorial ((i :: w).length + 2) =
        (n + 1) * (n + 1 + 1).ascFactorial (w.length + 2) :=
      (Nat.succ_ascFactorial _ _).symm
    rw [PhaseAux.Phase.ξ_prod, show (hor g i _).1 = F.col i from rfl, covec, hz]
    simp only [symbol, List.map_cons, List.prod_cons, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- At the matching order we get an exact difference. -/
lemma difference (hd : (c • g s.x).det ≠ 0) (hv : Vacuum s (c • g s.x) M) (i : Index m)
    (v : Var s (i.1.val + 2) (c • g) (c • g') (r • M)) :
    channel i (coordJet m c g' (s.x, F) - coordJet m c g (s.x, F)) =
      (-((i.1.val + 2).factorial : ℝ) * r / 2) •
      channel i (projected m (symbol (Fᵀ *ᵥ k s) (pull M F))) := by
  have aux (w : Word) (hw : w.length = i.1.val) (a b d e) :
      weylD (c • g') w (s.x, F) a b d e - weylD (c • g) w (s.x, F) a b d e =
        -((i.1.val + 2).factorial : ℝ) * r / 2 *
          symbol (Fᵀ *ᵥ k s) (pull M F) w a b d e := by
    rw [← hw, ← Nat.one_ascFactorial]
    exact (iterate (n := 0) (g := c • g) (F := F) (g' := c • g') (r := r)
      hv hd w (by rwa [hw, zero_add]) a b d e).exact_diff
  rw [map_sub, coordJet_eq, coordJet_eq, channel_projected, channel_projected,
    channel_projected, ← map_sub, ← map_smul]
  apply congrArg
  ext x
  exact aux _ (length_word (Nat.le_of_lt_succ i.2.1.isLt) _) _ _ _ _

/-- Lower orders are unchanged. -/
lemma unchanged (hd : (c • g s.x).det ≠ 0) (v : Var s n (c • g) (c • g') M)
    (i : Index m) (hi : i.1.val + 2 < n) :
    channel i (coordJet m c g' (s.x, F) - coordJet m c g (s.x, F)) = 0 := by
  rw [difference (r := 0) hd vacuum_zero i ((v.lower hi).lead (zero_smul _ _).symm),
    mul_zero, zero_div, zero_smul]

lemma tail (hc : 0 < c) {φ : V 4 → ℝ} {h' B : Fld}
    (hg : ContDiffAt ℝ ∞ g p.1) (hd : (g p.1).det ≠ 0)
    (hs : ContDiffAt ℝ ∞ φ p.1) (hz : φ p.1 = 0)
    (hh : ContDiffAt ℝ ∞ h' p.1) (hB : ContDiffAt ℝ ∞ B p.1)
    (he : h =ᶠ[𝓝 p.1] fun x => h' x + φ x ^ (m + 3) • B x) :
    dRec m c g p h = dRec m c g p h' := by
  let s : Pulse := ⟨p.1, φ, hs, hz⟩
  have ct : ContinuousAt (fun t : ℝ => g p.1 + t • h' p.1) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  unfold dRec
  apply EventuallyEq.deriv_eq
  filter_upwards [ct.matrix_det.eventually_ne (y := 0) (by simpa)] with t ht
  have v : Var s (m + 3) (c • (g + t • h')) (c • (g + t • h)) ((c * t) • B p.1) := by
    refine ⟨(hg.add (hh.const_smul t)).const_smul c, _, hB.const_smul (c * t), rfl, ?_⟩
    filter_upwards [he] with x hx
    simp only [Pi.smul_apply, Pi.add_apply, hx, ← smul_sub, add_sub_add_left_eq_sub,
      add_sub_cancel_left, smul_smul c t]
    exact smul_comm ..
  apply sub_eq_zero.mp
  apply (decode' m).injective
  exact PiLp.ext fun i => unchanged (F := p.2) (s := s) (g := g + t • h')
    (g' := g + t • h) (scale_det hc ht) v i (by omega)

lemma derivative (hc : 0 < c) (hg : ContDiffAt ℝ ∞ g p.1) (hd : (g p.1).det ≠ 0)
    (hh : ContDiffAt ℝ ∞ h p.1) (i : Index m) (X : STF i.2.1.val)
    (hx : ∀ t : ℝ, channel i (coordJet m c (g + t • h) p - coordJet m c g p) = t • X) :
    channel i (dRec m c g p h) = X := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  have lim := slope (m := m) (p := p) hc hd hg.tendsCAt hh.tendsCAt tendsto_const_nhds ht hne
  refine tendsto_nhds_unique (((channel i).continuous.tendsto _).comp lim)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hne] with t ht
  rw [Function.comp_apply, map_smul, hx, inv_smul_smul₀ ht]

lemma profile (hc : 0 < c) (hg : ContDiffAt ℝ ∞ g s.x) (hd : (g s.x).det ≠ 0)
    (hv : Vacuum s (c • g s.x) M) (hr : r ≠ 0)
    {A : Fld} (hA : ContDiffAt ℝ ∞ A s.x) (ha : A s.x = r • M) :
    Profile n (Fᵀ *ᵥ k s) (pull M F)
      (dRec m c g (s.x, F) (fun x => s.φ x ^ (n + 2) • A x)) := by
  let h : Fld := fun x => s.φ x ^ (n + 2) • A x
  have hh : ContDiffAt ℝ ∞ h s.x := (s.smooth.pow _).smul hA
  have v (t : ℝ) : Var s (n + 2) (c • g) (c • (g + t • h)) ((c * t * r) • M) := by
    refine ⟨hg.const_smul c, _, hA.const_smul (c * t), by rw [ha, smul_smul], ?_⟩
    refine Eventually.of_forall fun x => ?_
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, Pi.add_apply, add_sub_cancel_left,
      Pi.smul_apply, smul_smul]
    exact smul_comm ..
  have ds := scale_det hc hd
  constructor
  · intro i hi
    refine derivative (p := (s.x, F)) hc hg hd hh i 0 (fun t => ?_)
    rw [unchanged (g := g) (s := s) ds (v t) i (by omega), smul_zero]
  · have nz : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
    refine ⟨-((n + 2).factorial : ℝ) * (c * r) / 2,
      div_ne_zero (mul_ne_zero (neg_ne_zero.mpr nz) (mul_ne_zero hc.ne' hr)) two_ne_zero, ?_⟩
    rintro i rfl
    refine derivative (p := (s.x, F)) hc hg hd hh i _ (fun t => ?_)
    rw [difference (g := g) (s := s) ds hv i (v t), smul_smul]
    apply congrArg (· • _)
    ring

public theorem jetAPI [CurvatureAPI] [BianchiAPI] : JetAPI where
  faithful := Frame.faithful
  kretsch := Jet.kretsch
  tide := Jet.tide
  smooth hc := fun hd hu => smooth hc hd hu
  slope hc := fun hd hu => slope hc hd hu
  tail hc := fun hg hd hs hz hh hb he => tail hc hg hd hs hz hh hb he
  span := by
    intro m c hc g p W hg sl frame h
    have sc := sl.smul hc
    have ne : (Pi.single 0 1 : V 3) ≠ 0 := by simp
    refine Rotation.span sc frame ne ?_
    filter_upwards [h, eventually_ne_nhds ne] with u wave hu
    intro q M hm trans tr
    have ti : M *ᵥ (g p.1)⁻¹ *ᵥ Bichar.wav (g p.1) u = 0 := by
      rw [mat_inv_real_smul, Bichar.wav_scale hc, Matrix.smul_mulVec,
        Matrix.mulVec_smul] at trans
      exact (smul_eq_zero.mp trans).resolve_left (inv_ne_zero hc.ne')
    have tr₀ : ((g p.1)⁻¹ * M).trace = 0 := by
      rw [mat_inv_real_smul, smul_mul_assoc, Matrix.trace_smul] at tr
      exact (smul_eq_zero.mp tr).resolve_left (inv_ne_zero hc.ne')
    obtain ⟨φ, A, hs, hz, hk, hA, ha, mem⟩ :=
      wave M (q.val + 2) hm ti tr₀ (by omega) (by omega)
    let s : Pulse := ⟨p.1, φ, hs, hz⟩
    have eq : Bichar.wav (c • g p.1) u = k s := by
      rw [Bichar.wav_scale hc, ← hk]
      rfl
    have null := (Bichar.wav_spec sc hu).null
    rw [eq] at trans null ⊢
    have vac := vacuum_wave sc.isSymm hm null trans tr
    exact ⟨_, mem, profile (s := s) (F := p.2) (n := q.val) hc hg sl.det_ne vac
      (by positivity) hA ha⟩

end Variation
end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Future.Jet.Variation.jetAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Jet
