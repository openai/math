module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Scene
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Dim
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal

/-!
# Prony separation

We use the Hankel method of §2. In the identification argument we can take
the second configuration's annihilating polynomial `Q` directly. Convolving
the moment sequence with its coefficients is the Hankel multiplication.
Thus `Q` vanishes on the nodes of the first configuration by ordinary
Vandermonde separation, giving all the nodes. For first derivatives of
the moment map we use the same proof; this time applying the annihilator
of those nodes leaves coefficients containing `Q'`, just the simple-root
factor in the differentiated system in §2.

Here it's useful to extend the internal variables (the `Features`) to
independent complex numbers. The square system `sample` includes the
second-derivative extension for spatial data. We show injectivity and
Jacobian nonsingularity by successive confluent Vandermonde problems,
and perform the calculation realizing `Scene.data` as a sample.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Prony
open Finset

variable {p : ℕ}

section

open Polynomial Lagrange

/-- Hankel convolution. -/
def hankel (Q : ℂ[X]) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Q.support, Q.coeff j * f (k + j)

theorem hankel_congr (v : Fin p → ℂ) {f g : ℕ → ℂ}
    (h : ∀ j : Fin (2 * p), f (2 + j) = g (2 + j)) (k : Fin p) :
    hankel (nodal univ v) f (2 + k) = hankel (nodal univ v) g (2 + k) := by
  refine sum_congr rfl fun j hj => congrArg (_ * ·) ?_
  have hj' : j ≤ p := by simpa using le_natDegree_of_mem_supp _ hj
  rw [add_assoc]
  exact h ⟨k + j, by omega⟩

theorem hankel_values (b w : Fin p → ℂ) (Q : ℂ[X]) (k : ℕ) :
    hankel Q (fun m => ∑ i, w i * b i ^ m) k =
       ∑ i, w i * Q.eval (b i) * b i ^ k := by
  simp only [hankel, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_eq_sum, Polynomial.sum, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ac_rfl

theorem hankel_slope_aux (b u v : ℂ) (Q : ℂ[X]) (k : ℕ) :
    hankel Q (fun m => (u * m + v) * b ^ m) k =
      Q.eval b * ((u * k + v) * b ^ k) +
      (derivative Q).eval b * (u * b * b ^ k) := by
  rw [derivative_eval, eval_eq_sum, Polynomial.sum, Polynomial.sum, sum_mul, sum_mul,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [pow_add, Nat.cast_add]
  cases j with
  | zero => simp
  | succ j => rw [Nat.succ_sub_one, pow_succ]; ring

theorem hankel_slopes (b u v : Fin p → ℂ) (k : ℕ) :
    hankel (nodal univ b) (fun m => ∑ i, (u i * m + v i) * b i ^ m) k =
      ∑ i, ((derivative (nodal univ b)).eval (b i) * (u i * b i)) * b i ^ k := by
  simp only [hankel, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h := hankel_slope_aux (b i) (u i) (v i) (nodal univ b) k
  rw [eval_nodal_at_node (mem_univ i), zero_mul, zero_add, ← mul_assoc] at h
  exact h

public theorem weights_zero {b : Fin p → ℂ} (hinj : Function.Injective b)
    (hb : ∀ i, b i ≠ 0) (w : Fin p → ℂ)
    (h : ∀ j : Fin p, ∑ i, w i * b i ^ (2 + j.val) = 0) (i) : w i = 0 := by
  have h' : (fun i => w i * b i ^ 2) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj fun j => by
      simp only [mul_assoc, ← pow_add]
      exact h j
  exact (mul_eq_zero.mp (congrFun h' i)).resolve_right (pow_ne_zero _ (hb i))

/-- Hankel recovery of nodes and weights. -/
public theorem nodes_perm {b w b' w' : Fin p → ℂ}
    (hinj : Function.Injective b) (hb : ∀ i, b i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (h : ∀ j : Fin (2 * p), ∑ i, w i * b i ^ (2 + j.val) = ∑ i, w' i * b' i ^ (2 + j.val)) :
    ∃ σ : Equiv.Perm (Fin p), ∀ i, b i = b' (σ i) ∧ w i = w' (σ i) := by
  have hz : ∀ i, w i * (nodal univ b').eval (b i) = 0 := by
    refine weights_zero hinj hb _ fun k => ?_
    rw [← hankel_values, hankel_congr b' (g := fun m => ∑ i, w' i * b' i ^ m) h k, hankel_values]
    exact sum_eq_zero fun i hi => by rw [eval_nodal_at_node hi, mul_zero, zero_mul]
  have matches' : ∀ i, ∃ j, b i = b' j := by
    intro i
    have h := (mul_eq_zero.mp (hz i)).resolve_left (hw i)
    rw [eval_nodal, prod_eq_zero_iff] at h
    obtain ⟨j, _, hj⟩ := h
    exact ⟨j, sub_eq_zero.mp hj⟩
  choose σ hσ using matches'
  have hi : Function.Injective σ := fun _ _ e => hinj (by rw [hσ, e, ← hσ])
  let τ := Equiv.ofBijective σ ⟨hi, Finite.surjective_of_injective hi⟩
  refine ⟨τ, fun i => ⟨hσ i, sub_eq_zero.mp ?_⟩⟩
  refine weights_zero hinj hb (fun i => w i - w' (τ i)) ?_ i
  intro j
  simp only [sub_mul, sum_sub_distrib]
  refine sub_eq_zero.mpr ((h ⟨j, by omega⟩).trans ?_)
  rw [← Equiv.sum_comp τ]
  simp only [hσ]
  rfl

/-- Nonsingularity of the confluent system. -/
public theorem slopes_zero {b : Fin p → ℂ} (hinj : Function.Injective b)
    (hb : ∀ i, b i ≠ 0) (u v : Fin p → ℂ)
    (h : ∀ j : Fin (2 * p),
      ∑ i, (u i * ((2 + j.val : ℕ) : ℂ) + v i) * b i ^ (2 + j.val) = 0) :
    (∀ i, u i = 0) ∧ (∀ i, v i = 0) := by
  have hz : ∀ i, (derivative (nodal univ b)).eval (b i) * (u i * b i) = 0 := by
    refine weights_zero hinj hb _ fun k => ?_
    rw [← hankel_slopes b u v, hankel_congr b (g := fun _ => 0) h k]
    exact sum_eq_zero fun _ _ => mul_zero _
  have hu (i) : u i = 0 := by
    have hne := nodalWeight_ne_zero hinj.injOn (mem_univ i)
    rw [nodalWeight_eq_eval_derivative_nodal (mem_univ i), Ne, inv_eq_zero] at hne
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (hz i)).resolve_left hne)).resolve_right (hb i)
  refine ⟨hu, weights_zero hinj hb v fun j => ?_⟩
  simp only [hu, zero_mul, zero_add] at h
  exact h ⟨j, by omega⟩

end

@[expose] public section

/-- Features at a site, all extended to complex variables:
* node and weight,
* logarithmic node derivative `z` and relative radial velocity `a`,
* `d_*` from §2 (an unused extra coordinate in the planar case). -/
abbrev Features := (ℂ × ℂ) × (ℂ × ℂ) × ℂ

abbrev Atoms (p : ℕ) := Fin p → Features

namespace Features

variable (x : Features)

abbrev b := x.1.1
abbrev w := x.1.2
abbrev z := x.2.1.1
abbrev a := x.2.1.2
abbrev dStar := x.2.2

/-- Logarithmic slope of the contribution to moment `m`. -/
def factor (m : ℕ) := x.z * m - x.a

/-- Factor of the second derivative (multiplies the zeroth-order contribution). -/
def factor2 (m : ℕ) :=
  x.factor m ^ 2 - m * (x.z + 2 * x.a) ^ 2 -
    (2 * m + 1 : ℂ) * (x.dStar - 2 * x.a ^ 2)

end Features

namespace Atoms

variable (x : Atoms p)

abbrev b (i) := (x i).b
abbrev w (i) := (x i).w

def s0 (m : ℕ) : ℂ :=
  ∑ i, x.w i * x.b i ^ m

def s1 (m : ℕ) : ℂ :=
  ∑ i, x.w i * (x i).factor m * x.b i ^ m

def s2 (m : ℕ) : ℂ :=
  ∑ i, x.w i * (x i).factor2 m * x.b i ^ m

structure Good : Prop where
  inj : Function.Injective x.b
  b : ∀ i, x.b i ≠ 0
  w : ∀ i, x.w i ≠ 0

structure Ordered (o : Labels p) : Prop where
  order : StrictMono (fun i => ‖x.b (o.perm i)‖)
  b : ∀ i, x.b i ≠ 0
  w : ∀ i, x.w i ≠ 0

variable {x} {o : Labels p}

theorem Ordered.good (h : x.Ordered o) : x.Good := by
  refine ⟨?_, h.b, h.w⟩
  intro i j
  obtain ⟨i, rfl⟩ := o.perm.surjective i
  obtain ⟨j, rfl⟩ := o.perm.surjective j
  intro e
  exact congrArg o.perm (h.order.injective (congrArg _ e))

end Atoms

/-- Joint Prony system. In spatial dimension 3 the last block gives `s2`;
otherwise the last block copies the extra input. -/
def sample (d : ℕ) (x : Atoms p) : Data p :=
  (fun j => x.s0 (2 + j), fun j => x.s1 (2 + j),
   fun j => if d = 3 then x.s2 (2 + j) else (x j).dStar)

end

namespace Atoms

variable {x y : Atoms p}

theorem line_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 :=
  (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x).congr_deriv (one_smul _ _)

/-- Joint device for injectivity and Jacobian rank. On one affine fiber,
equality of endpoint outputs and vanishing output derivative both force
any affine component along the fiber to be constant. -/
theorem affine_component {g : ℝ → Data p}
    (h : g 1 = g 0 ∨ HasDerivAt g 0 0)
    (f : Data p → ℂ) (hf : Differentiable ℝ f) {u v : ℂ}
    (ha : ∀ t, f (g t) = u + t • v) : v = 0 := by
  rcases h with h | h
  · apply_fun f at h
    simpa only [ha, one_smul, zero_smul, add_right_inj] using h
  · have h' : HasDerivAt (f ∘ g) 0 0 :=
      ((hf (g 0)).hasFDerivAt.comp_hasDerivAt 0 h).congr_deriv (map_zero _)
    rw [show f ∘ g = _ from funext ha] at h'
    exact (line_deriv u v).unique h'

variable {v : Atoms p}

/-- First block of the Jacobian, given by confluent moments. -/
theorem s0_deriv (hx : x.Good) (m : ℕ) :
    HasDerivAt (fun t : ℝ => (x + t • v : Atoms p).s0 m)
      (∑ i, (x.w i * v.b i / x.b i * m + v.w i) * x.b i ^ m) 0 := by
  have hd (i : Fin p) :=
    (line_deriv (x.w i) (v.w i)).mul ((line_deriv (x.b i) (v.b i)).fun_pow m)
  apply HasDerivAt.fun_sum
  intro i _
  refine (hd i).congr_deriv ?_
  simp only [zero_smul, add_zero]
  cases m
  · simp
  · rw [pow_succ, Nat.succ_sub_one]
    field_simp [hx.b i]
    ring

theorem b_line (hb : ∀ i, v.b i = 0) (t : ℝ) (i) :
    (x + t • v : Atoms p).b i = x.b i := by
  change x.b i + t • v.b i = _
  rw [hb, smul_zero, add_zero]

theorem w_line (hw : ∀ i, v.w i = 0) (t : ℝ) (i) :
    (x + t • v : Atoms p).w i = x.w i := by
  change x.w i + t • v.w i = _
  rw [hw, smul_zero, add_zero]

theorem s1_line (hb : ∀ i, v.b i = 0) (hw : ∀ i, v.w i = 0)
    (m : ℕ) (t : ℝ) :
    (x + t • v : Atoms p).s1 m = x.s1 m +
      t • (∑ i, (x.w i * (v i).z * m + x.w i * -(v i).a) * x.b i ^ m) := by
  rw [s1, s1, Finset.smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [b_line hb, w_line hw, Features.factor, Features.factor]
  rw [show ((x + t • v : Atoms p) i).z = (x i).z + t • (v i).z from rfl,
      show ((x + t • v : Atoms p) i).a = (x i).a + t • (v i).a from rfl]
  simp only [Complex.real_smul]
  ring

theorem factor2_line {x v : Features} (hz : v.z = 0) (ha : v.a = 0)
    (m : ℕ) (t : ℝ) :
    (x + t • v : Features).factor2 m =
      x.factor2 m - (2 * m + 1 : ℂ) * (t • v.dStar) := by
  have ez : (x + t • v : Features).z = x.z := by
    change x.z + t • v.z = _
    rw [hz, smul_zero, add_zero]
  have ea : (x + t • v : Features).a = x.a := by
    change x.a + t • v.a = _
    rw [ha, smul_zero, add_zero]
  have ed : (x + t • v : Features).dStar = x.dStar + t • v.dStar := rfl
  rw [Features.factor2, Features.factor2, Features.factor, Features.factor, ez, ea, ed,
    add_sub_right_comm, mul_add, ← sub_sub]

theorem s2_line (hb : ∀ i, v.b i = 0) (hw : ∀ i, v.w i = 0)
    (hz : ∀ i, (v i).z = 0) (ha : ∀ i, (v i).a = 0)
    (m : ℕ) (t : ℝ) :
    (x + t • v : Atoms p).s2 m = x.s2 m +
      t • (-(2 * m + 1 : ℂ) * ∑ i, x.w i * (v i).dStar * x.b i ^ m) := by
  rw [s2, s2, mul_sum, Finset.smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [b_line hb, w_line hw, Pi.add_apply, Pi.smul_apply, factor2_line (hz i) (ha i)]
  simp only [Complex.real_smul]
  ring

variable {d : ℕ}

private abbrev imageLine (d : ℕ) (x v : Atoms p) : ℝ → Data p :=
  fun t => sample d (x + t • v)

theorem higher_kernel (hx : x.Good) (hb : ∀ i, v.b i = 0) (hw : ∀ i, v.w i = 0)
    (h : imageLine d x v 1 = imageLine d x v 0 ∨ HasDerivAt (imageLine d x v) 0 0) : v = 0 := by
  -- The next block is confluent again.
  obtain ⟨hu, hu'⟩ := slopes_zero hx.inj hx.b (fun i => x.w i * (v i).z)
    (fun i => x.w i * -(v i).a) fun j =>
      affine_component h (fun g => g.2.1 j) (by fun_prop) (s1_line hb hw (2 + j))
  have hz (i) : (v i).z = 0 := (mul_eq_zero.mp (hu i)).resolve_left (hx.w i)
  have ha (i) : (v i).a = 0 := neg_eq_zero.mp ((mul_eq_zero.mp (hu' i)).resolve_left (hx.w i))

  -- The last block (spatial case) is ordinary Vandermonde again.
  have proj (j : Fin p) : Differentiable ℝ (fun g : Data p => g.2.2 j) := by fun_prop
  suffices hd : ∀ i, (v i).dStar = 0 from
    funext fun i => Prod.ext (Prod.ext (hb i) (hw i)) (Prod.ext (Prod.ext (hz i) (ha i)) (hd i))
  by_cases hd : d = 3
  · intro i
    suffices hw' : x.w i * (v i).dStar = 0 from
      (mul_eq_zero.mp hw').resolve_left (hx.w i)
    refine weights_zero hx.inj hx.b (fun i => x.w i * (v i).dStar) (fun j => ?_) i
    let m : ℕ := 2 + j
    have hne : -(2 * m + 1 : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero (2 * m))
    apply (mul_eq_zero.mp _).resolve_left hne
    refine affine_component h _ (proj j) (u := x.s2 m) (fun t => ?_)
    simp only [imageLine, sample, ite_eq_left hd]
    exact s2_line hb hw hz ha m t
  · intro i
    refine affine_component h _ (proj i) (u := (x i).dStar) (fun t => ?_)
    simp only [imageLine, sample, ite_eq_right hd]
    rfl

public theorem sample_inj_labeled (hx : x.Good) (hb : x.b = y.b) (hw : x.w = y.w)
    (h : sample d x = sample d y) : x = y := by
  symm
  refine sub_eq_zero.mp (higher_kernel (d := d) hx ?_ ?_ (.inl ?_))
  · exact fun i => sub_eq_zero.mpr (congrFun hb.symm i)
  · exact fun i => sub_eq_zero.mpr (congrFun hw.symm i)
  · simpa only [imageLine, one_smul, add_sub_cancel, zero_smul, add_zero] using h.symm

theorem zero_of_line_deriv (hx : x.Good) (h : HasDerivAt (imageLine d x v) 0 0) : v = 0 := by
  have hz (j : Fin (2 * p)) :
      HasDerivAt (fun t : ℝ => (x + t • v : Atoms p).s0 (2 + j)) 0 0 := by
    have hp : Differentiable ℝ (fun g : Data p => g.1 j) := by fun_prop
    exact ((hp _).hasFDerivAt.comp_hasDerivAt 0 h).congr_deriv (map_zero _)
  obtain ⟨hu, hw⟩ := slopes_zero hx.inj hx.b _ _ fun j => (s0_deriv hx _).unique (hz j)
  refine higher_kernel hx (fun i => ?_) hw (.inr h)
  simpa only [div_eq_zero_iff, mul_eq_zero, hx.b i, hx.w i, false_or, or_false] using hu i

theorem finrank : Module.finrank ℝ (Atoms p) = Module.finrank ℝ (Data p) := by
  simp only [Atoms, Data, Features, Module.finrank_pi_fintype, Module.finrank_prod,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

public theorem sample_bijective_derivative (hx : x.Good)
    {l : Atoms p →L[ℝ] Data p} (hl : HasFDerivAt (sample d) l x) :
    Function.Bijective l := by
  have hinj : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun v hv => zero_of_line_deriv (d := d) hx ?_
    have hl' : HasFDerivAt (sample d) l (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact hl
    exact (hl'.comp_hasDerivAt 0 (line_deriv x v)).congr_deriv hv
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := l.toLinearMap)
    finrank).mp hinj⟩

public theorem sample_inj (d : ℕ) (o : Labels p) :
    Set.InjOn (sample d) {x : Atoms p | x.Ordered o} := by
  intro x (hx : x.Ordered _) y (hy : y.Ordered _) h
  have hg := hx.good
  obtain ⟨σ, hσ⟩ := nodes_perm (b' := y.b) (w' := y.w) hg.inj hg.b hg.w fun j =>
    congrArg (fun g => g.1 j) h
  let τ i := o.perm.symm (σ (o.perm i))
  have hτ (i) : x.b (o.perm i) = y.b (o.perm (τ i)) := by
    rw [(hσ _).1, Equiv.apply_symm_apply]
  have hm : StrictMono τ := by
    intro i j hij
    apply hy.order.lt_iff_lt.mp
    have hij' : ‖x.b (o.perm i)‖ < ‖x.b (o.perm j)‖ := hx.order hij
    rwa [hτ, hτ] at hij'
  have ht : τ = id := le_antisymm hm.le_id hm.id_le
  have fixed (i) : σ i = i := by
    obtain ⟨i, rfl⟩ := o.perm.surjective i
    calc σ (o.perm i) = o.perm (τ i) := (o.perm.apply_symm_apply _).symm
         _ = o.perm i := congrArg _ (congrFun ht i)
  simp only [fixed] at hσ
  exact sample_inj_labeled hg (funext fun i => (hσ i).1) (funext fun i => (hσ i).2) h

end Atoms

/-! ## Moments along a line -/

open Filter Harmonic
open scoped RealInnerProductSpace Topology
variable {d : ℕ}

@[expose] public section

namespace Site

def z (s : Site d) : ℂ := minus s.T / minus s.X - 2 * s.a

def dStar (s : Site d) : ℝ := ‖s.T‖ ^ 2 / ‖s.X‖ ^ 2

def features (s : Site d) : Features :=
  ((s.node, s.weight), (s.z, s.a), if d = 3 then (s.dStar : ℂ) else 0)

variable {s : Site d}

theorem minus_ne (hne : s.node ≠ 0) : minus s.X ≠ 0 :=
  fun e => hne (by rw [node, e, zero_div])

theorem norm_ne (hne : s.node ≠ 0) : ‖s.X‖ ≠ 0 :=
  fun e => hne (by rw [node, e, sq, mul_zero, Complex.ofReal_zero, div_zero])

end Site

def Scene.features (x : Scene p d) : Atoms p := fun i => (x.site i).features

end

namespace Site

@[expose] public def move (s : Site d) (t : ℝ) : Site d := (s.β, s.X + t • s.T, s.T)

variable {s : Site d} {t : ℝ}

theorem deriv_X : HasDerivAt (fun t => (s.move t).X) (s.move t).T t :=
  (((hasDerivAt_id' t).smul_const s.T).const_add s.X).congr_deriv (one_smul _ _)

theorem cast_deriv {f : ℝ → ℝ} {f' : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => (f t : ℂ)) (f' : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ h

theorem deriv_minus : HasDerivAt (fun t => minus (s.move t).X) (minus (s.move t).T) t :=
  minus.hasFDerivAt.comp_hasDerivAt _ deriv_X

variable (hne : (s.move t).node ≠ 0)
include hne

theorem deriv_weight : HasDerivAt (fun t => ((s.move t).weight : ℂ))
    (-((s.move t).weight : ℂ) * (s.move t).a) t := by
  have hn := norm_ne hne
  have hr := deriv_X.norm_sq.sqrt (pow_ne_zero _ hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hr
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]
  refine cast_deriv (((hasDerivAt_const t (s.move t).β).fun_div hr hn).congr_deriv ?_)
  rw [zero_mul, zero_sub, weight, a]
  field_simp

theorem deriv_a : HasDerivAt (fun t => ((s.move t).a : ℂ))
    ((s.move t).dStar - 2 * ((s.move t).a : ℂ) ^ 2) t := by
  have hn := norm_ne hne
  have hip := deriv_X (s := s) (t := t) |>.inner ℝ (hasDerivAt_const t (s.move t).T)
  rw [inner_zero_right, zero_add, real_inner_self_eq_norm_sq] at hip
  rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  refine cast_deriv ((hip.fun_div deriv_X.norm_sq (pow_ne_zero _ hn)).congr_deriv ?_)
  rw [dStar, a]
  field_simp

theorem deriv_node : HasDerivAt (fun t => (s.move t).node)
    ((s.move t).node * (s.move t).z) t := by
  have hn := norm_ne hne
  have hh := minus_ne hne
  refine (deriv_minus.fun_div (cast_deriv deriv_X.norm_sq)
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hn))).congr_deriv ?_
  rw [node, z, a, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hn' := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hn)
  field_simp

theorem deriv_z : HasDerivAt (fun t => (s.move t).z)
    (-((s.move t).z + 2 * (s.move t).a) ^ 2 -
      2 * ((s.move t).dStar - 2 * ((s.move t).a : ℂ) ^ 2)) t := by
  unfold z
  rw [sub_add_cancel]
  refine HasDerivAt.fun_sub ?_ ((deriv_a hne).const_mul 2)
  refine ((hasDerivAt_const t (minus (s.move t).T)).div deriv_minus
    (minus_ne hne)).congr_deriv ?_
  rw [zero_mul, zero_sub, div_pow, neg_div, ← sq]

theorem deriv_contribution (m : ℕ) : HasDerivAt (fun t => (s.move t).contribution m)
    ((s.move t).contribution m * (s.move t).features.factor m) t := by
  have hd : HasDerivAt (fun t => (s.move t).node ^ m)
      (m * (s.move t).node ^ m * (s.move t).z) t := by
    refine ((deriv_node hne).fun_pow m).congr_deriv ?_
    cases m
    · simp
    · rw [Nat.succ_sub_one, pow_succ]
      ac_rfl
  refine ((deriv_weight hne).mul hd).congr_deriv ?_
  simp only [contribution, Features.factor, Features.a, Features.z, features]
  ring

theorem deriv_factor (hd : d = 3) (m : ℕ) : HasDerivAt
    (fun t => (s.move t).features.factor m)
    ((s.move t).features.factor2 m - ((s.move t).features.factor m) ^ 2) t := by
  refine (((deriv_z hne).mul_const (m : ℂ)).sub (deriv_a hne)).congr_deriv ?_
  simp only [Features.factor2, Features.a, Features.z, Features.dStar, features, ite_eq_left hd]
  ring

theorem deriv_second (hd : d = 3) (m : ℕ) : HasDerivAt
    (fun t => (s.move t).contribution m * (s.move t).features.factor m)
    ((s.move t).contribution m * (s.move t).features.factor2 m) t :=
  ((deriv_contribution hne m).mul (deriv_factor hne hd m)).congr_deriv (by ring)

end Site

namespace Scene

variable {x : Scene p d}

public theorem readout_zero (x : Scene p d) (m : ℕ) :
    x.readout m 0 = x.features.s0 m := by
  rw [readout, iteratedDeriv_zero, move_zero]
  rfl

def first (x : Scene p d) (m : ℕ) : ℂ :=
  ∑ i, (x.site i).contribution m * (x.site i).features.factor m

theorem deriv_moment {t : ℝ} (h : ∀ i, (x.move t).node i ≠ 0) (m : ℕ) :
    deriv (fun t => (x.move t).moment m) t = (x.move t).first m :=
  (HasDerivAt.fun_sum fun i _ => Site.deriv_contribution (s := x.site i) (h i) m).deriv

public theorem readout_one (h : ∀ i, x.node i ≠ 0) (m : ℕ) :
    x.readout m 1 = x.features.s1 m := by
  rw [readout, iteratedDeriv_one, deriv_moment (by rwa [move_zero]), move_zero, first, Atoms.s1]
  exact sum_congr rfl fun i _ => mul_right_comm _ _ _

public theorem readout_two (hd : d = 3) (h : ∀ i, x.node i ≠ 0) (m : ℕ) :
    x.readout m 2 = x.features.s2 m := by
  have h0 : ∀ i, (x.move 0).node i ≠ 0 := by rwa [move_zero]
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, (x.move t).node i ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    have hd := Site.deriv_node (s := x.site i) (h0 i)
    exact hd.continuousAt.eventually_ne (h0 i)
  have he : deriv (fun t => (x.move t).moment m) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => (x.move t).first m) := ev.mono fun _ ht => deriv_moment ht m
  rw [readout, iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  have ha : HasDerivAt (fun t => (x.move t).first m)
      (∑ i, ((x.move 0).site i).contribution m * ((x.move 0).site i).features.factor2 m) 0 :=
    HasDerivAt.fun_sum fun i _ => Site.deriv_second (s := x.site i) (h0 i) hd m
  rw [ha.deriv, move_zero, Atoms.s2]
  exact sum_congr rfl fun i _ => mul_right_comm _ _ _

/-- The moving-moment calculation: the observations solve our simultaneous system. -/
public theorem data_eq_sample (h : ∀ i, x.node i ≠ 0) :
    x.data = sample d x.features := by
  refine Prod.ext (funext fun j => readout_zero x _) (Prod.ext
    (funext fun j => readout_one h _) (funext fun j => ?_))
  simp only [sample, data]
  split
  · exact readout_two ‹_› h _
  · change (0 : ℂ) = (x.site j).features.2.2
    simp only [Site.features, ite_eq_right ‹_›]

end Scene

/-! ## A nondegenerate calibration record for §CI

Here only the nonvanishing of individual readouts is needed, not joint
invertibility. Radial velocities will do.
-/

namespace Probe

@[expose] public section

variable (D : Dim)

def radius (i : D.Ext) : ℝ := (i.val + 1 : ℝ)⁻¹
def point (i : D.Ext) := radius D i • axis D.d 0
def ray : Scene D.p D.d := (radius D, point D, point D)

end

variable {D : Dim}

public theorem pos (i : D.Ext) : 0 < radius D i := by unfold radius; positivity

theorem norm_point (i : D.Ext) : ‖point D i‖ = radius D i := by
  rw [point, norm_smul, Real.norm_of_nonneg (pos i).le,
    norm_axis (lt_of_lt_of_le (by decide) D.two_le), mul_one]

public theorem mem (D : Dim) : (ray D).Mem where
  beta := pos
  inj := by
    change Function.Injective (point D)
    intro i j h
    have e := congrArg norm h
    rw [norm_point, norm_point, radius, radius, inv_inj, add_left_inj,
      Nat.cast_inj] at e
    exact Fin.ext e
  nz i := by
    change point D i ≠ 0
    exact norm_pos_iff.mp ((norm_point i).symm ▸ pos i)

theorem minus_point (i : D.Ext) : minus (point D i) = radius D i := by
  have hz : 0 < D.d := lt_of_lt_of_le (by decide) D.two_le
  have hh : minus (axis D.d 0) = 1 := by simp [minus_apply, hz]
  rw [point, map_smul, hh, Complex.real_smul, mul_one]

theorem feature (i : D.Ext) :
    (ray D).features i = (((i.val + 1 : ℂ), 1), (-1, 1), if D.d = 3 then 1 else 0) := by
  dsimp only [ray, Scene.features, Scene.site, Site.features, Site.weight, Site.node,
    Site.z, Site.a, Site.dStar, Site.β, Site.X, Site.T]
  have hn := (pos i).ne'
  rw [real_inner_self_eq_norm_sq, norm_point, minus_point, div_self hn, div_self (pow_ne_zero 2 hn),
    div_self (Complex.ofReal_ne_zero.mpr hn), Complex.ofReal_one]
  have hr : (radius D i : ℂ) / (↑(radius D i ^ 2 : ℝ) : ℂ) = i.val + 1 := by
    rw [Complex.ofReal_pow, sq, div_mul_eq_div_div,
      div_self (Complex.ofReal_ne_zero.mpr hn), one_div, ← Complex.ofReal_inv,
      radius, inv_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  rw [hr, show (1 : ℂ) - 2 * 1 = -1 by ring]

def base (D : Dim) (m : ℕ) : ℕ := ∑ i : D.Ext, (i.val + 1) ^ m

theorem base_cast (D : Dim) (m : ℕ) :
    (base D m : ℂ) = ∑ i : D.Ext, (i.val + 1 : ℂ) ^ m := by
  simp only [base, Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

public theorem readout (D : Dim) (m ℓ : ℕ) (hℓ : ℓ ≤ 2) (hd : ℓ = 2 → D.d = 3) :
    ∃ z : ℤ, z ≠ 0 ∧ (ray D).readout m ℓ = z := by
  have hb : 0 < (base D m : ℤ) :=
    Int.natCast_pos.mpr (Finset.sum_pos (fun i _ => by positivity) Finset.univ_nonempty)
  have hn (i) : (ray D).node i ≠ 0 := by
    change ((ray D).features i).b ≠ 0
    rw [feature]
    change (i.val + 1 : ℂ) ≠ 0
    exact_mod_cast Nat.succ_ne_zero i.val
  rcases show ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 by omega with rfl | rfl | rfl
  · refine ⟨_, hb.ne', ?_⟩
    rw [Scene.readout_zero, Atoms.s0, Int.cast_natCast, base_cast]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Atoms.w, Atoms.b, feature, Features.w, Features.b, one_mul]
  · refine ⟨-((m + 1 : ℤ) * base D m), neg_ne_zero.mpr (by positivity), ?_⟩
    rw [Scene.readout_one hn, Atoms.s1, Int.cast_neg, Int.cast_mul,
      Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_natCast,
      base_cast, ← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Atoms.w, Atoms.b, feature, Features.factor, Features.w, Features.b,
      Features.a, Features.z]
    ring
  · have hd' := hd rfl
    refine ⟨(m + 1 : ℤ) * (m + 2) * base D m, by positivity, ?_⟩
    rw [Scene.readout_two hd' hn, Atoms.s2]
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    rw [base_cast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Atoms.w, Atoms.b, feature, Features.factor2, Features.factor, Features.w,
      Features.b, Features.a, Features.z, Features.dStar, ite_eq_left hd']
    ring

public theorem moment_ne (D : Dim) (m : ℕ) : (ray D).moment m ≠ 0 := by
  obtain ⟨z, hz, e⟩ := readout D m 0 (by decide) (by simp)
  rw [Scene.readout, iteratedDeriv_zero, Scene.move_zero] at e
  exact e.symm ▸ Int.cast_ne_zero.mpr hz

end Probe

end OAI.MathematicalPhysics.NewtonianGravity.Three.Prony
