module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Polynomial functions on a line

For the experiments in ADS jfabric (F E5) we meet finite-degree
polynomials in action variables, in pitch, in radial position, etc.
Here: univariate basics, with arbitrary vector coefficients, over our
field `K`.

* `LowDegree d f` means `f` is given by a power sum through `x^d`.
  Construction rules below.
* Interpolation (`interpolate`, `ext_grid`); coefficient extraction
  (`cut`, linear, and `expand`).
* Price extrapolation (`price_grid`; `price_iff` on whole ball vs
  coefficients) and Lipschitz (`lip`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open Finset (range)

variable [Zoom]

/-- Degree at most `d`. -/
def LowDegree {E : Type*} [AddCommMonoid E] [Module K E] (d : ℕ) (f : K → E) : Prop :=
  ∃ c : ℕ → E, ∀ x, f x = ∑ i ∈ range (d+1), x^i • c i

namespace LowDegree

variable {d e i : ℕ} {E F G : Type*}

section

variable [AddCommMonoid E] [Module K E] {f g : K → E}

theorem congr (h : LowDegree d f) (hfg : ∀ x, f x = g x) : LowDegree d g :=
  funext hfg ▸ h

theorem monomial (hi : i ≤ d) (a : E) : LowDegree d (fun x => x^i • a) := by
  refine ⟨fun j => if i = j then a else 0, fun x => ?_⟩
  beta_reduce
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
  · rw [ite_eq_left rfl]
  · intro j _ h
    rw [ite_eq_right (Ne.symm h), smul_zero]

theorem const (a : E) : LowDegree d (fun _ => a) :=
  (monomial (Nat.zero_le d) a).congr fun _ => by rw [pow_zero, one_smul]

theorem X : LowDegree 1 (fun x => x) :=
  (monomial (le_refl 1) (1 : K)).congr fun _ => by rw [pow_one, smul_eq_mul, mul_one]

theorem add (h : LowDegree d f) (h' : LowDegree d g) :
    LowDegree d (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨fun i => a i + b i, fun x => by simp only [ha, hb, smul_add, Finset.sum_add_distrib]⟩

theorem sum {ι : Type*} {s : Finset ι} {f : K → ι → E}
    (h : ∀ i ∈ s, LowDegree d (fun x => f x i)) :
    LowDegree d (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem mono (h : LowDegree d f) (hle : d ≤ e) : LowDegree e f := by
  obtain ⟨a, ha⟩ := h
  rw [funext ha]
  exact sum fun i hi => .monomial ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hle) _

/-- Induct starting with monomials `x^i • a`. -/
@[elab_as_elim]
theorem induction {P : (K → E) → Prop} (h : LowDegree d f)
    (monomial : ∀ i, i ≤ d → ∀ a : E, P (fun x => x^i • a))
    (add : ∀ {f g}, LowDegree d f → LowDegree d g → P f → P g → P (fun x => f x + g x)) :
    P f := by
  obtain ⟨a, ha⟩ := h
  rw [funext ha]
  suffices ∀ s : Finset ℕ, (∀ i ∈ s, i ≤ d) → P (fun x => ∑ i ∈ s, x^i • a i) from
    this _ fun _ hi => Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  intro s hs
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, smul_zero] using monomial d le_rfl 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hi := hs i (Finset.mem_insert_self ..)
    have hs' j (hj : j ∈ s) := hs j (Finset.mem_insert_of_mem hj)
    exact add (.monomial hi _) (sum fun _ hj => .monomial (hs' _ hj) _)
      (monomial _ hi _) (ih hs')

theorem map [AddCommMonoid F] [Module K F] (h : LowDegree d f) (L : E →ₗ[K] F) :
    LowDegree d (fun x => L (f x)) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨fun i => L (a i), fun _ => by simp only [ha, map_sum, map_smul]⟩

theorem map' [AddCommMonoid F] [Module K F] (h : LowDegree d f)
    (L : E → F) (ha : ∀ a b, L (a+b) = L a + L b)
    (hs : ∀ (x : K) a, L (x • a) = x • L a) :
    LowDegree d (fun x => L (f x)) :=
  h.map { toFun := L, map_add' := ha, map_smul' := hs }

variable [AddCommMonoid F] [Module K F] [AddCommMonoid G] [Module K G]

theorem bilin {g : K → F} (hf : LowDegree d f) (hg : LowDegree e g)
    (L : E → F → G)
    (al : ∀ a b c, L (a+b) c = L a c + L b c)
    (ar : ∀ a b c, L a (b+c) = L a b + L a c)
    (sl : ∀ (x : K) a b, L (x • a) b = x • L a b)
    (sr : ∀ a (x : K) b, L a (x • b) = x • L a b) :
    LowDegree (d+e) (fun x => L (f x) (g x)) := by
  refine induction hf ?_ ?_
  · intro i hi a
    refine induction hg ?_ ?_
    · intro j hj b
      simp only [sl, sr, smul_smul, ← pow_add]
      exact .monomial (Nat.add_le_add hi hj) _
    · intro g h _ _ ih₁ ih₂
      simp only [ar]
      exact ih₁.add ih₂
  · intro g h _ _ ih₁ ih₂
    simp only [al]
    exact ih₁.add ih₂

end

section Group

variable [AddCommGroup E] [Module K E] {f g : K → E}

theorem neg (h : LowDegree d f) : LowDegree d (fun x => -f x) :=
  h.map' _ neg_add (fun _ _ => (smul_neg ..).symm)

theorem sub (h : LowDegree d f) (g' : LowDegree d g) :
    LowDegree d (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact h.add g'.neg

end Group

section SMul

variable [AddCommMonoid E] [Module K E] {f : K → E}
variable {R : Type*}

theorem const_smul [DistribSMul R E] [SMulCommClass R K E] (h : LowDegree d f) (a : R) :
    LowDegree d (fun x => a • f x) :=
  h.map' _ (smul_add a) (smul_comm a)

variable [Semiring R] [Module K R] [Module R E] [IsScalarTower K R E] {g : K → R}

theorem smul_const (h : LowDegree d g) (a : E) :
    LowDegree d (fun x => g x • a) :=
  h.map' (· • a) (fun _ _ => add_smul ..) (fun _ _ => smul_assoc ..)

theorem smul [SMulCommClass R K E] (h : LowDegree d g) (h' : LowDegree e f) :
    LowDegree (d+e) (fun x => g x • f x) :=
  h.bilin h' _ add_smul smul_add smul_assoc smul_comm

end SMul

section Mul

variable {R : Type*} [Semiring R] [Module K R] {f g : K → R}

theorem const_mul [SMulCommClass R K R] (h : LowDegree d f) (a : R) :
    LowDegree d (fun x => a * f x) :=
  h.const_smul a

variable [IsScalarTower K R R]

theorem mul_const (h : LowDegree d f) (a : R) :
    LowDegree d (fun x => f x * a) :=
  h.smul_const a

variable [SMulCommClass R K R]

theorem mul (h : LowDegree d f) (h' : LowDegree e g) :
    LowDegree (d+e) (fun x => f x * g x) :=
  h.smul h'

theorem pow (h : LowDegree d f) (n : ℕ) :
    LowDegree (d*n) (fun x => (f x)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact ih.mul h

end Mul

theorem prod {R : Type*} [CommSemiring R] [Module K R]
    [IsScalarTower K R R] [SMulCommClass R K R]
    {ι : Type*} {s : Finset ι} {f : K → ι → R} {D : ι → ℕ}
    (h : ∀ i ∈ s, LowDegree (D i) (fun x => f x i)) :
    LowDegree (∑ i ∈ s, D i) (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem comp [AddCommMonoid E] [Module K E] {f : K → E} {g : K → K}
    (h : LowDegree d f) (h' : LowDegree e g) :
    LowDegree (d*e) (fun x => f (g x)) := by
  refine induction h ?_ (fun _ _ ih₁ ih₂ => ih₁.add ih₂)
  intro i hi a
  rw [Nat.mul_comm]
  exact ((h'.pow i).smul_const a).mono (Nat.mul_le_mul_left _ hi)

theorem affine [AddCommMonoid E] [Module K E] {f : K → E} (h : LowDegree d f) (a b : K) :
    LowDegree d (fun x => f (a*x+b)) := by
  simpa only [Nat.mul_one] using h.comp ((X.const_mul a).add (const b))

section Pi

variable {ι : Type*} {A : ι → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, Module K (A i)]
variable {f : K → (i : ι) → A i}

theorem apply (h : LowDegree d f) (i : ι) : LowDegree d (fun x => f x i) :=
  h.map (LinearMap.proj i)

theorem pi (h : ∀ i, LowDegree d (fun x => f x i)) : LowDegree d f := by
  choose c hc using h
  refine ⟨fun n i => c i n, fun x => ?_⟩
  funext i
  rw [Finset.sum_apply]
  exact hc i x

theorem pi_iff : LowDegree d f ↔ ∀ i, LowDegree d (fun x => f x i) :=
  ⟨apply, pi⟩

end Pi

section Matrix

variable {ι κ : Type*} [AddCommMonoid E] [Module K E]
variable {f : K → Matrix ι κ E}

theorem matrix_iff :
    LowDegree d f ↔ ∀ i j, LowDegree d (fun x => f x i j) := by
  change LowDegree d (fun x i j => f x i j) ↔ _
  simp only [pi_iff]

theorem entry (h : LowDegree d f) (i : ι) (j : κ) : LowDegree d (fun x => f x i j) :=
  matrix_iff.mp h i j

end Matrix

open Polynomial

theorem eval_K {p : K[X]} (h : p.natDegree ≤ d) :
    LowDegree d (fun x => p.eval x) :=
  ⟨p.coeff, fun x => (eval_eq_sum_range' (Nat.lt_succ_of_le h) x).trans
    (Finset.sum_congr rfl fun _ _ => mul_comm ..)⟩

theorem eval {R : Type*} [CommSemiring R] [Algebra K R]
    {p : R[X]} (h : p.natDegree ≤ d) :
    LowDegree d (fun x => p.eval (algebraMap K R x)) := by
  refine ⟨p.coeff, fun x => (eval_eq_sum_range' (Nat.lt_succ_of_le h) _).trans
    (Finset.sum_congr rfl fun _ _ => ?_)⟩
  rw [Algebra.smul_def, map_pow, mul_comm]

/-! ## Interpolation -/

section

variable [AddCommMonoid E] [Module K E] {v : Fin (d+1) → K} {f : K → E}

/-- Cardinal interpolation polynomial for one node. -/
def lid (v : Fin (d+1) → K) (j : Fin (d+1)) (x : K) : K :=
  (Lagrange.basis Finset.univ v j).eval x

theorem lid_prod (v : Fin (d+1) → K) (j : Fin (d+1)) (x : K) :
    lid v j x = ∏ i ∈ Finset.univ.erase j, (v j - v i)⁻¹ * (x - v i) := by
  simp only [lid, Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_sub,
    eval_X, eval_C]

theorem lid_low (hv : Function.Injective v) (j : Fin (d+1)) : LowDegree d (lid v j) := by
  apply eval_K
  rw [Lagrange.natDegree_basis hv.injOn (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel]

theorem lid_node (hv : Function.Injective v) (j i : Fin (d+1)) :
    lid v j (v i) = if j = i then 1 else 0 := by
  split_ifs with h
  · subst j
    exact Lagrange.eval_basis_self hv.injOn (Finset.mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (Finset.mem_univ _)

private theorem interp_mono (hv : Function.Injective v) (hi : i ≤ d) :
    Polynomial.X ^ i = ∑ j, C ((v j)^i) * Lagrange.basis Finset.univ v j := by
  have h : (Polynomial.X ^ i : K[X]).degree < (Finset.univ : Finset (Fin (d+1))).card := by
    rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hi
  simpa only [Lagrange.interpolate_apply, eval_pow, eval_X] using
    Lagrange.eq_interpolate hv.injOn h

/-- Evaluation by linear combination of node values. -/
theorem interpolate (h : LowDegree d f) (hv : Function.Injective v) (x : K) :
    f x = ∑ j, lid v j x • f (v j) := by
  refine induction h ?_ ?_
  · intro i hi a
    have g := congrArg (Polynomial.eval x) (interp_mono hv hi)
    rw [eval_pow, eval_X, eval_finsetSum] at g
    beta_reduce
    rw [g, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, lid, smul_smul, mul_comm]
  · intro f g _ _ ih₁ ih₂
    beta_reduce
    rw [ih₁, ih₂]
    simp only [smul_add, Finset.sum_add_distrib]

theorem ext_grid {g : K → E} (hf : LowDegree d f) (hg : LowDegree d g)
    (hv : Function.Injective v) (h : ∀ j, f (v j) = g (v j)) :
    f = g := by
  funext x
  rw [hf.interpolate hv x, hg.interpolate hv x]
  simp only [h]

/-- The natural number grid. -/
def mesh (d : ℕ) (j : Fin (d+1)) : K := j.val

theorem mesh_inj : Function.Injective (mesh d) :=
  Nat.cast_injective.comp Fin.val_injective

/-- Weight to extract coefficient of power `i`. -/
def dial (d i : ℕ) (j : Fin (d+1)) : K :=
  (Lagrange.basis Finset.univ (mesh d) j).coeff i

theorem dial_pow {k : ℕ} (hk : k ≤ d) (i : ℕ) :
    ∑ j, dial d i j * (mesh d j)^k = if i = k then 1 else 0 := by
  have g := congrArg (fun p : K[X] => p.coeff i) (interp_mono mesh_inj hk)
  simp only [coeff_X_pow, finsetSum_coeff, coeff_C_mul] at g
  rw [g]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-- Extract a coefficient from a power sum through `x^d`, by a linear
combination of values on the natural number grid. -/
def cut (d i : ℕ) : (K → E) →ₗ[K] E where
  toFun f := ∑ j, dial d i j • f (mesh d j)
  map_add' f g := by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' x f := by
    simp only [RingHom.id_apply, Finset.smul_sum, Pi.smul_apply, smul_comm _ x]

theorem cut_apply (d i : ℕ) (f : K → E) :
    cut d i f = ∑ j, dial d i j • f (mesh d j) := rfl

theorem cut_monomial {k : ℕ} (hk : k ≤ d) (i : ℕ) (a : E) :
    cut d i (fun x => x^k • a) = if i = k then a else 0 := by
  simp only [cut_apply, smul_smul, ← Finset.sum_smul, dial_pow hk, ite_smul, one_smul, zero_smul]

theorem cut_of_sum {a : ℕ → E} (h : ∀ x, f x = ∑ k ∈ range (d+1), x^k • a k)
    (hi : i ≤ d) : cut d i f = a i := by
  have : f = ∑ k ∈ range (d+1), (fun x : K => x^k • a k) := by
    funext x
    rw [Finset.sum_apply]
    exact h x
  rw [this, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
  · rw [cut_monomial hi, ite_eq_left rfl]
  · intro k hk hne
    rw [cut_monomial (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), ite_eq_right (Ne.symm hne)]

theorem expand (h : LowDegree d f) (x : K) :
    f x = ∑ i ∈ range (d+1), x^i • cut d i f := by
  obtain ⟨a, ha⟩ := h
  refine (ha x).trans (Finset.sum_congr rfl fun i hi => ?_)
  rw [cut_of_sum ha (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem cut_high (hi : d < i) (f : K → E) : cut d i f = 0 := by
  rw [cut_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [dial, coeff_eq_zero_of_natDegree_lt, zero_smul]
  rwa [Lagrange.natDegree_basis mesh_inj.injOn hj, Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

theorem cut_mono (h : LowDegree d f) (hle : d ≤ e) (i : ℕ) :
    cut e i f = cut d i f := by
  refine induction h ?_ ?_
  · intro k hk a
    rw [cut_monomial (hk.trans hle), cut_monomial hk]
  · intro f g _ _ ih₁ ih₂
    change cut e i (f+g) = cut d i (f+g)
    rw [map_add, ih₁, ih₂, map_add]

theorem cut_zero (h : LowDegree d f) : cut d 0 f = f 0 := by
  symm
  rw [h.expand 0, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr d.zero_lt_succ)]
  · rw [pow_zero, one_smul]
  · intro i _ hi
    rw [zero_pow hi, zero_smul]

end

theorem dial_price (d i : ℕ) (j : Fin (d+1)) : Price 0 (dial d i j) := by
  let v (j : Fin (d+1)) : ℝ := j.val
  have : Lagrange.basis Finset.univ (mesh d) j =
      (Lagrange.basis Finset.univ v j).map K.real := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, mesh, v, Polynomial.map_prod,
      Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, _root_.map_sub, map_inv₀,
      map_natCast, Polynomial.map_natCast]
  rw [dial, this, coeff_map]
  exact Price.real _

end LowDegree

/-! ## Price estimates -/

/-- Nodes in the price-zero ball with pairwise gaps of exact price zero. -/
structure Roomy {ι : Type*} (v : ι → K) : Prop where
  price : ∀ i, Price 0 (v i)
  gap : Pairwise fun i j => Low 0 (v i - v j)

variable {ι : Type*} {v v' : ι → K} {d : ℕ}

theorem Roomy.inj (h : Roomy v) : Function.Injective v :=
  fun _ _ e => by_contra fun hne => (h.gap hne).ne_zero (sub_eq_zero.mpr e)

theorem Roomy.comp {κ : Type*} {f : κ → ι} (h : Roomy v) (hf : Function.Injective f) :
    Roomy (v ∘ f) :=
  ⟨fun _ => h.price _, fun _ _ hne => h.gap (hf.ne hne)⟩

theorem Roomy.real {f : ι → ℝ} (hf : Function.Injective f) :
    Roomy (fun i => K.real (f i)) := by
  refine ⟨fun _ => Price.real _, fun {i j} hne => ?_⟩
  beta_reduce
  rw [← map_sub]
  exact (ExactPrice.real (sub_ne_zero.mpr (hf.ne hne))).low

theorem Roomy.natCast : Roomy (fun i : ℕ => (i : K)) := by
  simpa only [map_natCast] using Roomy.real Nat.cast_injective

theorem Roomy.perturb (h : Roomy v) (h' : ∀ i, High 0 (v' i - v i)) : Roomy v' := by
  constructor
  · intro i
    simpa only [sub_add_cancel] using (h' i).price.add (h.price i)
  · intro i j hne
    have e : v' i - v' j = v i - v j + ((v' i - v i) - (v' j - v j)) := by abel
    exact e ▸ (h.gap hne).add ((h' i).sub (h' j))

namespace LowDegree

theorem roomy_mesh : Roomy (mesh d) :=
  Roomy.natCast.comp Fin.val_injective

variable {x y : K} {p q : ℝ}

theorem lid_price {v : Fin (d+1) → K} (hv : Roomy v)
    (j : Fin (d+1)) (hx : Price 0 x) :
    Price 0 (lid v j x) := by
  rw [lid_prod]
  refine (Price.prod (P := fun _ => 0) fun i hi => ?_).mono (by rw [Finset.sum_const_zero])
  simpa only [neg_zero, add_zero] using
    (hv.gap (Ne.symm (Finset.mem_erase.mp hi).1)).inv.mul (hx.sub (hv.price i))

variable {E : Type} [AddCommGroup E] [Module K E]
variable [Prices E] [PriceGroup E] [PriceSMul K E] {f : K → E}

/-- Extrapolate to the whole ball. -/
theorem price_grid {v : Fin (d+1) → K} (h : LowDegree d f) (hv : Roomy v)
    (hg : ∀ j, Price p (f (v j))) :
    ∀ x, Price 0 x → Price p (f x) := by
  intro x hx
  rw [h.interpolate hv.inj x]
  exact Price.sum fun i _ => ((lid_price hv i hx).smul (hg i)).mono (zero_add _).ge

theorem cut_price (h : ∀ x, Price 0 x → Price p (f x)) (d i : ℕ) :
    Price p (cut d i f) := by
  rw [cut_apply]
  exact Price.sum fun j _ =>
    ((dial_price d i j).smul (h _ (roomy_mesh.price j))).mono (zero_add _).ge

theorem price_iff (h : LowDegree d f) :
    (∀ x, Price 0 x → Price p (f x)) ↔ ∀ i, Price p (cut d i f) := by
  refine ⟨fun g => cut_price g d, fun g x hx => ?_⟩
  rw [h.expand x]
  exact Price.sum fun i _ => ((hx.pow i).smul (g i)).mono (by rw [mul_zero, zero_add])

/-- Extrapolate to large radii, paying the degree. -/
theorem grow (h : LowDegree d f) (g : ∀ x, Price 0 x → Price p (f x))
    (hq : q ≤ 0) (hx : Price q x) :
    Price (d*q + p) (f x) := by
  rw [h.expand x]
  apply Price.sum
  intro i hi
  have hi' : (i:ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact ((hx.pow i).mono (mul_le_mul_of_nonpos_right hi' hq)).smul (cut_price g d i)

private theorem diff_pow (hx : Price 0 x) (hy : Price 0 y)
    (h : Price q (x-y)) (i : ℕ) :
    Price q (x^i - y^i) := by
  induction i with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact .zero
  | succ i ih =>
    rw [pow_succ, pow_succ]
    apply Price.sub_trans (b := x^i * y)
    · simpa only [mul_sub, mul_zero, zero_add] using (hx.pow i).mul h
    · simpa only [sub_mul, add_zero] using ih.mul hy

theorem lip (h : LowDegree d f) (g : ∀ x, Price 0 x → Price p (f x))
    (hx : Price 0 x) (hy : Price 0 y) (hxy : Price q (x-y)) :
    Price (q+p) (f x - f y) := by
  rw [h.expand x, h.expand y, ← Finset.sum_sub_distrib]
  apply Price.sum
  intro i _
  rw [← sub_smul]
  exact (diff_pow hx hy hxy i).smul (cut_price g d i)

end LowDegree

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
