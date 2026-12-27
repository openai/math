module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Mesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge
open scoped Classical


/-- At each clearance `k`, a partial evaluation map. We say that `r` trails to
`a` at clearance `k`; typically `a` is the numerator if `r` were evaluated in some
localization of A (but identities are exact, not just up to localization). -/
structure Trail (R A : Type*) [Ring R] [Algebra ℚ R] [Ring A] [Algebra ℚ A] where
  has : ℕ → R → A → Prop
  zero k : has k 0 0
  add {k x y a b} : has k x a → has k y b → has k (x + y) (a + b)
  smul (c : ℚ) {k x a} : has k x a → has k (c • x) (c • a)
  unique {k x a b} : has k x a → has k x b → a = b
  one : has 0 1 1
  mul {k l x y a b} : has k x a → has l y b → has (k+l) (x*y) (a*b)

namespace Trail

variable {R S A B : Type*} [Ring R] [Algebra ℚ R] [Ring A] [Algebra ℚ A]
  [Ring S] [Algebra ℚ S] [Ring B] [Algebra ℚ B] (T : Trail R A)

theorem sum {ι : Type*} {k} {s : Finset ι} {x : ι → R} {a : ι → A}
    (h : ∀ i ∈ s, T.has k (x i) (a i)) :
    T.has k (∑ i ∈ s, x i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp [T.zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact T.add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem pow {k x a} (h : T.has k x a) (n : ℕ) : T.has (k*n) (x^n) (a^n) := by
  induction n with
  | zero => simpa using T.one
  | succ n ih => rw [pow_succ, pow_succ, Nat.mul_succ]; exact T.mul ih h

theorem commute {k l x y a b} (hx : T.has k x a) (hy : T.has l y b)
    (h : Commute x y) : Commute a b :=
  T.unique (T.mul hx hy) (by rw [h.eq, add_comm]; exact T.mul hy hx)

def pull (φ : S →ₐ[ℚ] R) : Trail S A where
  has k x a := T.has k (φ x) a
  zero k := by rw [map_zero]; exact T.zero k
  one := by rw [map_one]; exact T.one
  add h g := by rw [map_add]; exact T.add h g
  smul c _ _ _ h := by rw [map_smul]; exact T.smul c h
  mul h g := by rw [map_mul]; exact T.mul h g
  unique := T.unique

def push (φ : A →ₐ[ℚ] B) : Trail R B where
  has k x b := ∃ a, T.has k x a ∧ φ a = b
  zero k := ⟨0, T.zero _, map_zero _⟩
  one := ⟨1, T.one, map_one _⟩
  add := by rintro k x y _ _ ⟨a,h,rfl⟩ ⟨b,g,rfl⟩; exact ⟨_, T.add h g, map_add ..⟩
  smul c := by rintro k x _ ⟨a,h,rfl⟩; exact ⟨_, T.smul c h, map_smul ..⟩
  mul := by rintro k l x y _ _ ⟨a,h,rfl⟩ ⟨b,g,rfl⟩; exact ⟨_, T.mul h g, map_mul ..⟩
  unique := by rintro k x _ _ ⟨a,h,rfl⟩ ⟨b,g,rfl⟩; rw [T.unique h g]

def restr (φ : B →ₐ[ℚ] A) (hφ : Function.Injective φ) : Trail R B where
  has k x b := T.has k x (φ b)
  zero k := by rw [map_zero]; exact T.zero k
  one := by rw [map_one]; exact T.one
  add h g := by rw [map_add]; exact T.add h g
  smul c _ _ _ h := by rw [map_smul]; exact T.smul c h
  mul h g := by rw [map_mul]; exact T.mul h g
  unique h g := hφ (T.unique h g)

end Trail

/-- Build a trail on monoid algebra. -/
structure MonoTrail (R M A : Type*) [Ring R] [Algebra ℚ R] [AddCommMonoid M]
    [Ring A] [Algebra ℚ A] where
  ok : ℕ → M → Prop
  zero : ok 0 0
  add {k l x y} : ok k x → ok l y → ok (k+l) (x+y)
  val : ℕ → M → R →ₗ[ℚ] A
  one : val 0 0 1 = 1
  mul {k l x y r s} : ok k x → ok l y →
    val (k+l) (x+y) (r*s) = val k x r * val l y s

namespace MonoTrail
open AddMonoidAlgebra

variable {R M A : Type*} [Ring R] [Algebra ℚ R] [AddCommMonoid M] [Ring A] [Algebra ℚ A]
  (T : MonoTrail R M A)

def eval (k : ℕ) : AddMonoidAlgebra R M →ₗ[ℚ] A :=
  ((Finsupp.lsum ℚ) (T.val k)).comp (coeffLinearEquiv ℚ).toLinearMap

theorem eval_apply (k) (p : AddMonoidAlgebra R M) :
    T.eval k p = ∑ x ∈ p.coeff.support, T.val k x (p.coeff x) := rfl

theorem eval_single (k x r) : T.eval k (single x r) = T.val k x r :=
  Finsupp.sum_single_index (h := fun x r => T.val k x r) (map_zero _)

def Good (k : ℕ) (p : AddMonoidAlgebra R M) : Prop :=
  ∀ x ∈ p.coeff.support, T.ok k x

theorem good_single {k x} (h : T.ok k x) (r) : T.Good k (single x r) := by
  intro y hy
  simp [Finsupp.single_apply] at hy
  exact hy.1 ▸ h

theorem good_mul {k l p q} (hp : T.Good k p) (hq : T.Good l q) :
    T.Good (k+l) (p*q) := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset p q hx)
  exact T.add (hp a ha) (hq b hb)

theorem eval_mul {k l p q} (hp : T.Good k p) (hq : T.Good l q) :
    T.eval (k+l) (p*q) = T.eval k p * T.eval l q := by
  rw [mul_def, Finsupp.sum, map_sum, T.eval_apply k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finsupp.sum, map_sum, T.eval_apply l, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => by rw [T.eval_single, T.mul (hp x hx) (hq y hy)]

def trail : Trail (AddMonoidAlgebra R M) A where
  has k p v := T.Good k p ∧ T.eval k p = v
  zero k := by simp [Good]
  one := by rw [one_def]; exact ⟨T.good_single T.zero _, (T.eval_single ..).trans T.one⟩
  unique h g := h.2.symm.trans g.2
  add := by
    rintro k p q _ _ ⟨hp,rfl⟩ ⟨hq,rfl⟩
    refine ⟨fun x hx => ?_, map_add ..⟩
    rcases Finset.mem_union.1 (Finsupp.support_add hx) with h|h
    · exact hp x h
    · exact hq x h
  smul := by
    rintro c k p _ ⟨hp,rfl⟩
    exact ⟨fun x hx => hp x (Finsupp.support_smul hx), map_smul ..⟩
  mul := by
    rintro k l p q _ _ ⟨hp,rfl⟩ ⟨hq,rfl⟩
    exact ⟨T.good_mul hp hq, T.eval_mul hp hq⟩

theorem has_single {k x} (h : T.ok k x) (r) :
    T.trail.has k (single x r) (T.val k x r) :=
  ⟨T.good_single h r, T.eval_single ..⟩

/-- Criterion to push a monoid algebra expression through another trail with the
same value `T.eval`, via checking monomials. -/
theorem through (U : Trail (AddMonoidAlgebra R M) A)
    (p : AddMonoidAlgebra R M) (k l)
    (h : ∀ x ∈ p.coeff.support, ∀ r, U.has l (single x r) (T.val k x r)) :
    U.has l p (T.eval k p) := by
  rw [eval_apply]
  convert U.sum (fun x hx => h x hx (p.coeff x))
  exact (sum_coeff_single p).symm

end MonoTrail

section

variable {ι A : Type*} [CommMonoid A]

def mpow (x : ι → A) (m : ι →₀ ℕ) : A := m.prod (fun i n => x i ^ n)

@[simp] theorem mpow_zero (x : ι → A) : mpow x 0 = 1 := by simp [mpow]

theorem mpow_add (x : ι → A) (m n) : mpow x (m+n) = mpow x m * mpow x n :=
  Finsupp.prod_add_index (by simp) (by simp [pow_add])

@[simp] theorem mpow_single (x : ι → A) (i : ι) :
    mpow x (.single i 1) = x i := by simp [mpow]

theorem exp_induct {motive : (ι →₀ ℕ) → Prop} (m)
    (zero : motive 0)
    (succ : ∀ m i, motive m → motive (m + Finsupp.single i 1)) : motive m := by
  induction m using Finsupp.induction with
  | zero => exact zero
  | single_add i k m _ hk ih =>
    rw [add_comm]
    clear hk
    induction k with
    | zero => simpa
    | succ n ih => rw [Finsupp.single_add, ← add_assoc]; exact succ _ _ ih

/-- Exponent-vector induction tracking a predicate on the support. -/
@[elab_as_elim] theorem exp_induct_on {motive : (ι →₀ ℕ) → Prop} (m)
    {P : ι → Prop} (hm : ∀ i ∈ m.support, P i)
    (zero : motive 0)
    (succ : ∀ m i, P i → motive m → motive (m + Finsupp.single i 1)) : motive m := by
  induction m using exp_induct with
  | zero => exact zero
  | succ m i ih =>
    exact succ m i (hm i (by simp)) (ih fun j hj => hm j (by simp [Finsupp.mem_support_iff.mp hj]))

end

open MvPolynomial (X)
open Finsupp (degree)

variable {ι A : Type*} [CommRing A] [Algebra ℚ A] (D : A) (x : ι → A)

def numTrail : MonoTrail ℚ (ι →₀ ℕ) A where
  ok k m := degree m ≤ k
  zero := by simp
  add h g := by rw [map_add]; exact add_le_add h g
  val k m := .toSpanSingleton _ _ (D ^ (k-degree m) * mpow x m)
  one := by simp
  mul {k l m n r s} h g := by
    have : k+l-degree (m+n) = k-degree m + (l-degree n) := by rw [map_add]; omega
    simp only [this, pow_add, mpow_add, LinearMap.toSpanSingleton_apply,
      smul_mul_smul_comm, mul_mul_mul_comm (D ^ (k-degree m)) (mpow x m)]

/-- Homogenized numerator. Reliable in total degree ≤ k. -/
def num (k : ℕ) : MvPolynomial ι ℚ →ₗ[ℚ] A := (numTrail D x).eval k

theorem num_apply (k) (p) :
    num D x k p = ∑ m ∈ p.support, p.coeff m • (D ^ (k-degree m) * mpow x m) :=
  rfl

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- Composition lemma: substitute into `p` and trail, getting an ordinary
homogenized expression. -/
theorem Trail.num_comp (T : Trail R A) (φ : MvPolynomial ι ℚ →ₐ[ℚ] R)
    {k l} {p : MvPolynomial ι ℚ} (hp : p.totalDegree ≤ k)
    (hD : T.has l 1 D) (hx : ∀ i ∈ p.vars, T.has l (φ (X i)) (x i)) :
    T.has (k*l) (φ p) (num D x k p) := by
  let U := T.pull φ
  have hu : U.has l 1 D := by change T.has l (φ 1) D; rwa [map_one]
  refine (numTrail D x).through U p k (k*l) ?_
  intro m hm r
  have md : degree m ≤ k := (MvPolynomial.le_totalDegree (p := p) hm).trans hp
  have unit : U.has (l*degree m) (AddMonoidAlgebra.single m 1) (mpow x m) := by
    refine exp_induct_on m (P := (· ∈ p.vars))
      (fun i hi => (MvPolynomial.mem_vars_iff_mem_support i).2 ⟨m,hm,hi⟩) ?_ ?_
    · rw [mpow_zero, map_zero, mul_zero]
      exact U.one
    intro m i hi ih
    have hi' : U.has l (AddMonoidAlgebra.single (.single i 1) 1) (x i) := hx i hi
    simpa [mul_add, AddMonoidAlgebra.single_mul_single, mpow_add] using U.mul ih hi'
  simpa [numTrail, ← mul_add, Nat.sub_add_cancel md, mul_comm l k,
    AddMonoidAlgebra.smul_single] using
    U.smul r (U.mul (U.pow hu (k-degree m)) unit)

section

variable {d : Type*}

/-- A Laurent multi-exponent fits clearance k. -/
def Fits (k : ℕ) (a : d → ℤ) : Prop := ∀ i, (a i).natAbs ≤ k

@[simp] theorem fits_zero (k : ℕ) : Fits k (0 : d → ℤ) := by simp [Fits]

theorem Fits.add {k l} {a b : d → ℤ} (ha : Fits k a) (hb : Fits l b) :
    Fits (k+l) (a+b) := fun i => by
  rw [Pi.add_apply]
  specialize ha i; specialize hb i
  omega

variable [Fintype d]

/-- Exponents when clearing `z^a` at clearance k, after substituting tᵢ/t₀.
The denominator at clearance 1 uses t₀ with multiplicity |d|. -/
def up (k : ℕ) (a : d → ℤ) : Option d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun
  | some i => (k + a i).toNat
  | none => ∑ i, (k - a i).toNat)

theorem up_some {k} {a : d → ℤ} (ha : Fits k a) (i) :
    (up k a (some i) : ℤ) = k + a i := by
  simp [up]
  specialize ha i
  omega

theorem up_add {k l} {a b : d → ℤ} (ha : Fits k a) (hb : Fits l b) :
    up (k+l) (a+b) = up k a + up l b := by
  ext (_|i)
  · simp [up, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    specialize ha i; specialize hb i
    omega
  · rw [Finsupp.add_apply]
    zify
    rw [up_some (ha.add hb), up_some ha, up_some hb]
    simp only [Pi.add_apply]
    omega

@[simp] theorem up_zero : up 0 (0 : d → ℤ) = 0 := by
  ext (_|i) <;> simp [up]

theorem degree_up {a : d → ℤ} {k} (ha : Fits k a) :
    degree (up k a) = Fintype.card d * (2*k) := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option]
  simp [up, ← Finset.sum_add_distrib]
  rw [show Fintype.card d * (2*k) = ∑ _i : d, 2*k by simp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  specialize ha i
  omega

def tv (t : Option d → A) (k : ℕ) (a : d → ℤ) : A := mpow t (up k a)

omit [Algebra ℚ A] in section

theorem tv_add (t : Option d → A) {k l} {a b}
    (ha : Fits k a) (hb : Fits l b) :
    tv t (k+l) (a+b) = tv t k a * tv t l b := by
  simp [tv, up_add ha hb, mpow_add]

@[simp] theorem tv_zero (t : Option d → A) :
    tv t 0 0 = 1 := by simp [tv]

end

abbrev Expo (d ι : Type*) := (d → ℤ) × (ι →₀ ℕ)

def Clears (l k : ℕ) (a : Expo d ι) : Prop :=
  l * degree a.2 ≤ k ∧ Fits (k - l * degree a.2) a.1

def Clear (l k : ℕ) (p : Poly d ι) : Prop :=
  ∀ a ∈ p.coeff.support, Clears l k a

/-- Joint homogenization and Laurent clearing. Auxiliary variables clear at `l`. -/
def polyTrail (t : Option d → A) (l : ℕ) (x : ι → A) :
    MonoTrail ℚ (Expo d ι) A where
  ok := Clears l
  zero := by simp [Clears]
  add {j k a b} ha hb := by
    have hs := ha.1; have ht := hb.1
    have : j+k-l*degree (a+b).2 = (j-l*degree a.2)+(k-l*degree b.2) := by
      rw [Prod.snd_add, map_add, mul_add]; omega
    rw [Clears, this, Prod.snd_add, map_add, mul_add]
    exact ⟨add_le_add hs ht, ha.2.add hb.2⟩
  val k a := .toSpanSingleton _ _ (tv t (k-l*degree a.2) a.1 * mpow x a.2)
  one := by simp
  mul {j k a b r s} ha hb := by
    have hs := ha.1; have ht := hb.1
    have : j+k-l*degree (a+b).2 = (j-l*degree a.2)+(k-l*degree b.2) := by
      rw [Prod.snd_add, map_add, mul_add]; omega
    simp only [this, LinearMap.toSpanSingleton_apply]
    rw [Prod.snd_add, Prod.fst_add, tv_add t ha.2 hb.2, mpow_add,
      mul_mul_mul_comm, smul_mul_smul_comm]

/-- Cleared numerator in the joint case. -/
def pn (t : Option d → A) (l : ℕ) (x : ι → A) (k : ℕ) : Poly d ι →ₗ[ℚ] A :=
  (polyTrail t l x).eval k

theorem pn_apply (t : Option d → A) (l : ℕ) (x : ι → A) (k) (p) :
    pn t l x k p = ∑ a ∈ p.coeff.support,
      p.coeff a • (tv t (k-l*degree a.2) a.1 * mpow x a.2) := rfl

theorem pn_mul (t : Option d → A) (x : ι → A) {l k j} {p q}
    (hp : Clear l k p) (hq : Clear l j q) :
    pn t l x (k+j) (p*q) = pn t l x k p * pn t l x j q :=
  (polyTrail t l x).eval_mul hp hq

theorem pn_has (t : Option d → A) (x : ι → A) {l k p}
    (hp : Clear l k p) :
    (polyTrail t l x).trail.has k p (pn t l x k p) := ⟨hp, rfl⟩

theorem pn_unit (t : Option d → A) (l) (x : ι → A) (k) :
    (polyTrail t l x).trail.has k 1 (tv t k 0) := by
  constructor
  · exact (polyTrail t l x).good_single (x := 0) (by simp [polyTrail, Clears]) 1
  · rw [AddMonoidAlgebra.one_def, MonoTrail.eval_single]
    simp [polyTrail]

theorem Trail.pn_comp (T : Trail R A) (t : Option d → A) (x : ι → A)
    (φ : Poly d ι →ₐ[ℚ] R)
    {l k p} (hp : Clear l k p)
    (hz : ∀ j a, Fits j a → T.has j (φ (.z a)) (tv t j a))
    (hx : ∀ i, T.has l (φ (.X i)) (x i)) :
    T.has k (φ p) (pn t l x k p) := by
  let U := T.pull φ
  have mon (m : ι →₀ ℕ) :
      U.has (l*degree m) (.single (0,m) 1) (mpow x m) := by
    induction m using exp_induct with
    | zero =>
      rw [map_zero, mul_zero, mpow_zero]
      exact U.one
    | succ m i ih =>
      have hi : U.has l (.single (0,Finsupp.single i 1) 1) (x i) := hx i
      simpa [mul_add, AddMonoidAlgebra.single_mul_single, mpow_add, Prod.mk_add_mk] using U.mul ih hi
  refine (polyTrail t l x).through U p k k ?_
  rintro ⟨a,m⟩ ham r
  have md : l*degree m ≤ k := (hp _ ham).1
  have h : U.has (k-l*degree m) (.single (a,0) 1) (tv t (k-l*degree m) a) :=
    hz _ a (hp _ ham).2
  simpa [polyTrail, Nat.sub_add_cancel md, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.smul_single, Prod.mk_add_mk] using U.smul r (U.mul h (mon m))

end

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
