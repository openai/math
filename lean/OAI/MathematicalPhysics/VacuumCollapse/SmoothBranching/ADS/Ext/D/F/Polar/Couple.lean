module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Price pairs

We use these for leading coefficients: both values cost `p` and the
error costs `p + η`. Products simply add costs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Auction
open ZoomCalc

variable {A B : Type} [Prices A] [Prices B] {η p q : ℝ}
variable {a a' : A} {b b' : B}

/-- Promise a uniform error rate across an estimate. -/
@[price_def]
def Couple [Sub A] (η p : ℝ) (x y : A) : Prop :=
  Price p x ∧ Price p y ∧ Price (p + η) (x - y)

namespace Couple

variable {ι j : Type}

section
variable [Sub A] {θ : ℝ}

theorem left (h : Couple η p a a') : Price p a := h.1

theorem right (h : Couple η p a a') : Price p a' := h.2.1

theorem err (h : Couple η p a a') : Price (p + η) (a - a') := h.2.2

theorem weaken (h : Couple η p a a') (hle : q ≤ p ∧ q + θ ≤ p + η) : Couple θ q a a' :=
  ⟨h.left.mono hle.1, h.right.mono hle.1, h.err.mono hle.2⟩

theorem mono (h : Couple η p a a') (hle : q ≤ p) : Couple η q a a' :=
  h.weaken ⟨hle, by gcongr⟩

theorem map [Sub B] (h : Couple η p a a') (f : A → B)
    (sub : ∀ x y, f (x - y) = f x - f y)
    (norm : ∀ {r x}, Price r x → Price r (f x)) :
    Couple η p (f a) (f a') :=
  ⟨norm h.left, norm h.right, sub a a' ▸ norm h.err⟩

theorem apply {x y : ι → A} (h : Couple η p x y) (i) : Couple η p (x i) (y i) :=
  ⟨h.left i, h.right i, h.err i⟩

theorem entry {x y : Matrix ι j A} (h : Couple η p x y) (i k) : Couple η p (x i k) (y i k) :=
  ⟨h.left i k, h.right i k, h.err i k⟩

theorem pi {x y : ι → A} (h : ∀ i, Couple η p (x i) (y i)) : Couple η p x y :=
  ⟨fun i => (h i).left, fun i => (h i).right, fun i => (h i).err⟩

theorem mat {x y : Matrix ι j A} (h : ∀ i k, Couple η p (x i k) (y i k)) : Couple η p x y :=
  pi fun i => pi (h i)

theorem transpose {x y : Matrix ι j A} (h : Couple η p x y) :
    Couple η p x.transpose y.transpose :=
  mat fun i k => h.entry k i

end

section
variable [AddCommGroup A] [PriceGroup A] {c c' : A}

theorem refl (h : Price p a) : Couple η p a a :=
  ⟨h, h, by simp⟩

theorem zero : Couple η p (0 : A) 0 := refl Price.zero

theorem symm (h : Couple η p a a') : Couple η p a' a :=
  ⟨h.right, h.left, h.err.sub_symm⟩

theorem trans (h : Couple η p a a') (g : Couple η p a' c) : Couple η p a c :=
  ⟨h.left, g.right, h.err.sub_trans g.err⟩

theorem of_right (h : Price p a') (g : Price (p + η) (a - a')) (pos : 0 ≤ η) :
    Couple η p a a' := by
  refine ⟨?_, h, g⟩
  simpa using (g.mono (le_add_of_nonneg_right pos)).add h

theorem add (h : Couple η p a a') (g : Couple η p c c') :
    Couple η p (a + c) (a' + c') := by
  refine ⟨h.left.add g.left, h.right.add g.right, ?_⟩
  rw [add_sub_add_comm]
  exact h.err.add g.err

theorem neg (h : Couple η p a a') : Couple η p (-a) (-a') :=
  h.map _ (fun x y => neg_sub' x y) (fun h => h.neg)

theorem sub (h : Couple η p a a') (g : Couple η p c c') :
    Couple η p (a - c) (a' - c') := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem add' (h : Couple η p a a') (g : Couple η q c c') :
    Couple η (min p q) (a + c) (a' + c') :=
  (h.mono (min_le_left ..)).add (g.mono (min_le_right ..))

theorem sub' (h : Couple η p a a') (g : Couple η q c c') :
    Couple η (min p q) (a - c) (a' - c') :=
  (h.mono (min_le_left ..)).sub (g.mono (min_le_right ..))

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → A}
    (h : ∀ i ∈ s, Couple η p (f i) (g i)) : Couple η p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  refine ⟨Price.sum fun i hi => (h i hi).left, Price.sum fun i hi => (h i hi).right, ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Price.sum fun i hi => (h i hi).err

end

section
variable [Ring A]

theorem smul [AddCommGroup B] [PriceGroup B] [Module A B] [PriceSMul A B]
    (h : Couple η p a a') (g : Couple η q b b') : Couple η (p + q) (a • b) (a' • b') := by
  refine ⟨h.left.smul g.left, h.right.smul g.right, Price.sub_trans (b := a' • b) ?_ ?_⟩
  · rw [← sub_smul, add_right_comm]
    exact h.err.smul g.left
  · rw [← smul_sub, add_assoc]
    exact h.right.smul g.err

variable [PriceGroup A]

theorem one [PriceOne A] : Couple η 0 (1 : A) 1 := refl Price.one

theorem ofNat [PriceOne A] (n : ℕ) [n.AtLeastTwo] :
    Couple η 0 (ofNat(n) : A) ofNat(n) := refl (Price.ofNat n)

variable [PriceMul A]

theorem mul {c c' : A} (h : Couple η p a a') (g : Couple η q c c') :
    Couple η (p + q) (a * c) (a' * c') :=
  h.smul g

theorem pow [PriceOne A] (h : Couple η p a a') (n : ℕ) : Couple η (n * p) (a ^ n) (a' ^ n) := by
  induction n with
  | zero => simpa using (one (A := A) (η := η))
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul h

open scoped Matrix

variable [Fintype ι]

theorem dotProduct {x x' y y' : ι → A} (h : Couple η p x x') (g : Couple η q y y') :
    Couple η (p + q) (x ⬝ᵥ y) (x' ⬝ᵥ y') :=
  sum fun i _ => (h.apply i).mul (g.apply i)

theorem mulVec {x x' : Matrix j ι A} {y y' : ι → A}
    (h : Couple η p x x') (g : Couple η q y y') :
    Couple η (p + q) (x *ᵥ y) (x' *ᵥ y') :=
  pi fun k => (pi (h.entry k)).dotProduct g

theorem matMul {n : Type} {x x' : Matrix j ι A} {y y' : Matrix ι n A}
    (h : Couple η p x x') (g : Couple η q y y') :
    Couple η (p + q) (x * y) (x' * y') :=
  mat fun k l => sum fun i _ => (h.entry k i).mul (g.entry i l)

end

section
variable [CommRing A] [PriceGroup A] [PriceOne A] [PriceMul A]

theorem prod {ι : Type*} {s : Finset ι} {f g : ι → A} {w : ι → ℝ}
    (h : ∀ i ∈ s, Couple η (w i) (f i) (g i)) :
    Couple η (∑ i ∈ s, w i) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (one (A := A) (η := η))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

section
variable [Field A] [PriceGroup A] [PriceMul A] [PriceInv A]

theorem inv (h : Couple η p a a') (hl : Low q a) (hr : Low q a') :
    Couple η (p - 2 * q) a⁻¹ a'⁻¹ := by
  have pq := h.left.le hl
  refine ⟨hl.inv.mono (by price [pq]), hr.inv.mono (by price [pq]), ?_⟩
  have el := hl.ne_zero
  have er := hr.ne_zero
  rw [show a⁻¹ - a'⁻¹ = (a' - a) * a⁻¹ * a'⁻¹ by field_simp]
  exact ((h.symm.err.mul hl.inv).mul hr.inv).mono (by price [])

theorem div_const (h : Couple η p a a') {c : A} (hc : Low q c) :
    Couple η (p - q) (a / c) (a' / c) := by
  simpa only [sub_eq_add_neg, div_eq_mul_inv] using h.mul (refl hc.inv)

theorem div_unit (h : Couple η p a a') {c : A} (hc : Low 0 c) :
    Couple η p (a / c) (a' / c) := by
  simpa only [sub_zero] using h.div_const hc

end

variable [Zoom]
open scoped ComplexConjugate

theorem ofK {x y : K} (h : Couple η p x y) : Couple η p (x : KC) (y : KC) :=
  h.map _ KC.ofK_sub Price.ofK

theorem «conj» {x y : KC} (h : Couple η p x y) : Couple η p (conj x) (conj y) :=
  h.map _ (map_sub _) Price.conj

theorem re {x y : KC} (h : Couple η p x y) : Couple η p x.re y.re :=
  h.map _ KC.sub_re Price.re

end Couple

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar
