module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BV
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Tactic.Linarith

/-!
### Numerical batching calculus for layers

Encode correction-count-indexed solutions by polynomials; cut off linearly.
Batched approximation is preserved by bounded contractions (budgeting
enough precision) and two-stage products.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
noncomputable section

/-- Charge monoid algebra (polynomials in the intended case of finite C). -/
abbrev Charged (C : Type) := AddMonoidAlgebra ℚ (C → ℕ)

open AddMonoidAlgebra (single)

variable {C : Type}

/-- Scalar in the charged ring. -/
def sc : ℚ →+* Charged C := AddMonoidAlgebra.singleZeroRingHom

@[simp] theorem sc_mul_single (x y : ℚ) (f : C → ℕ) :
    sc x * single f y = single f (x*y) := by
  change single 0 _ * _ = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add]

@[simp] theorem single_mul_sc (x y : ℚ) (f : C → ℕ) :
    single f x * sc y = single f (x*y) := by
  rw [mul_comm, sc_mul_single, mul_comm]

/-- Extend charge vector into one of two coordinates, zero charges
in the other. -/
def sideCharge (b : Bool) : (C → ℕ) →+ (Bool × C → ℕ) where
  toFun f := fun j ↦ if j.1 = b then f j.2 else 0
  map_zero' := by ext; simp
  map_add' := by intro _ _; ext j; by_cases h : j.1 = b <;> simp [h]

def side (b : Bool) : Charged C →+* Charged (Bool × C) :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (sideCharge b)

@[simp] theorem side_single (b : Bool) (f : C → ℕ) (x : ℚ) :
    side b (single f x) = single (sideCharge b f) x :=
  AddMonoidAlgebra.mapDomain_single

variable [Fintype C]

/-- Cutoff given limit W and multiplier D. -/
def cutoff (D W : ℕ) : Charged C →+ ℚ :=
  (Finsupp.liftAddHom (fun f ↦
    if ∀ c : C, D * f c ≤ W then AddMonoidHom.id ℚ else 0)).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

@[simp] lemma cutoff_single (D W : ℕ) (f : C → ℕ) (x : ℚ) :
    cutoff D W (single f x) = if ∀ c, D * f c ≤ W then x else 0 := by
  simp [cutoff]
  split <;> rfl

lemma cutoff_split (D W : ℕ) (x y : Charged C) :
    cutoff D W (side false x * side true y) = cutoff D W x * cutoff D W y := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' h h' => simp [add_mul,h,h']
  | single a r =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' h h' =>
      rw [map_add, mul_add, map_add, h, h', map_add, mul_add]
    | single b s =>
      rw [side_single, side_single, AddMonoidAlgebra.single_mul_single]
      simp [sideCharge, ite_mul, mul_ite, ite_and]
      split_ifs <;> rfl

lemma cutoff_sc_mul (D W : ℕ) (a : ℚ) (x : Charged C) :
    cutoff D W (sc a * x) = a * cutoff D W x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y h k => simp [mul_add,h,k]
  | single f x => simp [mul_ite]

lemma cutoff_mul_sc (D W : ℕ) (x : Charged C) (a : ℚ) :
    cutoff D W (x * sc a) = cutoff D W x * a := by
  rw [mul_comm, cutoff_sc_mul, mul_comm]

/-- A scalar whose magnitude and denominator are bounded at toll b. -/
def Tame (b : ℕ) (x : ℚ) : Prop := PowBd b x ∧ High (-(b : ℤ)) x

namespace Tame

variable {b c : ℕ} {x y : ℚ}

lemma mono (h : Tame b x) (l : b ≤ c) : Tame c x :=
  ⟨h.1.mono (by omega), h.2.mono (by omega)⟩

lemma integral (h : IntVal x) (k : PowBd b x) : Tame b x :=
  ⟨k,h.high.mono (by omega)⟩

lemma dig (h : Dig x) : Tame 0 x := integral h.intVal h.powBd

@[simp] lemma zero : Tame b 0 := ⟨.zero,.zero⟩

lemma mul (h : Tame b x) (k : Tame c y) : Tame (b+c) (x*y) :=
  ⟨(h.1.mul k.1).mono (by omega), (h.2.mul k.2).mono (by omega)⟩

lemma two {z : ℤ} (h : z.natAbs ≤ b) : Tame b ((2:ℚ)^z) :=
  ⟨PowBd.two_zpow.mono (by omega), High.two_zpow.mono (by omega)⟩

lemma prod {I : Type} [Fintype I] {x : I → ℚ} (h : ∀ i, Tame b (x i)) :
    Tame (Fintype.card I * b) (∏ i, x i) :=
  ⟨(PowBd.prod (fun i ↦ (h i).1)).mono (by simp),
   (High.prod (fun i ↦ (h i).2)).mono (by simp)⟩

lemma piece {f : C → ℕ} (D W : ℕ) (h : Tame b x) :
    Tame b (cutoff D W (single f x)) := by
  rw [cutoff_single]; split
  exacts [h, .zero]

end Tame

variable {A A' : Type} {v v' D M r r' : ℕ}

/-- Batch accuracy at item volume v, capacity factor M, rate r. -/
def Accurate (D M v r : ℕ) (x : A → ℚ) (y : A → Charged C) : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → A) {W : ℕ}, Fintype.card I * v ≤ M * W →
    Through ((r*W : ℕ) : ℤ) (∏ i, x (a i)) (cutoff D W (∏ i, y (a i)))

namespace Accurate

variable {x : A → ℚ} {y : A → Charged C}

lemma pre (h : Accurate D M v r x y) (u : A' → A) :
    Accurate D M v r (fun a ↦ x (u a)) (fun a ↦ y (u a)) :=
  fun _ _ a => h _ (fun i ↦ u (a i))

lemma congr (h : Accurate D M v r x y) {x' : A → ℚ} {y' : A → Charged C}
    (hx : ∀ a, x a = x' a) (hy : ∀ a, y a = y' a) : Accurate D M v r x' y' :=
  funext hx ▸ funext hy ▸ h

lemma mono (h : Accurate D M v r x y) (hv : v ≤ v') (hr : r' ≤ r) :
    Accurate D M v' r' x y := by
  intro I _ a W hvol
  exact (h _ a ((Nat.mul_le_mul_left _ hv).trans hvol)).mono
    (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ hr))

lemma replicate (h : Accurate D M v r x y) {J : Type} [Fintype J] (u : A' → J → A) :
    Accurate D M (Fintype.card J * v) r
      (fun a ↦ ∏ j, x (u a j)) (fun a ↦ ∏ j, y (u a j)) := by
  intro I _ a W hvol
  simpa only [Fintype.prod_prod_type] using h _ (fun p : I × J ↦ u (a p.1) p.2)
    (W := W) (by simpa [mul_assoc] using hvol)


private lemma sum_transfer {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {v M W r b c : ℕ} (hv : Fintype.card I * v ≤ M * W)
    (card : Fintype.card J ≤ 2^(c*v))
    (l : ℤ) (hr : l + ↑(b*M*W : ℕ) + ↑(c*M*W : ℕ) ≤ ↑(r*W : ℕ))
    {x y z : (I → J) → ℚ}
    (hz : ∀ j, Tame (Fintype.card I * (b*v)) (z j))
    (h : ∀ j, Through ((r*W : ℕ) : ℤ) (x j) (y j)) :
    Through l (∑ j, z j * x j) (∑ j, z j * y j) := by
  have hb : Fintype.card I * (b*v) ≤ b*M*W := by
    rw [mul_left_comm, mul_assoc]
    exact Nat.mul_le_mul_left _ hv
  have hc : Fintype.card (I → J) ≤ 2^(c*M*W) := calc
    _ ≤ (2^(c*v))^Fintype.card I := by
      rw [Fintype.card_fun]
      exact Nat.pow_le_pow_left card _
    _ ≤ _ := by
      rw [← pow_mul]
      refine Nat.pow_le_pow_right (by decide) ?_
      rw [mul_assoc, mul_assoc, mul_comm v]
      exact Nat.mul_le_mul_left _ hv
  exact (Through.sum hc fun j ↦
    (h j).mul_left (hz j).2 (hz j).1).mono (by omega)

/-- Scalar contraction. -/
lemma contract (h : Accurate D M v r x y)
    {J : Type} [Fintype J] {b c : ℕ} (u : A' → J → A) (m : A' → J → ℚ)
    (hm : ∀ a j, Tame (b*v) (m a j)) (card : Fintype.card J ≤ 2^(c*v))
    (hr : r' + b*M + c*M ≤ r) :
    Accurate D M v r'
      (fun a ↦ ∑ j, m a j * x (u a j))
      (fun a ↦ ∑ j, sc (m a j) * y (u a j)) := by
  classical
  intro I _ a W hvol
  rw [Fintype.prod_sum, Fintype.prod_sum, map_sum]
  simp_rw [Finset.prod_mul_distrib, ← map_prod sc, cutoff_sc_mul]
  refine sum_transfer (b:=b) hvol card _ ?_
    (fun j ↦ Tame.prod (fun i ↦ hm (a i) (j i)))
    (fun j ↦ h _ (fun i ↦ u (a i) (j i)) hvol)
  have := Nat.mul_le_mul_right W hr
  rw [add_mul,add_mul] at this
  exact_mod_cast this

/-- Two-stage product. `h`: batch for stage 2 inputs. `k`: stage 1
batch; target after first replacement factors as a sum of monomials
times stage 2 inputs. Then substitute stage 2. -/
lemma combine (h : Accurate D M v r x y) (pos : 0 < v)
    {J : Type} [Fintype J] {b c : ℕ}
    (u : A' → J → A) (f : A' → J → C → ℕ) (m : A' → J → ℚ)
    (hm : ∀ a j, Tame (b*v) (m a j)) (card : Fintype.card J ≤ 2^(c*v))
    (hr : (r'+1) + b*M + c*M ≤ r)
    {w : A' → ℚ}
    (k : Accurate D M v (r'+1) w (fun a ↦ ∑ j,
      single (f a j) (m a j) * sc (x (u a j)))) :
    Accurate D M v r' w
      (fun a ↦ ∑ j, side false (single (f a j) (m a j)) * side true (y (u a j))) := by
  classical
  intro I _ a W hvol
  rcases Nat.eq_zero_or_pos W with rfl|posW
  · have : IsEmpty I := by
      rw [← Fintype.card_eq_zero_iff]
      simpa [pos.ne'] using hvol
    simp [AddMonoidAlgebra.one_def]
  · refine ((k _ a hvol).trans ?_).mono (by rw [add_mul, one_mul]; omega)
    simp_rw [Fintype.prod_sum, map_sum, Finset.prod_mul_distrib, ← map_prod sc,
      ← map_prod (side false), ← map_prod (side true), cutoff_split, cutoff_mul_sc]
    refine sum_transfer (b:=b) hvol card _ ?_ ?_
      (fun j ↦ h _ (fun i ↦ u (a i) (j i)) hvol)
    · have := Nat.mul_le_mul_right W hr
      rw [add_mul,add_mul] at this
      exact_mod_cast this
    · intro j
      rw [AddMonoidAlgebra.prod_single]
      exact (Tame.prod fun i ↦ hm (a i) (j i)).piece D W

lemma ofExpansion (d : A → Expansion) (t : (a : A) → (d a).Choice → ℚ) {R : ℕ}
    (hr : Expansion.rate M r D ≤ R) (hv : ∀ a, (d a).size ≤ v)
    (h : ∀ a, (d a).Sound R (x a) (t a)) :
    Accurate D M v r x (fun a ↦ ∑ j, single ((d a).charge j) (t a j)) := by
  classical
  intro I _ a W hw
  simp_rw [Fintype.prod_sum, map_sum, AddMonoidAlgebra.prod_single,
    cutoff_single, Finset.sum_apply]
  rw [Nat.cast_mul]
  exact Expansion.batch (fun i ↦ d (a i)) (fun i ↦ t (a i)) hr
    ((Finset.sum_le_sum (fun i _ ↦ hv (a i))).trans (by simpa))
    (fun i ↦ h (a i))

lemma mul_dig (h : Accurate D M v r x y) (z : A → ℚ) (hz : ∀ a, Dig (z a)) :
    Accurate D M v r (fun a ↦ z a * x a) (fun a ↦ sc (z a) * y a) := by
  simpa using h.contract (b:=0) (c:=0) (r':=r) (fun a (_ : Unit) ↦ a) (fun a _ ↦ z a)
    (fun a _ ↦ by simpa using Tame.dig (hz a)) (by simp) (by simp)

end Accurate

/-- Stats: charges and positive/negative exponent counts (no cancellation needed), all additive. -/
abbrev Stamp (C : Type) := C ⊕ Bool → ℕ

section Stamp
variable {P : Type}

namespace Stamp

def of (f : P → ℕ) (α : ℤ) : Stamp P
  | .inl c => f c
  | .inr false => α.toNat
  | .inr true => (-α).toNat

def f (s : Stamp P) (c : P) := s (.inl c)
def pos (s : Stamp P) := s (.inr false)
def neg (s : Stamp P) := s (.inr true)
def exponent (s : Stamp P) : ℤ := (s.pos : ℤ) - s.neg

@[simp] theorem exponent_of (g : P → ℕ) (α : ℤ) :
    (of g α).exponent = α := by simp [exponent,pos,neg,of]; omega

@[simp] theorem f_of (g : P → ℕ) (α : ℤ) : (of g α).f = g := rfl

theorem exponent_add (s t : Stamp P) :
    exponent (s+t) = s.exponent + t.exponent := by
  simp [exponent,pos,neg]
  omega

/-- Term factor, multiplicative as stamps add. -/
def term (s : Stamp P) : Charged P := single s.f (2 ^ s.exponent)

theorem term_add (s t : Stamp P) : term (s+t) = term s * term t := by
  unfold term
  rw [AddMonoidAlgebra.single_mul_single, exponent_add, zpow_add₀ (by decide)]
  rfl

theorem term_zero : term (0 : Stamp P) = 1 := by
  simp [term,exponent,pos,neg]
  rfl

theorem term_sum {I : Type} (s : Finset I) (z : I → Stamp P) :
    term (∑ i ∈ s, z i) = ∏ i ∈ s, term (z i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [term_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, term_add, ih]

/-- Combine two-stage reports. -/
def zip (s t : Stamp P) : Stamp (Bool × P)
  | .inl (false, c) => s.f c
  | .inl (true, c) => t.f c
  | .inr b => s (.inr b) + t (.inr b)

theorem term_zip (s t : Stamp P) :
    term (zip s t) = side false (term s) * side true (term t) := by
  have h : exponent (zip s t) = exponent s + exponent t := exponent_add s t
  unfold term
  rw [h, zpow_add₀ (by decide), side_single, side_single, AddMonoidAlgebra.single_mul_single]
  congr 1
  funext ⟨b,c⟩
  cases b <;> simp [zip,f,sideCharge]

theorem cutoff_term [Fintype P] (D W : ℕ) (s : Stamp P) :
    cutoff D W (term s) =
      if ∀ c, D * s.f c ≤ W then 2^s.exponent else 0 := cutoff_single ..

end Stamp
end Stamp

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
